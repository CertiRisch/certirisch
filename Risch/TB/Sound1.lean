import Risch.TB.Walk
import Risch.TB.Interface

/-!
# ADR 0055, stage 1: TB-S1, the checker at generic symbols

The walk's invariant (`InvC`): a differential embedding of the current level, `x ↦ X`, constants by
the reading `κ''` of `K'`, every visited value to its subterm's value, and for every generator `j`,
`φ θⱼ ∈ A` with `E(φ θⱼ) = φ ρⱼ · E(κ''(hⱼ))` (`hⱼ` the generator's shift, `0` for exp steps). One
visit keeps it (`InvC.visit`): a shifted log generator is `Lg u + κ''(h)`; a rescaled exp generator
is `E(φ(arg))` with `φ(arg) ∈ A` by `CertInA`'s division clause; the rewrites by the ledger's
identities (`LedgerConsistent`); a log rewrite `vᴺ = …` by the injectivity of `E` on `A` (`Lg_E`).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog zcomb zprod map_zcomb map_zprod)
open scoped Differential

universe u

set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

section Sums

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The shifts as a function on the generators. -/
def StC.shF (s : StC K) : Fin s.n → K := fun j => s.sh.getD j 0

theorem foldr_zip_eq_sum (k : List ℤ) (sh : List K) (n : ℕ) (hk : k.length = n)
    (hs : sh.length = n) :
    (k.zip sh).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0 =
      ∑ j : Fin n, ((k.getD j 0 : ℤ) : K) * sh.getD j 0 := by
  induction k generalizing sh n with
  | nil => subst hk; simp
  | cons z k ih =>
    cases sh with
    | nil => simp only [List.length_nil] at hs; subst hs; simp at hk
    | cons y sh =>
      subst hk
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hs
      show _ = ∑ j : Fin (k.length + 1), _
      rw [List.zip_cons_cons, List.foldr_cons, Fin.sum_univ_succ, ih sh k.length rfl hs]
      simp

theorem StC.shK_eq (s : StC K) (k : List ℤ) (hk : k.length = s.n) (hs : s.sh.length = s.n) :
    s.shK k = zcomb (vecOf k s.n) s.shF := by
  rw [StC.shK, foldr_zip_eq_sum k s.sh s.n hk hs]
  rfl

end Sums

section Ledger

variable {K : Type} [Field K] [DecidableEq K]
variable {L : Type u} [Field L] [Differential L]

/-- An entry's identity on values `a`, `b` (per flag): `E(a) = b`; for an **absolute** log entry,
`E(2a) = b²` instead. -/
def FlagId (S : ExpLog L) (ent : LedgerE K) (a b : L) : Prop :=
  match ent with
  | .logK _ _ _ true => S.E (2 * a) = b ^ 2
  | _ => S.E a = b

/-- An entry's identity at `κ''`: `κ''(a) ∈ A` and its `FlagId`. -/
def EntCons (κ'' : K →+* L) (S : ExpLog L) (σ : List K) (ent : LedgerE K) : Prop :=
  κ'' (ent.a σ) ∈ S.A ∧ FlagId S ent (κ'' (ent.a σ)) (κ'' (ent.b σ))

theorem absEven_cons (ent : LedgerE K) (Lg : List (LedgerE K)) (z : ℤ) (m : List ℤ) :
    absEven (ent :: Lg) (z :: m) = (absOK ent z && absEven Lg m) := rfl

/-- One entry's power: `E(z·a) = b^z`, for an absolute entry when `z` is even. -/
theorem flagId_pow (S : ExpLog L) (ent : LedgerE K) {a b : L} (ha : a ∈ S.A)
    (h : FlagId S ent a b) (z : ℤ) (hz : absOK ent z = true) : S.E ((z : L) * a) = b ^ z := by
  cases ent with
  | logK i c bb ab =>
    cases ab with
    | false =>
      have hb' : S.E a = b := h
      rw [← zsmul_eq_mul, S.E_zsmul ha, hb']
    | true =>
      have hb' : S.E (2 * a) = b ^ 2 := h
      have hz' : z % 2 = 0 := by simpa [absOK] using hz
      obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by omega⟩
      have h2 : (2 : L) * a ∈ S.A := by rw [two_mul]; exact S.A.add_mem ha ha
      rw [show ((2 * w : ℤ) : L) * a = (w : L) * (2 * a) by push_cast; ring,
        ← zsmul_eq_mul, S.E_zsmul h2, hb', zpow_mul]
      norm_cast
  | expK i a' =>
    have hb' : S.E a = b := h
    rw [← zsmul_eq_mul, S.E_zsmul ha, hb']

/-- An entry's `b` value is nonzero. -/
theorem flagId_ne (S : ExpLog L) (ent : LedgerE K) {a b : L} (ha : a ∈ S.A)
    (h : FlagId S ent a b) : b ≠ 0 := by
  have := flagId_pow S ent ha h 2 (by cases ent with
    | logK i c bb ab => cases ab <;> rfl
    | expK => rfl)
  intro hb
  have h2 : ((2 : ℤ) : L) * a ∈ S.A := by rw [← zsmul_eq_mul]; exact S.A.zsmul_mem ha 2
  have hne := S.P_ne_zero _ (S.E_mem _ h2)
  rw [this, hb] at hne
  exact hne (by norm_num)

/-- **The ledger's identities, combined:** if every entry satisfies its identity (`EntCons`), then
so does every integer combination whose coefficients on absolute entries are even. -/
theorem ledger_comb (κ'' : K →+* L) (S : ExpLog L) (σ : List K) :
    ∀ (Lg : List (LedgerE K)), (∀ ent ∈ Lg, EntCons κ'' S σ ent) →
      ∀ m : List ℤ, absEven Lg m = true →
        κ'' (combA σ Lg m) ∈ S.A ∧ S.E (κ'' (combA σ Lg m)) = κ'' (combB σ Lg m)
  | [], _, m, _ => by
    simp only [combA, combB, List.zip_nil_left, List.foldr_nil, map_zero, map_one]
    exact ⟨S.A.zero_mem, S.E_zero⟩
  | ent :: Lg, hL, [], _ => by
    simp only [combA, combB, List.zip_nil_right, List.foldr_nil, map_zero, map_one]
    exact ⟨S.A.zero_mem, S.E_zero⟩
  | ent :: Lg, hL, z :: m, hev => by
    rw [absEven_cons, Bool.and_eq_true] at hev
    obtain ⟨hA, hE⟩ := ledger_comb κ'' S σ Lg (fun e he => hL e (List.mem_cons_of_mem _ he)) m hev.2
    have hent := hL ent List.mem_cons_self
    have hzA : (z : L) * κ'' (ent.a σ) ∈ S.A := by rw [← zsmul_eq_mul]; exact S.A.zsmul_mem hent.1 z
    have hc : κ'' (combA σ (ent :: Lg) (z :: m)) = (z : L) * κ'' (ent.a σ) + κ'' (combA σ Lg m) := by
      simp [combA, List.zip_cons_cons, List.foldr_cons]
    have hd : κ'' (combB σ (ent :: Lg) (z :: m)) = κ'' (ent.b σ) ^ z * κ'' (combB σ Lg m) := by
      simp [combB, List.zip_cons_cons, List.foldr_cons, zpowB_eq, map_zpow₀]
    rw [hc, hd]
    refine ⟨S.A.add_mem hzA hA, ?_⟩
    rw [S.E_add _ hzA _ hA, hE, flagId_pow S ent hent.1 hent.2 z hev.1]

end Ledger

section Inv

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- **The walk's invariant** at a state. -/
def InvC (κ'' : K →+* L) (sub : List (ExprK K)) (S : ExpLog L) (X : L) (s : StC K)
    (φ : LvlK K s.n →+* L) : Prop :=
  (∀ a, φ (s.T.D a) = (φ a)′) ∧ φ (LvlK.x s.n) = X ∧ (∀ c, φ (LvlK.cst s.n c) = κ'' c) ∧
    (∀ pv ∈ s.val, φ pv.2 = (sub.getD pv.1 .x).eval κ'' S X) ∧
    ∀ j, φ (s.T.theta j) ∈ S.A ∧ S.E (φ (s.T.theta j)) = φ (s.T.rad j) * S.E (κ'' (s.shF j))

variable {κ'' : K →+* L} {e : ExprK K} {S : ExpLog L} {X : L}

theorem InvC.child {s : StC K} {φ : LvlK K s.n →+* L} (h : InvC κ'' e.subterms S X s φ)
    {p : ℕ} {node b : ExprK K} (hn : e.subterms[p]? = some node) (hc : b ∈ node.children)
    {vb : LvlK K s.n} (hb : s.get (posOf e.subterms b) = some vb) : φ vb = b.eval κ'' S X := by
  have := h.2.2.2.1 _ (StC.mem_val_of_get hb)
  rw [this, getD_of_getElem?K (getElem?_posOf
    (ExprK.child_mem_subterms (List.mem_of_getElem? hn) hc))]

theorem InvC.set {s : StC K} {φ : LvlK K s.n →+* L} (h : InvC κ'' e.subterms S X s φ) (p : ℕ)
    (v : LvlK K s.n) (hv : φ v = (e.subterms.getD p .x).eval κ'' S X) :
    InvC κ'' e.subterms S X (s.set p v) φ := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  intro pv hpv
  change pv ∈ s.val ++ [(p, v)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact h.2.2.2.1 pv hpv
  · rw [List.mem_singleton.mp hpv]; exact hv

/-- The shifts of a pushed state: the old ones, then the new. -/
theorem StC.shF_push_castSucc (s : StC K) (hs : s.sh.length = s.n) (st : StepK K s.n) (p : ℕ)
    (h : K) (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) (i : Fin s.n) :
    (s.push st p h f).shF i.castSucc = s.shF i := by
  simp only [StC.shF, StC.push, Fin.val_castSucc]
  rw [List.getD_append _ _ _ _ (by rw [hs]; exact i.isLt)]

theorem StC.shF_push_last (s : StC K) (hs : s.sh.length = s.n) (st : StepK K s.n) (p : ℕ)
    (h : K) (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) :
    (s.push st p h f).shF (Fin.last s.n) = h := by
  simp only [StC.shF, StC.push, Fin.val_last]
  rw [List.getD_append_right _ _ _ _ (by rw [hs]), hs, Nat.sub_self]
  rfl

theorem InvC.push {s : StC K} (hs : s.sh.length = s.n) {φ : LvlK K s.n →+* L}
    (h : InvC κ'' e.subterms S X s φ) (st : StepK K s.n) (p : ℕ) (hh : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) (ψ : LvlK K (s.n + 1) →+* L)
    (hD : ∀ a, ψ ((s.T.snoc st).D a) = (ψ a)′) (hup : ∀ a, ψ (LvlK.up a) = φ a)
    (hv : ψ (f (LvlK.t s.n)) = (e.subterms.getD p .x).eval κ'' S X)
    (hlast : ψ ((s.T.snoc st).theta (Fin.last s.n)) ∈ S.A ∧
      S.E (ψ ((s.T.snoc st).theta (Fin.last s.n))) =
        ψ ((s.T.snoc st).rad (Fin.last s.n)) * S.E (κ'' hh)) :
    InvC κ'' e.subterms S X (s.push st p hh f) ψ := by
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · change ψ (LvlK.up (LvlK.x s.n)) = X; rw [hup]; exact h.2.1
  · intro c; change ψ (LvlK.up (LvlK.cst s.n c)) = κ'' c; rw [hup]; exact h.2.2.1 c
  · intro pv hpv
    change pv ∈ s.val.map (fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, f (LvlK.t s.n))] at hpv
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
      change ψ (LvlK.up pv0.2) = _; rw [hup]; exact h.2.2.2.1 pv0 hpv0
    · rw [List.mem_singleton.mp hpv]; exact hv
  · intro j
    change Fin (s.n + 1) at j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [StC.shF_push_last s hs]; exact hlast
    · change ψ ((s.T.snoc st).theta i.castSucc) ∈ S.A ∧
        S.E (ψ ((s.T.snoc st).theta i.castSucc)) =
          ψ ((s.T.snoc st).rad i.castSucc) * S.E (κ'' ((s.push st p hh f).shF i.castSucc))
      rw [thetaK_castSucc, radK_castSucc, hup, hup, StC.shF_push_castSucc s hs]
      exact h.2.2.2.2 i

/-- **The base:** `X′ = 1` and constants `κ''` give a differential embedding of `K(x)`. -/
theorem exists_baseC (κ'' : K →+* L) (hκ : ∀ c, (κ'' c)′ = 0) (X : L) (hX : X′ = 1) :
    ∃ φ : LvlK K 0 →+* L, (∀ a, φ ((TowerK.base : TowerK K 0).D a) = (φ a)′) ∧
      φ (LvlK.x 0) = X ∧ ∀ c, φ (LvlK.cst 0 c) = κ'' c := by
  have _ : CharZero L := (RingHom.charZero_iff κ''.injective).mp inferInstance
  let _ : Differential K := ⟨0⟩
  let _ : Algebra K L := κ''.toAlgebra
  have _ : DifferentialAlgebra K L := ⟨fun c => by
    change (κ'' c)′ = κ'' ((0 : Derivation ℤ K K) c)
    rw [hκ, Derivation.zero_apply, map_zero]⟩
  have htr : Transcendental K X := by
    intro halg
    obtain ⟨v, hv⟩ := Risch.Build.s3_log_core X halg.isIntegral (1 : K) (by rw [hX, map_one])
    exact one_ne_zero (hv.symm.trans rfl)
  obtain ⟨ψ, hD, hC, hXψ⟩ := Risch.Build.exists_fracLift X htr (CompPoly.CPolynomial.C 1) (by
    rw [CompPoly.CPolynomial.C_toPoly, Polynomial.aeval_C, hX, map_one])
  exact ⟨ψ, hD, hXψ, fun c => hC c⟩

end Inv

section Visit

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]
variable {κ'' : K →+* L} {e : ExprK K} {S : ExpLog L} {X : L}

theorem zprod_mul {m : ℕ} (k : Fin m → ℤ) (a b : Fin m → L) :
    (zprod k fun j => a j * b j) = zprod k a * zprod k b := by
  simp [zprod, mul_zpow, Finset.prod_mul_distrib]

theorem zprod_neg {m : ℕ} (k : Fin m → ℤ) (a : Fin m → L) :
    (zprod (fun j => - k j) a) = (zprod k a)⁻¹ := by
  simp [zprod, zpow_neg, Finset.prod_inv_distrib]

theorem zprod_ne_zero {m : ℕ} (k : Fin m → ℤ) (a : Fin m → L) (ha : ∀ j, a j ≠ 0) :
    zprod k a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (ha j)

/-- `E` of an integer combination of the generators' `θ`s. -/
theorem InvC.E_comb {s : StC K} {φ : LvlK K s.n →+* L} (h : InvC κ'' e.subterms S X s φ)
    (hshA : ∀ j, κ'' (s.shF j) ∈ S.A) (k : Fin s.n → ℤ) :
    zcomb k (fun j => φ (s.T.theta j)) ∈ S.A ∧
      S.E (zcomb k fun j => φ (s.T.theta j)) =
        zprod k (fun j => φ (s.T.rad j)) * S.E (κ'' (zcomb k s.shF)) := by
  have hθ : ∀ j, φ (s.T.theta j) ∈ S.A := fun j => (h.2.2.2.2 j).1
  refine ⟨S.zcomb_mem k hθ, ?_⟩
  rw [S.E_zcomb k hθ, map_zcomb, S.E_zcomb k hshA, ← zprod_mul]
  congr 1; funext j; exact (h.2.2.2.2 j).2

theorem InvC.rad_ne_zero {s : StC K} {φ : LvlK K s.n →+* L} (h : InvC κ'' e.subterms S X s φ)
    (j : Fin s.n) : φ (s.T.rad j) ≠ 0 := by
  intro h0
  have := (h.2.2.2.2 j).2
  rw [h0, zero_mul] at this
  exact S.P_ne_zero _ (S.E_mem _ (h.2.2.2.2 j).1) this

/-- **One visit keeps the invariant.** -/
theorem InvC.visit (hloc : ∀ s' ∈ e.subterms, s'.LocalOK κ'' S X) (hκ : ∀ c, (κ'' c)′ = 0)
    {σ : List K} {Lg : List (LedgerE K)}
    (hL : ∀ ent ∈ Lg, EntCons κ'' S σ ent)
    {s s' : StC K} {p : ℕ} {a : AnnC K} (hv : VisitedC σ Lg e.subterms s p a s')
    (hs : s.sh.length = s.n) (hshA : ∀ j, κ'' (s.shF j) ∈ S.A)
    (hnew : ∀ h', a = .genL h' → κ'' h' ∈ S.A)
    (hdiv : ∀ d c q m, a = .genE d c q m → ∀ y ∈ S.A, y / (d : L) ∈ S.A)
    (hreg : IsRegularTowerK s'.T) {φ : LvlK K s.n →+* L} (h : InvC κ'' e.subterms S X s φ) :
    ∃ ψ, InvC κ'' e.subterms S X s' ψ := by
  have _ : CharZero L := (RingHom.charZero_iff κ''.injective).mp inferInstance
  cases hv with
  | x hn => exact ⟨φ, h.set _ _ (by rw [getD_of_getElem?K hn]; exact h.2.1)⟩
  | cst c hn => exact ⟨φ, h.set _ _ (by rw [getD_of_getElem?K hn, h.2.2.1 c]; rfl)⟩
  | add b c vb vc hn hb hc =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_add, h.child hn (by simp [ExprK.children]) hb,
      h.child hn (by simp [ExprK.children]) hc]; rfl
  | mul b c vb vc hn hb hc =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_mul, h.child hn (by simp [ExprK.children]) hb,
      h.child hn (by simp [ExprK.children]) hc]; rfl
  | neg b vb hn hb =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_neg, h.child hn (by simp [ExprK.children]) hb]; rfl
  | inv b vb hn hb h0 =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_inv₀, h.child hn (by simp [ExprK.children]) hb]; rfl
  | zpow b z vb hn hb h0 =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_zpow₀, h.child hn (by simp [ExprK.children]) hb]; rfl
  | genL b vb hv0 hh hn hb =>
    have hbv := h.child hn (by simp [ExprK.children]) hb
    have hP : b.eval κ'' S X ∈ S.P := hloc _ (List.mem_of_getElem? hn)
    have hhA := hnew hh rfl
    set y := S.Lg (b.eval κ'' S X) + κ'' hh with hy
    have hlaw : StepLawK s.T φ (.log vb hv0) y := by
      change (S.Lg (b.eval κ'' S X) + κ'' hh)′ = φ (s.T.D vb) / φ vb
      rw [map_add, S.deriv_Lg hP, hκ, add_zero, h.1 vb, hbv]
    obtain ⟨ψ, hD, hup, ht⟩ := extend_stepK s.T (.log vb hv0) hreg φ h.1 y hlaw
    refine ⟨ψ, h.push hs _ _ hh _ ψ hD hup ?_ ?_⟩
    · rw [map_sub, ht, getD_of_getElem?K hn]
      change _ - ψ (LvlK.up (LvlK.cst s.n hh)) = S.Lg (b.eval κ'' S X)
      rw [hup, h.2.2.1, hy, add_sub_cancel_right]
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      rw [ht, hup, hbv]
      refine ⟨S.A.add_mem (S.Lg_mem _ hP) hhA, ?_⟩
      rw [hy, S.E_add _ (S.Lg_mem _ hP) _ hhA, S.E_Lg _ hP]
  | genE b vb d c q m hn hb hd hlen hq =>
    have hbv := h.child hn (by simp [ExprK.children]) hb
    have hA : b.eval κ'' S X ∈ S.A := hloc _ (List.mem_of_getElem? hn)
    have hk : c.length = s.n := hlen.1
    obtain ⟨hcA, hcE⟩ := ledger_comb κ'' S σ Lg hL m hlen.2.2
    obtain ⟨hzA, hzE⟩ := h.E_comb hshA (vecOf c s.n)
    have hshz : κ'' (zcomb (vecOf c s.n) s.shF) ∈ S.A := by rw [map_zcomb]; exact S.zcomb_mem _ hshA
    have hq' : κ'' q = κ'' (combA σ Lg m) + κ'' (zcomb (vecOf c s.n) s.shF) := by
      rw [← map_add, ← s.shK_eq c hk hs, ← hq, sub_add_cancel]
    have hdL : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr hd
    set arg := (vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK K s.n)
      with harg
    set N0 := b.eval κ'' S X - κ'' q + zcomb (vecOf c s.n) (fun j => φ (s.T.theta j)) with hN0
    have hφarg : φ arg = N0 / (d : L) := by
      rw [harg, map_div₀, map_add, map_sub, h.2.2.1, combZ_eq_zcomb, map_zcomb, map_natCast, hbv]
    have hN0A : N0 ∈ S.A := S.A.add_mem (S.A.sub_mem hA (by rw [hq']; exact S.A.add_mem hcA hshz)) hzA
    have hargA : φ arg ∈ S.A := by rw [hφarg]; exact hdiv d c q m rfl _ hN0A
    set y := S.E (φ arg) with hy
    have hlaw : StepLawK s.T φ (.exp arg) y :=
      ⟨S.P_ne_zero _ (S.E_mem _ hargA), by rw [hy, S.deriv_E _ hargA, h.1 arg]⟩
    obtain ⟨ψ, hD, hup, ht⟩ := extend_stepK s.T (.exp arg) hreg φ h.1 y hlaw
    refine ⟨ψ, h.push hs _ _ 0 _ ψ hD hup ?_ ?_⟩
    · have hyd : y ^ d = S.E N0 := by
        rw [hy, ← zpow_natCast, ← S.E_zsmul hargA, hφarg, natCast_zsmul, nsmul_eq_mul,
          mul_div_cancel₀ _ hdL]
      have hEN0 : S.E N0 = S.E (b.eval κ'' S X) * S.E (-(κ'' (combA σ Lg m))) *
          (S.E (-(κ'' (zcomb (vecOf c s.n) s.shF))) *
            S.E (zcomb (vecOf c s.n) fun j => φ (s.T.theta j))) := by
        have hsplit : N0 = b.eval κ'' S X + -(κ'' (combA σ Lg m)) +
            (-(κ'' (zcomb (vecOf c s.n) s.shF)) + zcomb (vecOf c s.n) fun j => φ (s.T.theta j)) := by
          rw [hN0, hq']; ring
        rw [hsplit, S.E_add _ (S.A.add_mem hA (S.A.neg_mem hcA)) _
            (S.A.add_mem (S.A.neg_mem hshz) hzA), S.E_add _ hA _ (S.A.neg_mem hcA),
          S.E_add _ (S.A.neg_mem hshz) _ hzA]
      rw [map_mul, npowB_eq, map_pow, ht, hup, map_mul, radProd_eq_zprod, map_zprod, h.2.2.1,
        getD_of_getElem?K hn, hyd, hEN0, hzE, zprod_neg]
      change _ = S.E (b.eval κ'' S X)
      have hne1 := S.E_neg_mul hshz
      have hne2 := S.E_neg_mul hcA
      have hZ : (zprod (vecOf c s.n) fun j => φ (s.T.rad j)) ≠ 0 :=
        zprod_ne_zero _ _ fun j => h.rad_ne_zero j
      rw [← hcE]
      field_simp
      linear_combination (S.E (b.eval κ'' S X) * S.E (-κ'' (combA σ Lg m)) *
        S.E (κ'' (combA σ Lg m))) * hne1 + S.E (b.eval κ'' S X) * hne2
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      rw [hup, ht, map_zero, S.E_zero, mul_one]
      exact ⟨hargA, rfl⟩
  | rwE b vb k m q hn hb hlen hvq hq =>
    refine ⟨φ, h.set _ _ ?_⟩
    have hbv := h.child hn (by simp [ExprK.children]) hb
    have hk : k.length = s.n := hlen.1
    obtain ⟨hcA, hcE⟩ := ledger_comb κ'' S σ Lg hL m hlen.2.2
    obtain ⟨hzA, hzE⟩ := h.E_comb hshA (vecOf k s.n)
    have hshz : κ'' (zcomb (vecOf k s.n) s.shF) ∈ S.A := by rw [map_zcomb]; exact S.zcomb_mem _ hshA
    have hq' : κ'' q = κ'' (combA σ Lg m) - κ'' (zcomb (vecOf k s.n) s.shF) := by
      rw [← hq, s.shK_eq k hk hs, map_add, add_sub_cancel_right]
    rw [getD_of_getElem?K hn]
    change φ (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n (combB σ Lg m)) = S.E (b.eval κ'' S X)
    rw [← hbv, hvq, map_add, h.2.2.1, map_mul, h.2.2.1, radProd_eq_zprod, map_zprod,
      combZ_eq_zcomb, map_zcomb, hq', S.E_add _ hzA _ (S.A.sub_mem hcA hshz), hzE, sub_eq_add_neg,
      S.E_add _ hcA _ (S.A.neg_mem hshz), hcE]
    have hne := S.E_neg_mul hshz
    set Z := zprod (vecOf k s.n) fun j => φ (s.T.rad j)
    linear_combination (-(Z * κ'' (combB σ Lg m))) * hne
  | rwL b vb N k m hn hb hv0 hN hlen hpow =>
    refine ⟨φ, h.set _ _ ?_⟩
    have hbv := h.child hn (by simp [ExprK.children]) hb
    have hP : b.eval κ'' S X ∈ S.P := hloc _ (List.mem_of_getElem? hn)
    have hk : k.length = s.n := hlen.1
    obtain ⟨hcA, hcE⟩ := ledger_comb κ'' S σ Lg hL m hlen.2.2
    obtain ⟨hzA, hzE⟩ := h.E_comb hshA (vecOf k s.n)
    have hshz : κ'' (zcomb (vecOf k s.n) s.shF) ∈ S.A := by rw [map_zcomb]; exact S.zcomb_mem _ hshA
    have hNL : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [getD_of_getElem?K hn]
    change φ (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta +
      LvlK.cst s.n ((combA σ Lg m - s.shK k) / (N : K))) = S.Lg (b.eval κ'' S X)
    set w := φ (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta +
      LvlK.cst s.n ((combA σ Lg m - s.shK k) / (N : K))) with hw
    have hNw : (N : L) * w = zcomb (vecOf k s.n) (fun j => φ (s.T.theta j)) +
        (κ'' (combA σ Lg m) - κ'' (zcomb (vecOf k s.n) s.shF)) := by
      rw [hw, map_add, h.2.2.1, map_div₀, map_sub, map_natCast, s.shK_eq k hk hs, combQK, map_sum,
        zcomb, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_ratCast]
        push_cast
        field_simp
      · field_simp
    have hNwA : (N : L) * w ∈ S.A := by rw [hNw]; exact S.A.add_mem hzA (S.A.sub_mem hcA hshz)
    have hENw : S.E ((N : L) * w) = (b.eval κ'' S X) ^ N := by
      rw [hNw, S.E_add _ hzA _ (S.A.sub_mem hcA hshz), hzE, sub_eq_add_neg,
        S.E_add _ hcA _ (S.A.neg_mem hshz), hcE, ← hbv, ← map_pow, hpow, map_mul, h.2.2.1,
        radProd_eq_zprod, map_zprod]
      have hne := S.E_neg_mul hshz
      set Z := zprod (vecOf k s.n) fun j => φ (s.T.rad j)
      linear_combination (Z * κ'' (combB σ Lg m)) * hne
    have h1 : (N : L) * w = (N : L) * S.Lg (b.eval κ'' S X) := by
      rw [← S.Lg_E _ hNwA, hENw, S.Lg_pow hP]
    exact mul_left_cancel₀ hNL h1

end Visit

section WalkRep

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

theorem VisitedC.len {σ : List K} {Lg : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {a : AnnC K} (hv : VisitedC σ Lg sub s p a s') (hs : s.sh.length = s.n) :
    s'.sh.length = s'.n := by
  cases hv <;> first | exact hs | simp [StC.push, hs]

theorem VisitedC.sh_sub {σ : List K} {Lg : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {a : AnnC K} (hv : VisitedC σ Lg sub s p a s') : ∀ y ∈ s.sh, y ∈ s'.sh := by
  cases hv <;> first | exact fun y hy => hy | exact fun y hy => List.mem_append_left _ hy

theorem VisitedC.genL_mem {σ : List K} {Lg : List (LedgerE K)} {sub : List (ExprK K)}
    {s s' : StC K} {p : ℕ} {a : AnnC K} (hv : VisitedC σ Lg sub s p a s') :
    ∀ h', a = .genL h' → h' ∈ s'.sh := by
  cases hv with
  | genL b vb hv0 hh hn hb =>
    intro h' heq
    cases heq
    exact List.mem_append_right _ (List.mem_singleton_self _)
  | _ => intro h' h; cases h

theorem VisitedC.regular_of {σ : List K} {Lg : List (LedgerE K)} {sub : List (ExprK K)}
    {s s' : StC K} {p : ℕ} {a : AnnC K} (hv : VisitedC σ Lg sub s p a s')
    (h : IsRegularTowerK s'.T) : IsRegularTowerK s.T := by
  cases hv <;> first | exact h | exact IsRegularTowerK.of_snoc h

variable {L : Type u} [Field L] [Differential L]

/-- **The walk gives an embedding** on a regular end state whose shifts lie in `A`. -/
theorem walkC_rep {κ'' : K →+* L} {e : ExprK K} {S : ExpLog L} {X : L} (hX : X′ = 1)
    (hκ : ∀ c, (κ'' c)′ = 0) (hdef : e.Defined κ'' S X) {σ : List K} {Lg : List (LedgerE K)}
    (hL : ∀ ent ∈ Lg, EntCons κ'' S σ ent)
    {vs : List (ℕ × AnnC K)} (hW : ∀ pa ∈ vs, ∀ u h, pa.2 ≠ .genW u h)
    (hdiv : ∀ pa ∈ vs, ∀ d c q m, pa.2 = .genE d c q m → ∀ y ∈ S.A, y / (d : L) ∈ S.A)
    {s : StC K} (hw : walkC σ Lg e.subterms vs = .ok s) (hreg : IsRegularTowerK s.T)
    (hsh : ∀ y ∈ s.sh, κ'' y ∈ S.A) : ∃ φ, InvC κ'' e.subterms S X s φ := by
  have hloc := (ExprK.defined_iff κ'' S X e).mp hdef
  have key := walkC_induction' (σ := σ) (L := Lg) (sub := e.subterms)
    (fun s => s.sh.length = s.n ∧ (IsRegularTowerK s.T → (∀ y ∈ s.sh, κ'' y ∈ S.A) →
      ∃ φ, InvC κ'' e.subterms S X s φ)) ?_ ?_ hW hw
  · exact key.2 hreg hsh
  · refine ⟨rfl, fun _ _ => ?_⟩
    obtain ⟨φ, hD, hx, hc⟩ := exists_baseC κ'' hκ X hX
    refine ⟨φ, ?_⟩
    unfold InvC
    exact ⟨hD, hx, hc, fun pv hpv => absurd hpv (List.not_mem_nil), fun j => Fin.elim0 j⟩
  · intro s p a s' hmem _ hv ⟨hs, ih⟩
    refine ⟨hv.len hs, fun hreg' hsh' => ?_⟩
    obtain ⟨φ, hφ⟩ := ih (hv.regular_of hreg') (fun y hy => hsh' y (hv.sh_sub y hy))
    refine InvC.visit hloc hκ hL hv hs (fun j => hsh' _ (hv.sh_sub _ ?_))
      (fun h' ha => hsh' _ (hv.genL_mem h' ha)) (fun d c q m ha => hdiv _ hmem d c q m ha) hreg' hφ
    simp only [StC.shF]
    rw [List.getD_eq_getElem _ _ (by rw [hs]; exact j.isLt)]
    exact List.getElem_mem _

end WalkRep

section S1

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

set_option linter.unusedSimpArgs false in
/-- A checked certificate without a descent: the walk, every subterm visited, the tower regular,
and the output read off the end state. -/
theorem repOfC_ok_none {ι : K₀ → K} {J : ℕ} {σ : List K} {e : ExprK K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none) :
    ∃ s, walkC σ c.ledger e.subterms c.visit = .ok s ∧ s.val.length = e.subterms.length ∧
      IsRegularTowerK s.T ∧ ∃ v, s.get (e.subterms.length - 1) = some v ∧
        o = ⟨s.n, s.T, s.val, s.sh, v, c.ledger, none⟩ := by
  unfold repOfC at h
  by_cases h1 : σ.length = J
  swap; · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2 : ledgerOK J c.ledger = true
  swap; · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2' : exactOK c.ledger c.visit = true
  swap; · simp [h1, h2, h2', throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  cases hw : walkC σ c.ledger e.subterms c.visit with
  | error m => simp [h1, h2, h2', hw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  | ok s =>
    by_cases h3 : s.val.length = e.subterms.length
    swap; · simp [h1, h2, h2', hw, h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    cases hv : s.get (e.subterms.length - 1) with
    | none => simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    | some v =>
      cases hc : c.descent with
      | none =>
        by_cases h4 : regularS s.T = true
        swap; · simp [h1, h2, h2', hw, h3, hv, hc, h4, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
        simp [h1, h2, h2', hw, h3, hv, hc, h4, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
        subst h
        exact ⟨s, rfl, h3, (PF.regularS_iff _).mp h4, v, hv, rfl⟩
      | some dd =>
        exfalso
        simp [h1, h2, h2', hw, h3, hv, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
        split_ifs at h <;> first | (cases h; simp at hd) | cases h

/-- `CertInA`'s specialization is the reading `κ'` on the subring the symbols generate over `K₀`,
when `κ'` extends `κ` and the symbols' values are `κ'`'s. -/
theorem certInA_psi {C : Type u} [Field C] {ι : K₀ → K} {σ : List K} (κ' : K →+* C)
    (κ : K₀ →+* C) (hκι : ∀ c₀, κ' (ι c₀) = κ c₀)
    (ψ : Subring.closure (Set.range ι ∪ {y | y ∈ σ}) →+* C)
    (h1 : ∀ c₀ (h : ι c₀ ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ})), ψ ⟨ι c₀, h⟩ = κ c₀)
    (h2 : ∀ i < σ.length, ∀ h : σ.getD i 0 ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ}),
      ψ ⟨σ.getD i 0, h⟩ = (σ.map κ').getD i 0) :
    ∀ y (hy : y ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ})), ψ ⟨y, hy⟩ = κ' y := by
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c₀, rfl⟩ | hx
    · rw [h1, hκι]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := h2 i hi (by rw [List.getD_eq_getElem _ _ hi]; exact Subring.subset_closure (Or.inr hx))
      simp only [List.getD_eq_getElem _ _ hi] at this
      rw [this, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  | zero => exact (map_zero ψ).trans (map_zero κ').symm
  | one => exact (map_one ψ).trans (map_one κ').symm
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : Subring.closure _) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, ihx, ihy,
      map_add]
  | neg x hx ih => rw [show (⟨-x, _⟩ : Subring.closure _) = -⟨x, hx⟩ from rfl, map_neg, ih, map_neg]
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : Subring.closure _) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, ihx, ihy,
      map_mul]

/-- **TB-S1′ (ADR 0063 E3, option (i)). TB-S1 with the certificate read through `κ'`** (`CertInAκ`,
no subring specialization): the same proof, without `ψ`. -/
theorem repOfC_sound_κ (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)
    (hW : c.hasW = false) {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :
    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
      CertInAκ σ c o κ' S →
      LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧
        φ o.top = e.eval ((algebraMap C L).comp κ') S X := by
  obtain ⟨s, hw, hl, hreg, v, hv, rfl⟩ := repOfC_ok_none h hd
  have hW' : ∀ pa ∈ c.visit, ∀ u h, pa.2 ≠ .genW u h := by
    intro pa hpa u h' heq
    have : c.hasW = true := List.any_eq_true.mpr ⟨pa, hpa, by rw [heq]⟩
    rw [hW] at this; cases this
  refine ⟨hreg, ?_, ?_⟩
  · have hpos : PosInvC e.subterms s :=
      walkC_induction' (PosInvC e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
        (fun _ _ _ _ _ hn hv h => h.visit hn hv) hW' hw
    exact hpos.covers hl
  · intro κ' hκ' S X hX hA hLC hdef
    obtain ⟨h3, h4⟩ := hA
    have hL : ∀ ent ∈ c.ledger, EntCons ((algebraMap C L).comp κ') S σ ent :=
      fun ent hent => hLC ent hent
    have hsh : ∀ y ∈ s.sh, ((algebraMap C L).comp κ') y ∈ S.A :=
      fun y hy => h3 y (List.mem_append_left _ hy)
    obtain ⟨φ, hD, hx, hc, hvals, -⟩ := walkC_rep hX hκ' hdef hL hW'
      (fun pa hpa d cv q m ha => h4 pa hpa d cv q m ha) hw hreg hsh
    refine ⟨φ, ⟨hD, hx, hc, hvals⟩, ?_⟩
    rw [hvals _ (StC.mem_val_of_get hv), getD_of_getElem?K (ExprK.getElem?_subterms_last e)]

/-- `CertInA` at `κ'` (its `ψ` agreeing with `κ'` on `ι(K₀)[σ]`, `certInA_psi`) gives `CertInAκ`. -/
theorem certInAκ_of_certInA {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    {ι : K₀ → K} {σ : List K} {c : RepCertC K₀ K} {o : RepOutC K₀ K} (κ' : K →+* C)
    (κ : K₀ →+* C) (hκι : ∀ c₀, κ' (ι c₀) = κ c₀) {S : ExpLog L}
    (hA : CertInA ι σ c o κ (σ.map κ') S) : CertInAκ σ c o κ' S := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := hA
  have hψ := certInA_psi κ' κ hκι ψ h1 h2
  refine ⟨fun y hy => ?_, h4⟩
  obtain ⟨hy', hA⟩ := h3 y hy
  rw [hψ] at hA; exact hA

/-- **TB-S1 (v3). The checker, generic symbols.** Without a descent and without witness generators,
a checked certificate gives a tower regular over `K'`, a value for every subterm, and, for every
reading `κ'` of `K'` consistent with the ledger, in every structure where `e` is defined and the
certificate's `CertInA` holds at `κ'`, a differential embedding sending each subterm's value to its
evaluation. (ADR 0063 E3: from TB-S1′, `repOfC_sound_κ`.) -/
theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)
    (hW : c.hasW = false) {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :
    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
      ∀ κ : K₀ →+* C, (∀ c₀, κ' (ι c₀) = κ c₀) → CertInA ι σ c o κ (σ.map κ') S →
      LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧
        φ o.top = e.eval ((algebraMap C L).comp κ') S X := by
  obtain ⟨hreg, hcov, hmain⟩ := repOfC_sound_κ (C := C) (L := L) ι J σ e c o h hd hW
  exact ⟨hreg, hcov, fun κ' hκ' S X hX κ hκι hA hLC hdef =>
    hmain κ' hκ' S X hX (certInAκ_of_certInA κ' κ hκι hA) hLC hdef⟩

end S1

end Risch.TB
