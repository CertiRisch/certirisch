import Risch.TB.Spec2

/-!
# ADR 0055 stage 2b-i: the exact specialization with complex identities

TB-S2a's invariant (`SpecInvC`) reads both the values and the generators' identities in one
`ExpLog`. TB-S8 and TB-S6's `undefined` exits need the values in `cS r` (the input's meaning) while
the identities hold in a larger exponential: witness generators are complex logarithms of their
pieces, and (alternative (4)) a fresh symbol's value is the actual offset at its node, possibly
non-real. So the identities are read in a `CExp` (an additive group with an exponential satisfying
the addition and derivative laws, no logarithm), compatible with the `ExpLog` on its domain.

A log rewrite (`rwL`) is exact when its combination is real-type (`S.Lg_E`, as in TB-S2a) or when the
run's choice of symbol values makes it so (the fresh entries); the visit lemma takes either.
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

/-! ## A complex exponential -/

/-- An exponential on an additive subgroup, closed under division by naturals: the addition law,
nonvanishing, and the derivative law. No logarithm. -/
structure CExp (L : Type u) [Field L] [Differential L] where
  A : AddSubgroup L
  E : L → L
  E_add : ∀ a ∈ A, ∀ b ∈ A, E (a + b) = E a * E b
  E_ne : ∀ a ∈ A, E a ≠ 0
  deriv_E : ∀ a ∈ A, (E a)′ = a′ * E a
  div_mem : ∀ a ∈ A, ∀ d : ℕ, a / (d : L) ∈ A

namespace CExp

variable {L : Type u} [Field L] [Differential L] (C : CExp L)

theorem E_zero : C.E 0 = 1 := by
  have h := C.E_add 0 C.A.zero_mem 0 C.A.zero_mem
  rw [add_zero] at h
  have hne := C.E_ne 0 C.A.zero_mem
  have : C.E 0 * (C.E 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact absurd h0 hne
  · exact sub_eq_zero.mp h1

theorem E_neg_mul {a : L} (ha : a ∈ C.A) : C.E (-a) * C.E a = 1 := by
  rw [← C.E_add _ (C.A.neg_mem ha) _ ha, neg_add_cancel, C.E_zero]

theorem E_nsmul {a : L} (ha : a ∈ C.A) : ∀ n : ℕ, C.E ((n : L) * a) = C.E a ^ n
  | 0 => by simp [C.E_zero]
  | n + 1 => by
    have hn : (n : L) * a ∈ C.A := by rw [← nsmul_eq_mul]; exact C.A.nsmul_mem ha n
    rw [Nat.cast_succ, add_mul, one_mul, C.E_add _ hn _ ha, E_nsmul ha n, pow_succ]

theorem E_zsmul {a : L} (ha : a ∈ C.A) (z : ℤ) : C.E ((z : L) * a) = C.E a ^ z := by
  cases z with
  | ofNat n => simpa using C.E_nsmul ha n
  | negSucc n =>
    have hn : ((n + 1 : ℕ) : L) * a ∈ C.A := by
      rw [← nsmul_eq_mul]; exact C.A.nsmul_mem ha _
    have h1 := C.E_neg_mul hn
    rw [C.E_nsmul ha] at h1
    rw [zpow_negSucc, Int.cast_negSucc, neg_mul]
    exact eq_inv_of_mul_eq_one_left h1

theorem zcomb_mem {m : ℕ} (k : Fin m → ℤ) {g : Fin m → L} (hg : ∀ j, g j ∈ C.A) :
    zcomb k g ∈ C.A :=
  C.A.sum_mem fun j _ => by rw [← zsmul_eq_mul]; exact C.A.zsmul_mem (hg j) _

theorem E_sum {ι : Type*} (s : Finset ι) {g : ι → L} (hg : ∀ j ∈ s, g j ∈ C.A) :
    C.E (∑ j ∈ s, g j) = ∏ j ∈ s, C.E (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [C.E_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      C.E_add _ (hg a (Finset.mem_insert_self a s)) _
        (C.A.sum_mem fun j hj => hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

theorem E_zcomb {m : ℕ} (k : Fin m → ℤ) {g : Fin m → L} (hg : ∀ j, g j ∈ C.A) :
    C.E (zcomb k g) = zprod k fun j => C.E (g j) := by
  rw [zcomb, C.E_sum _ fun j _ => by rw [← zsmul_eq_mul]; exact C.A.zsmul_mem (hg j) _, zprod]
  exact Finset.prod_congr rfl fun j _ => C.E_zsmul (hg j) _

end CExp

/-- **Compatibility**: the `ExpLog`'s domain lies in the `CExp`'s, where the exponentials agree. -/
structure Compat {L : Type u} [Field L] [Differential L] (S : ExpLog L) (C : CExp L) : Prop where
  hA : ∀ a ∈ S.A, a ∈ C.A
  hE : ∀ a ∈ S.A, C.E a = S.E a

/-! ## The ledger's identities in a `CExp` -/

section LedgerC

open LocalSpecF

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- An entry's identity in a `CExp` (per flag). -/
def FlagIdC (C : CExp L) (ent : LedgerE K) (a b : L) : Prop :=
  match ent with
  | .logK _ _ _ true => C.E (2 * a) = b ^ 2
  | _ => C.E a = b

theorem flagIdC_pow (C : CExp L) (ent : LedgerE K) {a b : L} (ha : a ∈ C.A)
    (h : FlagIdC C ent a b) (z : ℤ) (hz : absOK ent z = true) : C.E ((z : L) * a) = b ^ z := by
  cases ent with
  | logK i c bb ab =>
    cases ab with
    | false =>
      have hb' : C.E a = b := h
      rw [C.E_zsmul ha, hb']
    | true =>
      have hb' : C.E (2 * a) = b ^ 2 := h
      have hz' : z % 2 = 0 := by simpa [absOK] using hz
      obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by omega⟩
      have h2 : (2 : L) * a ∈ C.A := by rw [two_mul]; exact C.A.add_mem ha ha
      rw [show ((2 * w : ℤ) : L) * a = (w : L) * (2 * a) by push_cast; ring, C.E_zsmul h2, hb',
        zpow_mul]
      norm_cast
  | expK i a' =>
    have hb' : C.E a = b := h
    rw [C.E_zsmul ha, hb']

theorem flagIdC_ne (C : CExp L) (ent : LedgerE K) {a b : L} (ha : a ∈ C.A)
    (h : FlagIdC C ent a b) : b ≠ 0 := by
  have := flagIdC_pow C ent ha h 2 (by cases ent with
    | logK i c bb ab => cases ab <;> rfl
    | expK => rfl)
  intro hb
  have h2 : ((2 : ℤ) : L) * a ∈ C.A := by rw [← zsmul_eq_mul]; exact C.A.zsmul_mem ha 2
  have hne := C.E_ne _ h2
  rw [this, hb] at hne
  exact hne (by norm_num)

/-- **The ledger's identities read by `P0`, combined**, in a `CExp`. -/
theorem ledger_combC (P0 : Const.LocalSpec (0 : Derivation ℤ K K) L) (C : CExp L) (σ : List K) :
    ∀ (Lg : List (LedgerE K)), (∀ ent ∈ Lg, ent.a σ ∈ P0.A ∧ ent.b σ ∈ P0.A ∧
      F P0 (ent.a σ) ∈ C.A ∧ FlagIdC C ent (F P0 (ent.a σ)) (F P0 (ent.b σ))) →
      ∀ m : List ℤ, absEven Lg m = true →
        combA σ Lg m ∈ P0.A ∧ combB σ Lg m ∈ P0.A ∧ F P0 (combA σ Lg m) ∈ C.A ∧
        C.E (F P0 (combA σ Lg m)) = F P0 (combB σ Lg m)
  | [], _, m, _ => by
    simp only [combA, combB, List.zip_nil_left, List.foldr_nil]
    exact ⟨P0.A.zero_mem, P0.A.one_mem, by rw [F_zero]; exact C.A.zero_mem,
      by rw [F_zero, F_one, C.E_zero]⟩
  | ent :: Lg, _, [], _ => by
    simp only [combA, combB, List.zip_nil_right, List.foldr_nil]
    exact ⟨P0.A.zero_mem, P0.A.one_mem, by rw [F_zero]; exact C.A.zero_mem,
      by rw [F_zero, F_one, C.E_zero]⟩
  | ent :: Lg, hL, z :: m, hev => by
    rw [absEven_cons, Bool.and_eq_true] at hev
    obtain ⟨hcA, hcB, hFA, hE⟩ :=
      ledger_combC P0 C σ Lg (fun e he => hL e (List.mem_cons_of_mem _ he)) m hev.2
    obtain ⟨ha, hb, hFa, hEab⟩ := hL ent List.mem_cons_self
    have hb0 : F P0 (ent.b σ) ≠ 0 := flagIdC_ne C ent hFa hEab
    obtain ⟨hbz, hbzv⟩ := zpow_mem hb z (fun _ => hb0)
    have hza : (z : K) * ent.a σ ∈ P0.A := P0.A.mul_mem (intCast_mem P0.A z) ha
    have hzF : F P0 ((z : K) * ent.a σ) = (z : L) * F P0 (ent.a σ) := by
      rw [F_mul (intCast_mem P0.A z) ha, F_intCast]
    have hzA : (z : L) * F P0 (ent.a σ) ∈ C.A := by rw [← zsmul_eq_mul]; exact C.A.zsmul_mem hFa z
    have hc : combA σ (ent :: Lg) (z :: m) = (z : K) * ent.a σ + combA σ Lg m := by
      simp [combA, List.zip_cons_cons, List.foldr_cons]
    have hd : combB σ (ent :: Lg) (z :: m) = ent.b σ ^ z * combB σ Lg m := by
      simp [combB, List.zip_cons_cons, List.foldr_cons, zpowB_eq]
    rw [hc, hd]
    refine ⟨P0.A.add_mem hza hcA, P0.A.mul_mem hbz hcB, ?_, ?_⟩
    · rw [F_add hza hcA, hzF]; exact C.A.add_mem hzA hFA
    · rw [F_add hza hcA, hzF, C.E_add _ hzA _ hFA, hE, F_mul hbz hcB, hbzv,
        flagIdC_pow C ent hFa hEab z hev.1]

end LedgerC

/-! ## The invariant -/

section SpecR

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
  [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- **The exact specialization's invariant** at a state: a local, `D`-compatible specialization of
the level reading the constants as `P0`, `x ↦ X`, every visited value as the evaluation (in `S`)
of its subterm, and every generator's `θⱼ`, `ρⱼ` with the identity `E(ψ θⱼ) = ψ ρⱼ · E(ψ₀ hⱼ)` in
the `CExp`. -/
structure SpecInvR (P0 : Const.LocalSpec (0 : Derivation ℤ K K) L) (κ'' : K₀ →+* L) (e₀ : ExprK K₀)
    (S : ExpLog L) (C : CExp L) (X : L) (s : StC K) where
  P : Const.LocalSpec s.T.D L
  hx : LvlK.x s.n ∈ P.A ∧ F P (LvlK.x s.n) = X
  hc : ∀ c ∈ P0.A, LvlK.cst s.n c ∈ P.A ∧ F P (LvlK.cst s.n c) = F P0 c
  hval : ∀ pv ∈ s.val, pv.2 ∈ P.A ∧ F P pv.2 = (e₀.subterms.getD pv.1 .x).eval κ'' S X
  hθ : ∀ j, s.T.theta j ∈ P.A ∧ s.T.rad j ∈ P.A ∧ F P (s.T.theta j) ∈ C.A ∧
    C.E (F P (s.T.theta j)) = F P (s.T.rad j) * C.E (F P0 (s.shF j))

variable {P0 : Const.LocalSpec (0 : Derivation ℤ K K) L} {κ'' : K₀ →+* L} {e₀ : ExprK K₀}
  {S : ExpLog L} {C : CExp L} {X : L}

theorem SpecInvR.child {ι : K₀ → K} (hι : Function.Injective ι) {s : StC K}
    (I : SpecInvR P0 κ'' e₀ S C X s) {p : ℕ} {node₀ b₀ : ExprK K₀}
    (hn₀ : e₀.subterms[p]? = some node₀) (hc : b₀ ∈ node₀.children) {vb : LvlK K s.n}
    (hb : s.get (posOf (e₀.mapC ι).subterms (b₀.mapC ι)) = some vb) :
    vb ∈ I.P.A ∧ F I.P vb = b₀.eval κ'' S X := by
  obtain ⟨h, hv⟩ := I.hval _ (StC.mem_val_of_get hb)
  refine ⟨h, ?_⟩
  rw [hv, subterms_mapC hι, posOf_map hι, getD_of_getElem?K (getElem?_posOf
    (ExprK.child_mem_subterms (List.mem_of_getElem? hn₀) hc))]

theorem SpecInvR.rad_ne_zero {s : StC K} (I : SpecInvR P0 κ'' e₀ S C X s) (j : Fin s.n) :
    F I.P (s.T.rad j) ≠ 0 := by
  intro h0
  obtain ⟨-, -, hA, hE⟩ := I.hθ j
  rw [h0, zero_mul] at hE
  exact C.E_ne _ hA hE

theorem SpecInvR.set {s : StC K} (I : SpecInvR P0 κ'' e₀ S C X s) (p : ℕ) (v : LvlK K s.n)
    (h : v ∈ I.P.A) (hv : F I.P v = (e₀.subterms.getD p .x).eval κ'' S X) :
    Nonempty (SpecInvR P0 κ'' e₀ S C X (s.set p v)) := by
  refine ⟨⟨I.P, I.hx, I.hc, ?_, I.hθ⟩⟩
  intro pv hpv
  change pv ∈ s.val ++ [(p, v)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact I.hval pv hpv
  · rw [List.mem_singleton.mp hpv]; exact ⟨h, hv⟩

/-- The pushed state's old generators keep their identities. -/
theorem SpecInvR.old_gen {s : StC K} (I : SpecInvR P0 κ'' e₀ S C X s) (st : StepK K s.n)
    (Q : Const.LocalSpec (s.T.snoc st).D L)
    (hup : ∀ a ∈ I.P.A, LvlK.up a ∈ Q.A ∧ F Q (LvlK.up a) = F I.P a) (i : Fin s.n) {h' : K}
    (hsh : h' = s.shF i) :
    (s.T.snoc st).theta i.castSucc ∈ Q.A ∧ (s.T.snoc st).rad i.castSucc ∈ Q.A ∧
      F Q ((s.T.snoc st).theta i.castSucc) ∈ C.A ∧
      C.E (F Q ((s.T.snoc st).theta i.castSucc)) =
        F Q ((s.T.snoc st).rad i.castSucc) * C.E (F P0 h') := by
  obtain ⟨hθ, hρ, hA, hE⟩ := I.hθ i
  obtain ⟨hθ', hθv⟩ := hup _ hθ
  obtain ⟨hρ', hρv⟩ := hup _ hρ
  rw [thetaK_castSucc, radK_castSucc, hsh]
  exact ⟨hθ', hρ', hθv ▸ hA, by rw [hθv, hρv]; exact hE⟩

theorem SpecInvR.push {s : StC K} (hs : s.sh.length = s.n) (I : SpecInvR P0 κ'' e₀ S C X s)
    (st : StepK K s.n) (p : ℕ) (hh : K) (f : LvlK K (s.n + 1) → LvlK K (s.n + 1))
    (Q : Const.LocalSpec (s.T.snoc st).D L)
    (hup : ∀ a ∈ I.P.A, LvlK.up a ∈ Q.A ∧ F Q (LvlK.up a) = F I.P a)
    (hv : f (LvlK.t s.n) ∈ Q.A ∧ F Q (f (LvlK.t s.n)) = (e₀.subterms.getD p .x).eval κ'' S X)
    (hlast : (s.T.snoc st).theta (Fin.last s.n) ∈ Q.A ∧ (s.T.snoc st).rad (Fin.last s.n) ∈ Q.A ∧
      F Q ((s.T.snoc st).theta (Fin.last s.n)) ∈ C.A ∧
      C.E (F Q ((s.T.snoc st).theta (Fin.last s.n))) =
        F Q ((s.T.snoc st).rad (Fin.last s.n)) * C.E (F P0 hh)) :
    Nonempty (SpecInvR P0 κ'' e₀ S C X (s.push st p hh f)) := by
  refine ⟨⟨Q, ?_, fun c hc => ?_, ?_, ?_⟩⟩
  · obtain ⟨hx, hxv⟩ := I.hx
    obtain ⟨h, hv⟩ := hup _ hx
    exact ⟨h, hv.trans hxv⟩
  · obtain ⟨h0, hv0⟩ := I.hc c hc
    obtain ⟨h, hv⟩ := hup _ h0
    exact ⟨h, hv.trans hv0⟩
  · intro pv hpv
    change pv ∈ s.val.map (fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, f (LvlK.t s.n))] at hpv
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
      obtain ⟨h0, hv0⟩ := I.hval pv0 hpv0
      obtain ⟨h, hv⟩ := hup _ h0
      exact ⟨h, hv.trans hv0⟩
    · rw [List.mem_singleton.mp hpv]; exact hv
  · intro j
    change Fin (s.n + 1) at j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [StC.shF_push_last s hs]; exact hlast
    · exact I.old_gen st Q hup i (StC.shF_push_castSucc s hs st p hh f i)

theorem StC.shF_pushW_castSucc (s : StC K) (hs : s.sh.length = s.n) (st : StepK K s.n) (h : K)
    (i : Fin s.n) : (s.pushW st h).shF i.castSucc = s.shF i := by
  simp only [StC.shF, StC.pushW, Fin.val_castSucc]
  rw [List.getD_append _ _ _ _ (by rw [hs]; exact i.isLt)]

theorem StC.shF_pushW_last (s : StC K) (hs : s.sh.length = s.n) (st : StepK K s.n) (h : K) :
    (s.pushW st h).shF (Fin.last s.n) = h := by
  simp only [StC.shF, StC.pushW, Fin.val_last]
  rw [List.getD_append_right _ _ _ _ (by rw [hs]), hs, Nat.sub_self]
  rfl

theorem SpecInvR.pushW {s : StC K} (hs : s.sh.length = s.n) (I : SpecInvR P0 κ'' e₀ S C X s)
    (st : StepK K s.n) (hh : K) (Q : Const.LocalSpec (s.T.snoc st).D L)
    (hup : ∀ a ∈ I.P.A, LvlK.up a ∈ Q.A ∧ F Q (LvlK.up a) = F I.P a)
    (hlast : (s.T.snoc st).theta (Fin.last s.n) ∈ Q.A ∧ (s.T.snoc st).rad (Fin.last s.n) ∈ Q.A ∧
      F Q ((s.T.snoc st).theta (Fin.last s.n)) ∈ C.A ∧
      C.E (F Q ((s.T.snoc st).theta (Fin.last s.n))) =
        F Q ((s.T.snoc st).rad (Fin.last s.n)) * C.E (F P0 hh)) :
    Nonempty (SpecInvR P0 κ'' e₀ S C X (s.pushW st hh)) := by
  refine ⟨⟨Q, ?_, fun c hc => ?_, ?_, ?_⟩⟩
  · obtain ⟨hx, hxv⟩ := I.hx
    obtain ⟨h, hv⟩ := hup _ hx
    exact ⟨h, hv.trans hxv⟩
  · obtain ⟨h0, hv0⟩ := I.hc c hc
    obtain ⟨h, hv⟩ := hup _ h0
    exact ⟨h, hv.trans hv0⟩
  · intro pv hpv
    change pv ∈ s.val.map (fun pv => (pv.1, LvlK.up pv.2)) at hpv
    obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
    obtain ⟨h0, hv0⟩ := I.hval pv0 hpv0
    obtain ⟨h, hv⟩ := hup _ h0
    exact ⟨h, hv.trans hv0⟩
  · intro j
    change Fin (s.n + 1) at j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [StC.shF_pushW_last s hs]; exact hlast
    · exact I.old_gen st Q hup i (StC.shF_pushW_castSucc s hs st hh i)

/-- **The extension relation**: the old generators keep their values. -/
def SpecInvR.Ext {s s' : StC K} (I : SpecInvR P0 κ'' e₀ S C X s) (I' : SpecInvR P0 κ'' e₀ S C X s') :
    Prop :=
  ∃ hn : s.n ≤ s'.n, ∀ j : Fin s.n, F I'.P (s'.T.theta (Fin.castLE hn j)) = F I.P (s.T.theta j)

/-- A new generator (if any) has the value `τ`. -/
def SpecInvR.NewTh {s s' : StC K} (I' : SpecInvR P0 κ'' e₀ S C X s') (τ : L) : Prop :=
  ∀ h : s.n < s'.n, F I'.P (s'.T.theta ⟨s.n, h⟩) = τ

theorem SpecInvR.setE {s : StC K} (I : SpecInvR P0 κ'' e₀ S C X s) (p : ℕ) (v : LvlK K s.n)
    (h : v ∈ I.P.A) (hv : F I.P v = (e₀.subterms.getD p .x).eval κ'' S X) (τ : L) :
    ∃ I' : SpecInvR P0 κ'' e₀ S C X (s.set p v), I.Ext I' ∧ I'.NewTh (s := s) τ := by
  refine ⟨⟨I.P, I.hx, I.hc, ?_, I.hθ⟩, ⟨le_rfl, fun j => rfl⟩, fun h' => absurd h' (lt_irrefl _)⟩
  intro pv hpv
  change pv ∈ s.val ++ [(p, v)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact I.hval pv hpv
  · rw [List.mem_singleton.mp hpv]; exact ⟨h, hv⟩

theorem SpecInvR.pushE {s : StC K} (hs : s.sh.length = s.n) (I : SpecInvR P0 κ'' e₀ S C X s)
    (st : StepK K s.n) (p : ℕ) (hh : K) (f : LvlK K (s.n + 1) → LvlK K (s.n + 1))
    (Q : Const.LocalSpec (s.T.snoc st).D L)
    (hup : ∀ a ∈ I.P.A, LvlK.up a ∈ Q.A ∧ F Q (LvlK.up a) = F I.P a)
    (hv : f (LvlK.t s.n) ∈ Q.A ∧ F Q (f (LvlK.t s.n)) = (e₀.subterms.getD p .x).eval κ'' S X)
    (hlast : (s.T.snoc st).theta (Fin.last s.n) ∈ Q.A ∧ (s.T.snoc st).rad (Fin.last s.n) ∈ Q.A ∧
      F Q ((s.T.snoc st).theta (Fin.last s.n)) ∈ C.A ∧
      C.E (F Q ((s.T.snoc st).theta (Fin.last s.n))) =
        F Q ((s.T.snoc st).rad (Fin.last s.n)) * C.E (F P0 hh))
    (τ : L) (hτ : F Q ((s.T.snoc st).theta (Fin.last s.n)) = τ) :
    ∃ I' : SpecInvR P0 κ'' e₀ S C X (s.push st p hh f), I.Ext I' ∧ I'.NewTh (s := s) τ := by
  refine ⟨⟨Q, ?_, fun c hc => ?_, ?_, ?_⟩, ⟨Nat.le_succ _, fun j => ?_⟩, fun h' => hτ⟩
  · obtain ⟨hx, hxv⟩ := I.hx
    obtain ⟨h, hv⟩ := hup _ hx
    exact ⟨h, hv.trans hxv⟩
  · obtain ⟨h0, hv0⟩ := I.hc c hc
    obtain ⟨h, hv⟩ := hup _ h0
    exact ⟨h, hv.trans hv0⟩
  · intro pv hpv
    change pv ∈ s.val.map (fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, f (LvlK.t s.n))] at hpv
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
      obtain ⟨h0, hv0⟩ := I.hval pv0 hpv0
      obtain ⟨h, hv⟩ := hup _ h0
      exact ⟨h, hv.trans hv0⟩
    · rw [List.mem_singleton.mp hpv]; exact hv
  · intro j
    change Fin (s.n + 1) at j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [StC.shF_push_last s hs]; exact hlast
    · exact I.old_gen st Q hup i (StC.shF_push_castSucc s hs st p hh f i)
  · change F Q ((s.T.snoc st).theta (Fin.castSucc j)) = _
    rw [thetaK_castSucc]
    exact (hup _ (I.hθ j).1).2

/-- **The base state**: `P0` extended by `x ↦ X`. -/
theorem SpecInvR.init (hX : X′ = 1) : Nonempty (SpecInvR P0 κ'' e₀ S C X StC.init) := by
  obtain ⟨Q, hup, hX0, hXv⟩ := P0.extend (CompPoly.CPolynomial.C 1) (Polynomial.C 1)
    (by
      let _ : Differential K := ⟨0⟩
      simp [Frac.tpRF, Const.emb]) X (by simp [Const.ev, hX])
  let Q' : Const.LocalSpec (StC.init : StC K).T.D L := Q
  have hX' : LvlK.x (StC.init : StC K).n ∈ Q'.A := hX0
  refine ⟨⟨Q', ⟨hX', by rw [F_of hX']; exact hXv⟩, fun c hc => ?_,
    fun pv hpv => absurd hpv List.not_mem_nil, fun j => Fin.elim0 j⟩⟩
  obtain ⟨h, hv⟩ := hup c hc
  have h' : LvlK.cst (StC.init : StC K).n c ∈ Q'.A := h
  exact ⟨h', by rw [F_of h', F_of hc]; exact hv⟩

end SpecR

/-! ## One visit -/

section VisitR

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
  [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]
variable {P0 : Const.LocalSpec (0 : Derivation ℤ K K) L} {κ'' : K₀ →+* L} {e₀ : ExprK K₀}
  {S : ExpLog L} {C : CExp L} {X : L}

/-- The `rwL` combination `N·w` read by a specialization: `Σ kⱼ ψθⱼ + ψ₀(Σ mᵢaᵢ) − ψ₀(Σ kⱼhⱼ)`. -/
noncomputable def rwLComb {s : StC K} (P : Const.LocalSpec s.T.D L) (σ : List K) (Lg : List (LedgerE K))
    (k m : List ℤ) : L :=
  (zcomb (vecOf k s.n) fun j => F P (s.T.theta j)) +
    (F P0 (combA σ Lg m) - F P0 (zcomb (vecOf k s.n) s.shF))

/-- The value a visit gives its new generator (`genL`: `Lg` of the argument plus the shift; `genE`:
`(b̂ − ψ₀ q + Σ cⱼθ̂ⱼ)/d`; otherwise none). -/
noncomputable def thNew {s : StC K} (P : Const.LocalSpec s.T.D L) (a : AnnC K) (p : ℕ) : L :=
  match a, e₀.subterms.getD p .x with
  | .genL hh, .log b₀ => S.Lg (b₀.eval κ'' S X) + F P0 hh
  | .genE d c q _, .exp b₀ =>
    (b₀.eval κ'' S X - F P0 q + zcomb (vecOf c s.n) fun j => F P (s.T.theta j)) / (d : L)
  | _, _ => 0

/-- **One visit keeps the exact specialization's invariant**, given the ledger's identities in the
`CExp`, and at a log rewrite either a real-type combination or the exact one. -/
theorem SpecInvR.visit {ι : K₀ → K} (hι : Function.Injective ι) (hcomp : Compat S C)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    (hP0 : ∀ c₀, ι c₀ ∈ P0.A ∧ F P0 (ι c₀) = κ'' c₀)
    {σ : List K} {Lg : List (LedgerE K)}
    (hL : ∀ ent ∈ Lg, ent.a σ ∈ P0.A ∧ ent.b σ ∈ P0.A ∧ F P0 (ent.a σ) ∈ C.A ∧
      FlagIdC C ent (F P0 (ent.a σ)) (F P0 (ent.b σ)))
    {s s' : StC K} {p : ℕ} {a : AnnC K} (hv : VisitedC σ Lg (e₀.mapC ι).subterms s p a s')
    (hs : s.sh.length = s.n) (hshA : ∀ j, s.shF j ∈ P0.A ∧ F P0 (s.shF j) ∈ C.A)
    (hnew : ∀ h', a = .genL h' → h' ∈ P0.A ∧ F P0 h' ∈ C.A)
    (I : SpecInvR P0 κ'' e₀ S C X s)
    (hrwL : ∀ N k m b₀, a = .rwL N k m → e₀.subterms[p]? = some (.log b₀) →
      rwLComb (P0 := P0) I.P σ Lg k m ∈ S.A ∨
        rwLComb (P0 := P0) I.P σ Lg k m = (N : L) * S.Lg (b₀.eval κ'' S X)) :
    ∃ I' : SpecInvR P0 κ'' e₀ S C X s', I.Ext I' ∧
      I'.NewTh (s := s) (thNew (P0 := P0) (κ'' := κ'') (S := S) (X := X) (e₀ := e₀) I.P a p) := by
  have _ : CharZero L := (RingHom.charZero_iff κ''.injective).mp inferInstance
  have hloc : ∀ {node₀ : ExprK K₀}, e₀.subterms[p]? = some node₀ → node₀.LocalOK κ'' S X :=
    fun hn => hdef _ (List.mem_of_getElem? hn)
  cases hv with
  | x hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    exact I.setE _ _ I.hx.1 (by rw [I.hx.2, getD_of_getElem?K hn₀]; rfl) _
  | cst c hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i c₀
    subst he
    obtain ⟨h, hv⟩ := I.hc _ (hP0 c₀).1
    exact I.setE _ _ h (by rw [hv, (hP0 c₀).2, getD_of_getElem?K hn₀]; rfl) _
  | add b c vb vc hn hb hc =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ c₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨h2, v2⟩ := I.child hι hn₀ (by simp [ExprK.children]) hc
    exact I.setE _ _ (I.P.A.add_mem h1 h2)
      (by rw [F_add h1 h2, v1, v2, getD_of_getElem?K hn₀]; rfl) _
  | mul b c vb vc hn hb hc =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ c₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨h2, v2⟩ := I.child hι hn₀ (by simp [ExprK.children]) hc
    exact I.setE _ _ (I.P.A.mul_mem h1 h2)
      (by rw [F_mul h1 h2, v1, v2, getD_of_getElem?K hn₀]; rfl) _
  | neg b vb hn hb =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    exact I.setE _ _ (I.P.A.neg_mem h1) (by rw [F_neg h1, v1, getD_of_getElem?K hn₀]; rfl) _
  | inv b vb hn hb h0 =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    have hF : F I.P vb ≠ 0 := by rw [v1]; exact hloc hn₀
    obtain ⟨hi, hiv⟩ := inv_mem h1 hF
    exact I.setE _ _ hi (by rw [hiv, v1, getD_of_getElem?K hn₀]; rfl) _
  | zpow b z vb hn hb h0 =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ z₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨hz, hzv⟩ := zpow_mem h1 z (fun hz => by rw [v1]; exact hloc hn₀ hz)
    exact I.setE _ _ hz (by rw [hzv, v1, getD_of_getElem?K hn₀]; rfl) _
  | genL b vb hv0 hh hn hb =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    have hP : b₀.eval κ'' S X ∈ S.P := hloc hn₀
    have hF : F I.P vb ≠ 0 := by rw [v1]; exact S.P_ne_zero _ hP
    obtain ⟨hh0, hhA⟩ := hnew hh rfl
    set τ := S.Lg (b₀.eval κ'' S X) + F P0 hh with hτdef
    have hτ : τ′ = F I.P (s.T.D vb) / F I.P vb := by
      rw [hτdef, map_add, S.deriv_Lg hP, F0_const hh0, add_zero, F_deriv h1, v1]
    obtain ⟨Q, hup, ht, htv⟩ := extend_log I.P hv0 h1 hF τ hτ
    obtain ⟨hcst, hcstv⟩ := I.hc hh hh0
    obtain ⟨hcu, hcuv⟩ := hup _ hcst
    have hcu' : LvlK.cst (s.n + 1) hh ∈ Q.A := hcu
    have hLgA : S.Lg (b₀.eval κ'' S X) ∈ C.A := hcomp.hA _ (S.Lg_mem _ hP)
    refine I.pushE hs _ p hh (fun t => t - LvlK.cst (s.n + 1) hh) Q hup
      ⟨Q.A.sub_mem ht hcu', ?_⟩ ?_ _ ?_
    · rw [F_sub ht hcu', htv, show F Q (LvlK.cst (s.n + 1) hh) = F Q (LvlK.up (LvlK.cst s.n hh))
        from rfl, hcuv, hcstv, hτdef, add_sub_cancel_right, getD_of_getElem?K hn₀]; rfl
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      obtain ⟨hu, huv⟩ := hup _ h1
      refine ⟨ht, hu, ?_, ?_⟩
      · rw [htv]; exact C.A.add_mem hLgA hhA
      · rw [htv, huv, v1, hτdef, C.E_add _ hLgA _ hhA, hcomp.hE _ (S.Lg_mem _ hP), S.E_Lg _ hP]
    · simp only [TowerK.theta, Fin.lastCases_last, thNew, getD_of_getElem?K hn₀]
      rw [htv]
  | genE b vb d c q m hn hb hd hlen hq =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    have hAS : b₀.eval κ'' S X ∈ S.A := hloc hn₀
    have hA : b₀.eval κ'' S X ∈ C.A := hcomp.hA _ hAS
    have hk : c.length = s.n := hlen.1
    obtain ⟨hcA0, hcB0, hcA, hcE⟩ := ledger_combC P0 C σ Lg hL m hlen.2.2
    have hθ : ∀ j, s.T.theta j ∈ I.P.A := fun j => (I.hθ j).1
    have hρ : ∀ j, s.T.rad j ∈ I.P.A := fun j => (I.hθ j).2.1
    obtain ⟨hz, hzv⟩ := combZ_memF I.P (vecOf c s.n) hθ
    obtain ⟨hshz0, hshzv⟩ := zcomb_memF (P := P0) (vecOf c s.n) (fun j => (hshA j).1)
    have hshzA : F P0 (zcomb (vecOf c s.n) s.shF) ∈ C.A := by
      rw [hshzv]; exact C.zcomb_mem _ fun j => (hshA j).2
    have hEθ : C.E (zcomb (vecOf c s.n) fun j => F I.P (s.T.theta j)) =
        zprod (vecOf c s.n) (fun j => F I.P (s.T.rad j)) * C.E (F P0 (zcomb (vecOf c s.n) s.shF)) := by
      rw [C.E_zcomb _ fun j => (I.hθ j).2.2.1, hshzv, C.E_zcomb _ fun j => (hshA j).2, ← zprod_mul]
      congr 1; funext j; exact (I.hθ j).2.2.2
    have hθA : (zcomb (vecOf c s.n) fun j => F I.P (s.T.theta j)) ∈ C.A :=
      C.zcomb_mem _ fun j => (I.hθ j).2.2.1
    have hq0 : q ∈ P0.A := by
      have : q = combA σ Lg m + s.shK c := by rw [← hq]; ring
      rw [this, s.shK_eq c hk hs]; exact P0.A.add_mem hcA0 hshz0
    have hqF : F P0 q = F P0 (combA σ Lg m) + F P0 (zcomb (vecOf c s.n) s.shF) := by
      rw [← F_add hcA0 hshz0, ← s.shK_eq c hk hs, ← hq, sub_add_cancel]
    obtain ⟨hcq, hcqv⟩ := I.hc q hq0
    have hdL : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hdA : ((d : ℕ) : LvlK K s.n) ∈ I.P.A := by exact_mod_cast intCast_mem I.P.A (d : ℤ)
    obtain ⟨hdi, hdiF⟩ := inv_mem hdA (by rw [F_natCast]; exact hdL)
    have hnum : vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta ∈ I.P.A :=
      I.P.A.add_mem (I.P.A.sub_mem h1 hcq) hz
    set N0 := b₀.eval κ'' S X - F P0 q + zcomb (vecOf c s.n) (fun j => F I.P (s.T.theta j)) with hN0
    have hargM : (vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK K s.n) ∈
        I.P.A := by rw [div_eq_mul_inv]; exact I.P.A.mul_mem hnum hdi
    have hargF : F I.P ((vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) /
        ((d : ℕ) : LvlK K s.n)) = N0 / (d : L) := by
      rw [div_eq_mul_inv, F_mul hnum hdi, hdiF, F_natCast, F_add (I.P.A.sub_mem h1 hcq) hz,
        F_sub h1 hcq, v1, hcqv, hzv, ← div_eq_mul_inv]
    have hN0A : N0 ∈ C.A := C.A.add_mem (C.A.sub_mem hA (by rw [hqF]; exact C.A.add_mem hcA hshzA)) hθA
    have hargA : N0 / (d : L) ∈ C.A := C.div_mem _ hN0A d
    set τ := C.E (N0 / (d : L)) with hτdef
    have hτ : τ′ = F I.P (s.T.D ((vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) /
        ((d : ℕ) : LvlK K s.n))) * τ := by
      rw [hτdef, C.deriv_E _ hargA, F_deriv hargM, hargF]
    obtain ⟨Q, hup, ht, htv⟩ := extend_exp I.P hargM τ hτ
    obtain ⟨hr, hrv⟩ := radProd_memF I.P (fun j => - vecOf c s.n j) hρ (fun j => I.rad_ne_zero j)
    obtain ⟨hcb, hcbv⟩ := I.hc _ hcB0
    have hcorr := I.P.A.mul_mem hr hcb
    obtain ⟨hcu, hcuv⟩ := hup _ hcorr
    obtain ⟨htd, htdv⟩ := LocalSpecF.pow_mem ht d
    refine I.pushE hs _ p 0 (fun t => npowB t d * LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad *
      LvlK.cst s.n (combB σ Lg m))) Q hup ⟨?_, ?_⟩ ?_ _ ?_
    · rw [npowB_eq]; exact Q.A.mul_mem htd hcu
    · rw [npowB_eq, F_mul htd hcu, htdv, hcuv, F_mul hr hcb, hrv, hcbv, htv, zprod_neg,
        getD_of_getElem?K hn₀]
      change _ = S.E (b₀.eval κ'' S X)
      rw [← hcomp.hE _ hAS]
      have hyd : τ ^ d = C.E N0 := by
        rw [hτdef, ← C.E_nsmul hargA, mul_div_cancel₀ _ hdL]
      have hsplit : N0 = b₀.eval κ'' S X + -(F P0 (combA σ Lg m)) +
          (-(F P0 (zcomb (vecOf c s.n) s.shF)) + zcomb (vecOf c s.n) fun j => F I.P (s.T.theta j)) := by
        rw [hN0, hqF]; ring
      rw [hyd, hsplit, C.E_add _ (C.A.add_mem hA (C.A.neg_mem hcA)) _
          (C.A.add_mem (C.A.neg_mem hshzA) hθA), C.E_add _ hA _ (C.A.neg_mem hcA),
        C.E_add _ (C.A.neg_mem hshzA) _ hθA, hEθ, ← hcE]
      have hne1 := C.E_neg_mul hshzA
      have hne2 := C.E_neg_mul hcA
      have hZ : (zprod (vecOf c s.n) fun j => F I.P (s.T.rad j)) ≠ 0 :=
        zprod_ne_zero _ _ fun j => I.rad_ne_zero j
      field_simp
      linear_combination (C.E (b₀.eval κ'' S X) * C.E (-F P0 (combA σ Lg m)) *
        C.E (F P0 (combA σ Lg m))) * hne1 + C.E (b₀.eval κ'' S X) * hne2
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      obtain ⟨hu, huv⟩ := hup _ hargM
      refine ⟨hu, ht, ?_, ?_⟩
      · rw [huv, hargF]; exact hargA
      · rw [huv, hargF, htv, F_zero, C.E_zero, mul_one]
    · simp only [TowerK.theta, Fin.lastCases_last, thNew, getD_of_getElem?K hn₀]
      rw [(hup _ hargM).2, hargF, hN0]
  | rwE b vb k m q hn hb hlen hvq hq =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    have hk : k.length = s.n := hlen.1
    obtain ⟨hcA0, hcB0, hcA, hcE⟩ := ledger_combC P0 C σ Lg hL m hlen.2.2
    have hθ : ∀ j, s.T.theta j ∈ I.P.A := fun j => (I.hθ j).1
    have hρ : ∀ j, s.T.rad j ∈ I.P.A := fun j => (I.hθ j).2.1
    obtain ⟨hz, hzv⟩ := combZ_memF I.P (vecOf k s.n) hθ
    obtain ⟨hshz0, hshzv⟩ := zcomb_memF (P := P0) (vecOf k s.n) (fun j => (hshA j).1)
    have hshzA : F P0 (zcomb (vecOf k s.n) s.shF) ∈ C.A := by
      rw [hshzv]; exact C.zcomb_mem _ fun j => (hshA j).2
    have hEθ : C.E (zcomb (vecOf k s.n) fun j => F I.P (s.T.theta j)) =
        zprod (vecOf k s.n) (fun j => F I.P (s.T.rad j)) * C.E (F P0 (zcomb (vecOf k s.n) s.shF)) := by
      rw [C.E_zcomb _ fun j => (I.hθ j).2.2.1, hshzv, C.E_zcomb _ fun j => (hshA j).2, ← zprod_mul]
      congr 1; funext j; exact (I.hθ j).2.2.2
    have hθA : (zcomb (vecOf k s.n) fun j => F I.P (s.T.theta j)) ∈ C.A :=
      C.zcomb_mem _ fun j => (I.hθ j).2.2.1
    have hq0 : q ∈ P0.A := by
      have : q = combA σ Lg m - s.shK k := by rw [← hq]; ring
      rw [this, s.shK_eq k hk hs]; exact P0.A.sub_mem hcA0 hshz0
    have hqF : F P0 q = F P0 (combA σ Lg m) - F P0 (zcomb (vecOf k s.n) s.shF) := by
      rw [← F_sub hcA0 hshz0, ← s.shK_eq k hk hs, ← hq, add_sub_cancel_right]
    obtain ⟨hcq, hcqv⟩ := I.hc q hq0
    obtain ⟨hcb, hcbv⟩ := I.hc _ hcB0
    obtain ⟨hr, hrv⟩ := radProd_memF I.P (vecOf k s.n) hρ (fun j => I.rad_ne_zero j)
    refine I.setE _ _ (I.P.A.mul_mem hr hcb) ?_ _
    rw [getD_of_getElem?K hn₀]
    change _ = S.E (b₀.eval κ'' S X)
    have hAS : b₀.eval κ'' S X ∈ S.A := hloc hn₀
    rw [← hcomp.hE _ hAS]
    rw [F_mul hr hcb, hrv, hcbv, ← v1, hvq, F_add hz hcq, hzv, hcqv, hqF,
      C.E_add _ hθA _ (C.A.sub_mem hcA hshzA), hEθ, sub_eq_add_neg,
      C.E_add _ hcA _ (C.A.neg_mem hshzA), hcE]
    have hne := C.E_neg_mul hshzA
    set Z := zprod (vecOf k s.n) fun j => F I.P (s.T.rad j)
    linear_combination (-(Z * F P0 (combB σ Lg m))) * hne
  | rwL b vb N k m hn hb hv0 hN hlen hpow =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    have hP : b₀.eval κ'' S X ∈ S.P := hloc hn₀
    have hk : k.length = s.n := hlen.1
    obtain ⟨hcA0, hcB0, hcA, hcE⟩ := ledger_combC P0 C σ Lg hL m hlen.2.2
    have hθ : ∀ j, s.T.theta j ∈ I.P.A := fun j => (I.hθ j).1
    have hρ : ∀ j, s.T.rad j ∈ I.P.A := fun j => (I.hθ j).2.1
    obtain ⟨hshz0, hshzv⟩ := zcomb_memF (P := P0) (vecOf k s.n) (fun j => (hshA j).1)
    have hshzA : F P0 (zcomb (vecOf k s.n) s.shF) ∈ C.A := by
      rw [hshzv]; exact C.zcomb_mem _ fun j => (hshA j).2
    have hEθ : C.E (zcomb (vecOf k s.n) fun j => F I.P (s.T.theta j)) =
        zprod (vecOf k s.n) (fun j => F I.P (s.T.rad j)) * C.E (F P0 (zcomb (vecOf k s.n) s.shF)) := by
      rw [C.E_zcomb _ fun j => (I.hθ j).2.2.1, hshzv, C.E_zcomb _ fun j => (hshA j).2, ← zprod_mul]
      congr 1; funext j; exact (I.hθ j).2.2.2
    have hθA : (zcomb (vecOf k s.n) fun j => F I.P (s.T.theta j)) ∈ C.A :=
      C.zcomb_mem _ fun j => (I.hθ j).2.2.1
    have hNL : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hN0 : (N : K) ∈ P0.A := by exact_mod_cast intCast_mem P0.A (N : ℤ)
    obtain ⟨hNi, hNiv⟩ := inv_mem hN0 (by rw [F_natCast]; exact hNL)
    have hlam0 : (combA σ Lg m - s.shK k) / (N : K) ∈ P0.A := by
      rw [div_eq_mul_inv, s.shK_eq k hk hs]; exact P0.A.mul_mem (P0.A.sub_mem hcA0 hshz0) hNi
    have hlamF : F P0 ((combA σ Lg m - s.shK k) / (N : K)) =
        (F P0 (combA σ Lg m) - F P0 (zcomb (vecOf k s.n) s.shF)) / (N : L) := by
      rw [div_eq_mul_inv, s.shK_eq k hk hs, F_mul (P0.A.sub_mem hcA0 hshz0) hNi, hNiv,
        F_sub hcA0 hshz0, F_natCast, div_eq_mul_inv]
    obtain ⟨hcl, hclv⟩ := I.hc _ hlam0
    obtain ⟨hq, hqv⟩ := combQK_memF I.P (fun j => (vecOf k s.n j : ℚ) / N) hθ
    refine I.setE _ _ (I.P.A.add_mem hq hcl) ?_ _
    rw [getD_of_getElem?K hn₀]
    change _ = S.Lg (b₀.eval κ'' S X)
    set w := F I.P (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta +
      LvlK.cst s.n ((combA σ Lg m - s.shK k) / (N : K))) with hw
    have hNw : (N : L) * w = rwLComb (P0 := P0) I.P σ Lg k m := by
      rw [rwLComb, hw, F_add hq hcl, hqv, hclv, hlamF, mul_add, Finset.mul_sum, zcomb]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        field_simp
      · field_simp
    rcases hrwL N k m b₀ rfl hn₀ with hreal | hexact
    · -- real-type: as in TB-S2a, through `S.Lg_E`
      have hNwA : (N : L) * w ∈ S.A := by rw [hNw]; exact hreal
      obtain ⟨hr, hrv⟩ := radProd_memF I.P (vecOf k s.n) hρ (fun j => I.rad_ne_zero j)
      obtain ⟨hcb, hcbv⟩ := I.hc _ hcB0
      have hpowF : F I.P vb ^ N = F P0 (combB σ Lg m) * zprod (vecOf k s.n) fun j => F I.P (s.T.rad j) := by
        rw [← (LocalSpecF.pow_mem h1 N).2, hpow, F_mul hcb hr, hcbv, hrv]
      have hENw : C.E ((N : L) * w) = (b₀.eval κ'' S X) ^ N := by
        rw [hNw, rwLComb, C.E_add _ hθA _ (C.A.sub_mem hcA hshzA), hEθ, sub_eq_add_neg,
          C.E_add _ hcA _ (C.A.neg_mem hshzA), hcE, ← v1, hpowF]
        have hne := C.E_neg_mul hshzA
        set Z := zprod (vecOf k s.n) fun j => F I.P (s.T.rad j)
        linear_combination (Z * F P0 (combB σ Lg m)) * hne
      have h2 : (N : L) * w = (N : L) * S.Lg (b₀.eval κ'' S X) := by
        rw [← S.Lg_E _ hNwA, ← hcomp.hE _ hNwA, hENw, S.Lg_pow hP]
      exact mul_left_cancel₀ hNL h2
    · -- exact by the run's choice of symbol values
      exact mul_left_cancel₀ hNL (hNw.trans hexact)

theorem visitC_genW_step {σ : List K} {Lg : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {u : LW K} {hh : K} (h : visitC σ Lg sub s p (.genW u hh) = .ok s') :
    ∃ h0 : LW.eval s.n u ≠ 0, s' = s.pushW (.log (LW.eval s.n u) h0) hh := by
  simp only [visitC] at h
  by_cases h0 : LW.eval s.n u = 0
  · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [h0, pure, Except.pure] at h; exact ⟨h0, h.symm⟩

/-- **A witness generator's visit keeps the invariant**, given a logarithm `ℓ` (in the `CExp`) of the
piece's value: the new generator reads `ℓ + ψ₀(h)`. -/
theorem SpecInvR.visitW {σ : List K} {Lg : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {u : LW K} {hh : K} (hs : s.sh.length = s.n) (I : SpecInvR P0 κ'' e₀ S C X s)
    (hv : visitC σ Lg sub s p (.genW u hh) = .ok s') (hh0 : hh ∈ P0.A) (hhA : F P0 hh ∈ C.A)
    (hu : LW.eval s.n u ∈ I.P.A) {ℓ : L} (hℓ : ℓ ∈ C.A) (hEℓ : C.E ℓ = F I.P (LW.eval s.n u)) :
    Nonempty (SpecInvR P0 κ'' e₀ S C X s') := by
  obtain ⟨h0, rfl⟩ := visitC_genW_step hv
  have hF : F I.P (LW.eval s.n u) ≠ 0 := by rw [← hEℓ]; exact C.E_ne _ hℓ
  set τ := ℓ + F P0 hh with hτdef
  have hτ : τ′ = F I.P (s.T.D (LW.eval s.n u)) / F I.P (LW.eval s.n u) := by
    rw [hτdef, map_add, F0_const hh0, add_zero, F_deriv hu, ← hEℓ, C.deriv_E _ hℓ,
      mul_div_cancel_right₀ _ (C.E_ne _ hℓ)]
  obtain ⟨Q, hup, ht, htv⟩ := extend_log I.P h0 hu hF τ hτ
  refine I.pushW hs _ hh Q hup ?_
  simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
  obtain ⟨hu', huv⟩ := hup _ hu
  refine ⟨ht, hu', ?_, ?_⟩
  · rw [htv]; exact C.A.add_mem hℓ hhA
  · rw [htv, huv, hτdef, C.E_add _ hℓ _ hhA, hEℓ]

end VisitR

/-! ## The constants a level specialization reads -/

section ConstsOf

open LocalSpecF

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- **The base specialization of a level specialization's constants**: `c ↦ ψ(cst c)` on the
constants whose image lies in `P.A`. -/
noncomputable def constsOf {n : ℕ} {T : TowerK K n} (P : Const.LocalSpec T.D L) :
    Const.LocalSpec (0 : Derivation ℤ K K) L where
  A := P.A.comap (LvlK.cst n)
  ψ := P.ψ.comp ((LvlK.cst n).restrict (P.A.comap (LvlK.cst n)) P.A (fun _ h => Subring.mem_comap.mp h))
  hD := fun _ _ => by simp
  hψ := fun a ha => by
    have h0 : (LvlK.cst n) ((0 : Derivation ℤ K K) a) = T.D (LvlK.cst n a) := by
      rw [Risch.StructureK.D_cst]; simp
    have hz := P.hψ (LvlK.cst n a) ha
    have e : (⟨LvlK.cst n ((0 : Derivation ℤ K K) a), by simp⟩ : P.A) = ⟨T.D (LvlK.cst n a), P.hD _ ha⟩ :=
      Subtype.ext h0
    exact (congrArg P.ψ e).trans hz
  hloc := fun a ha h0 => by
    show LvlK.cst n a⁻¹ ∈ P.A
    rw [map_inv₀]
    exact P.hloc _ ha h0

theorem constsOf_F {n : ℕ} {T : TowerK K n} (P : Const.LocalSpec T.D L) {c : K}
    (h : LvlK.cst n c ∈ P.A) : c ∈ (constsOf P).A ∧ F (constsOf P) c = F P (LvlK.cst n c) := by
  refine ⟨h, ?_⟩
  rw [F_of (show c ∈ (constsOf P).A from h), F_of h]
  rfl

end ConstsOf

end Risch.TB
