import Risch.TB.Sound1
import Risch.Const.Ext

/-!
# ADR 0055, stage 1: TB-S2a, the specialization step

Under TB-S2's hypotheses, the walk's values lie in a local subring `R` of the tower over `K'` on
which `CertInA`'s specialization `ψ` extends to a differential ring hom into `L` sending each
subterm's value to its evaluation. The subring is built along the walk with ADR 0026's
`LocalSpec.extend` (a local, `D`-closed subring with a compatible partial hom extends over a new
generator to whatever value the generator takes; no transcendence is needed): the base is the
symbols' polynomial ring over `ι(K₀)` localized at the elements with nonzero image, then `x ↦ X`.
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog zcomb zprod map_zcomb map_zprod)
open scoped Differential

universe u

set_option linter.unusedSectionVars false

/-! ## Subterms of a mapped expression -/

section MapC

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [Field K] [DecidableEq K]

theorem ExprK.mapC_injective {φ : K₀ → K} (hφ : Function.Injective φ) :
    Function.Injective (ExprK.mapC φ) := by
  intro a b h
  induction a generalizing b with
  | x => cases b <;> first | rfl | cases h
  | cst c => cases b with
    | cst c' => injection h with h; rw [hφ h]
    | _ => cases h
  | add a1 a2 ih1 ih2 => cases b with
    | add b1 b2 => injection h with h1 h2; rw [ih1 h1, ih2 h2]
    | _ => cases h
  | mul a1 a2 ih1 ih2 => cases b with
    | mul b1 b2 => injection h with h1 h2; rw [ih1 h1, ih2 h2]
    | _ => cases h
  | neg a ih => cases b with
    | neg b => injection h with h; rw [ih h]
    | _ => cases h
  | inv a ih => cases b with
    | inv b => injection h with h; rw [ih h]
    | _ => cases h
  | zpow a z ih => cases b with
    | zpow b z' => injection h with h1 h2; rw [ih h1, h2]
    | _ => cases h
  | exp a ih => cases b with
    | exp b => injection h with h; rw [ih h]
    | _ => cases h
  | log a ih => cases b with
    | log b => injection h with h; rw [ih h]
    | _ => cases h

theorem ins_mapC {φ : K₀ → K} (hφ : Function.Injective φ) (e : ExprK K₀) (acc : List (ExprK K₀)) :
    ExprK.ins (e.mapC φ) (acc.map (ExprK.mapC φ)) = (ExprK.ins e acc).map (ExprK.mapC φ) := by
  unfold ExprK.ins
  have hm : e.mapC φ ∈ acc.map (ExprK.mapC φ) ↔ e ∈ acc :=
    List.mem_map_of_injective (ExprK.mapC_injective hφ)
  by_cases he : e ∈ acc
  · rw [if_pos (hm.mpr he), if_pos he]
  · rw [if_neg (fun h => he (hm.mp h)), if_neg he, List.map_append, List.map_singleton]

theorem post_mapC {φ : K₀ → K} (hφ : Function.Injective φ) (e : ExprK K₀) :
    ∀ acc : List (ExprK K₀),
      (e.mapC φ).post (acc.map (ExprK.mapC φ)) = (e.post acc).map (ExprK.mapC φ) := by
  induction e with
  | x => intro acc; exact ins_mapC hφ .x acc
  | cst c => intro acc; exact ins_mapC hφ (.cst c) acc
  | add a b iha ihb =>
    intro acc; simp only [ExprK.mapC, ExprK.post]; rw [iha, ihb]; exact ins_mapC hφ (.add a b) _
  | mul a b iha ihb =>
    intro acc; simp only [ExprK.mapC, ExprK.post]; rw [iha, ihb]; exact ins_mapC hφ (.mul a b) _
  | neg a ih => intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.neg a) _
  | inv a ih => intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.inv a) _
  | zpow a z ih =>
    intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.zpow a z) _
  | exp a ih => intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.exp a) _
  | log a ih => intro acc; simp only [ExprK.mapC, ExprK.post]; rw [ih]; exact ins_mapC hφ (.log a) _

theorem subterms_mapC {φ : K₀ → K} (hφ : Function.Injective φ) (e : ExprK K₀) :
    (e.mapC φ).subterms = e.subterms.map (ExprK.mapC φ) := by
  have := post_mapC hφ e []
  simpa [ExprK.subterms] using this

theorem children_mapC (φ : K₀ → K) (e : ExprK K₀) :
    (e.mapC φ).children = e.children.map (ExprK.mapC φ) := by
  cases e <;> simp [ExprK.mapC, ExprK.children]

theorem posOf_map {φ : K₀ → K} (hφ : Function.Injective φ) (sub : List (ExprK K₀)) (b : ExprK K₀) :
    posOf (sub.map (ExprK.mapC φ)) (b.mapC φ) = posOf sub b := by
  unfold posOf
  induction sub with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.idxOf_cons, ih]
    by_cases hab : a = b
    · subst hab; simp
    · have : ¬ a.mapC φ = b.mapC φ := fun h => hab (ExprK.mapC_injective hφ h)
      simp [hab, this]

end MapC

/-! ## The base: a subring of constants, localized -/

section Base

variable {F : Type} [Field F] {L : Type u} [Field L] [Differential L]

/-- A subring `A` of a field `F` (with the zero derivation) and a hom `ψ : A →+* L` with constant
values give a local `LocalSpec` on `F`: `A` localized at the elements with nonzero image (the
constant fractions of ADR 0026's `ext`). -/
theorem exists_locSpec (A : Subring F) (ψ : A →+* L) (hc : ∀ a, (ψ a)′ = 0) :
    ∃ P : Const.LocalSpec (0 : Derivation ℤ F F) L,
      ∀ a (ha : a ∈ A), ∃ h : a ∈ P.A, P.ψ ⟨a, h⟩ = ψ ⟨a, ha⟩ := by
  let _ : Differential F := ⟨0⟩
  let E := Const.ext ψ (0 : L)
  let A' : Subring F := E.comap (algebraMap F (RatFunc F))
  let r : A' →+* E := (algebraMap F (RatFunc F)).restrict A' E (fun _ hx => hx)
  let ψ' : A' →+* L := Const.psiE.comp r
  have hval : ∀ f : A', (ψ' f)′ = 0 := by
    intro f
    obtain ⟨P, Q, hQ, hf⟩ := (r f).2
    change (Const.psiE (r f))′ = 0
    rw [Const.psiE_eq (r f) hQ hf, Derivation.leibniz_div]
    have e : ∀ R : Polynomial A, Const.ev ψ (0 : L) R = ψ (R.coeff 0) := fun R => by
      simp [Const.ev, Polynomial.eval₂_at_zero]
    rw [e, e, hc, hc]
    simp
  refine ⟨⟨A', ψ', fun _ _ => A'.zero_mem, fun a ha => ?_, fun a ha h0 => ?_⟩, fun a ha => ?_⟩
  · rw [hval]
    change ψ' ⟨0, _⟩ = 0
    exact (congrArg ψ' (Subtype.ext rfl : (⟨0, _⟩ : A') = 0)).trans (map_zero ψ')
  · change algebraMap F (RatFunc F) a⁻¹ ∈ E
    rw [map_inv₀]
    exact Const.inv_mem (r ⟨a, ha⟩) h0
  · have hC : a ∈ A' := Const.C_mem (ψ := ψ) (τ := (0 : L)) ⟨a, ha⟩
    refine ⟨hC, ?_⟩
    change Const.psiE (r ⟨a, hC⟩) = _
    exact Const.psiE_C (ψ := ψ) (τ := (0 : L)) ⟨a, ha⟩

end Base

/-! ## A partial hom as a total function -/

section PartialHom

variable {Fd : Type} [Field Fd] {D : Derivation ℤ Fd Fd} {L : Type u} [Field L] [Differential L]

namespace LocalSpecF

variable (P : Const.LocalSpec D L)

open Classical in
/-- `ψ` on `A`, `0` elsewhere (a computation device). -/
noncomputable def F (a : Fd) : L := if h : a ∈ P.A then P.ψ ⟨a, h⟩ else 0

variable {P}

theorem F_of {a : Fd} (h : a ∈ P.A) : F P a = P.ψ ⟨a, h⟩ := by
  classical
  simp only [F, h, ↓reduceDIte]

theorem F_add {a b : Fd} (ha : a ∈ P.A) (hb : b ∈ P.A) : F P (a + b) = F P a + F P b := by
  rw [F_of (P.A.add_mem ha hb), F_of ha, F_of hb, ← map_add]; rfl

theorem F_sub {a b : Fd} (ha : a ∈ P.A) (hb : b ∈ P.A) : F P (a - b) = F P a - F P b := by
  rw [F_of (P.A.sub_mem ha hb), F_of ha, F_of hb, ← map_sub]; rfl

theorem F_mul {a b : Fd} (ha : a ∈ P.A) (hb : b ∈ P.A) : F P (a * b) = F P a * F P b := by
  rw [F_of (P.A.mul_mem ha hb), F_of ha, F_of hb, ← map_mul]; rfl

theorem F_neg {a : Fd} (ha : a ∈ P.A) : F P (-a) = -F P a := by
  rw [F_of (P.A.neg_mem ha), F_of ha, ← map_neg]; rfl

theorem F_intCast (z : ℤ) : F P (z : Fd) = z := by
  rw [F_of (intCast_mem P.A z)]
  exact (congrArg P.ψ (Subtype.ext rfl : (⟨(z : Fd), _⟩ : P.A) = (z : P.A))).trans (map_intCast _ _)

theorem F_natCast (n : ℕ) : F P (n : Fd) = n := by
  have := F_intCast (P := P) (n : ℤ); simpa using this

theorem F_one : F P 1 = 1 := by simpa using F_intCast (P := P) 1

theorem F_zero : F P 0 = 0 := by simpa using F_intCast (P := P) 0

/-- **Local:** an element with nonzero value has its inverse in `A`, sent to the inverse. -/
theorem inv_mem {a : Fd} (ha : a ∈ P.A) (h0' : F P a ≠ 0) : a⁻¹ ∈ P.A ∧ F P a⁻¹ = (F P a)⁻¹ := by
  have h0 := h0'
  rw [F_of ha] at h0
  have hi : a⁻¹ ∈ P.A := P.hloc a ha h0
  refine ⟨hi, ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 ((congrArg P.ψ (Subtype.ext rfl : (⟨0, ha⟩ : P.A) = 0)).trans (map_zero _))
  have h1 : F P (a * a⁻¹) = 1 := by rw [mul_inv_cancel₀ ha0, F_one]
  rw [F_mul ha hi] at h1
  exact eq_inv_of_mul_eq_one_right h1

theorem pow_mem {a : Fd} (ha : a ∈ P.A) (n : ℕ) : a ^ n ∈ P.A ∧ F P (a ^ n) = F P a ^ n := by
  refine ⟨P.A.pow_mem ha n, ?_⟩
  induction n with
  | zero => simp [F_one]
  | succ n ih => rw [pow_succ, pow_succ, F_mul (P.A.pow_mem ha n) ha, ih]

theorem zpow_mem {a : Fd} (ha : a ∈ P.A) (z : ℤ) (h0 : z < 0 → F P a ≠ 0) :
    a ^ z ∈ P.A ∧ F P (a ^ z) = F P a ^ z := by
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp only [zpow_natCast]
    exact pow_mem ha n
  · obtain ⟨hi, hiv⟩ := inv_mem ha (h0 hz)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, z = -(n : ℤ) := ⟨z.natAbs, by omega⟩
    subst hn
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow, ← hiv]
    exact pow_mem hi n

theorem sum_mem {m : ℕ} {g : Fin m → Fd} (hg : ∀ j, g j ∈ P.A) :
    (∑ j, g j) ∈ P.A ∧ F P (∑ j, g j) = ∑ j, F P (g j) := by
  induction m with
  | zero => simp [F_zero, P.A.zero_mem]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (g := fun j => g j.castSucc) (fun j => hg _)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact ⟨P.A.add_mem h1 (hg _), by rw [F_add h1 (hg _), h2]⟩

theorem prod_mem {m : ℕ} {g : Fin m → Fd} (hg : ∀ j, g j ∈ P.A) :
    (∏ j, g j) ∈ P.A ∧ F P (∏ j, g j) = ∏ j, F P (g j) := by
  induction m with
  | zero => simp [F_one, P.A.one_mem]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (g := fun j => g j.castSucc) (fun j => hg _)
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    exact ⟨P.A.mul_mem h1 (hg _), by rw [F_mul h1 (hg _), h2]⟩

end LocalSpecF

end PartialHom

/-! ## One generator more -/

section Extend

open LocalSpecF

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- `LocalSpec.extend` over a `log` step, in `F`'s terms. -/
theorem extend_log {n : ℕ} {T : TowerK K n} (P : Const.LocalSpec T.D L) {u : LvlK K n}
    (hu0 : u ≠ 0) (hu : u ∈ P.A) (hF : F P u ≠ 0) (τ : L) (hτ : τ′ = F P (T.D u) / F P u) :
    ∃ Q : Const.LocalSpec (T.snoc (.log u hu0)).D L,
      (∀ a ∈ P.A, LvlK.up a ∈ Q.A ∧ F Q (LvlK.up a) = F P a) ∧
      LvlK.t n ∈ Q.A ∧ F Q (LvlK.t n) = τ := by
  obtain ⟨hi, hiv⟩ := inv_mem hu hF
  have hw : T.D u / u ∈ P.A := by rw [div_eq_mul_inv]; exact P.A.mul_mem (P.hD u hu) hi
  have hwv : F P (T.D u / u) = F P (T.D u) / F P u := by
    rw [div_eq_mul_inv, F_mul (P.hD u hu) hi, hiv, div_eq_mul_inv]
  obtain ⟨Q, hup, hX, hXv⟩ := P.extend (CompPoly.CPolynomial.C (T.D u / u))
    (Polynomial.C ⟨_, hw⟩) (by
      let _ : Differential (LvlK K n) := ⟨T.D⟩
      simp [Frac.tpRF, CompPoly.CPolynomial.C_toPoly, Const.emb]) τ (by
      rw [hτ, ← hwv, F_of hw]; simp [Const.ev])
  let Q' : Const.LocalSpec (T.snoc (.log u hu0)).D L := Q
  have hX' : LvlK.t n ∈ Q'.A := hX
  refine ⟨Q', fun a ha => ?_, hX', by rw [F_of hX']; exact hXv⟩
  obtain ⟨h, hv⟩ := hup a ha
  have h' : LvlK.up a ∈ Q'.A := h
  exact ⟨h', by rw [F_of h', F_of ha]; exact hv⟩

/-- `LocalSpec.extend` over an `exp` step, in `F`'s terms. -/
theorem extend_exp {n : ℕ} {T : TowerK K n} (P : Const.LocalSpec T.D L) {b : LvlK K n}
    (hb : b ∈ P.A) (τ : L) (hτ : τ′ = F P (T.D b) * τ) :
    ∃ Q : Const.LocalSpec (T.snoc (.exp b)).D L,
      (∀ a ∈ P.A, LvlK.up a ∈ Q.A ∧ F Q (LvlK.up a) = F P a) ∧
      LvlK.t n ∈ Q.A ∧ F Q (LvlK.t n) = τ := by
  have hw : T.D b ∈ P.A := P.hD b hb
  obtain ⟨Q, hup, hX, hXv⟩ := P.extend
    (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)
    (Polynomial.C ⟨_, hw⟩ * Polynomial.X) (by
      let _ : Differential (LvlK K n) := ⟨T.D⟩
      simp [Frac.tpRF, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.X_toPoly, Const.emb]) τ (by
      rw [hτ, F_of hw]; simp [Const.ev])
  let Q' : Const.LocalSpec (T.snoc (.exp b)).D L := Q
  have hX' : LvlK.t n ∈ Q'.A := hX
  refine ⟨Q', fun a ha => ?_, hX', by rw [F_of hX']; exact hXv⟩
  obtain ⟨h, hv⟩ := hup a ha
  have h' : LvlK.up a ∈ Q'.A := h
  exact ⟨h', by rw [F_of h', F_of ha]; exact hv⟩

end Extend

/-! ## The invariant along the walk -/

section SpecWalk

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
  [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- **TB-S2a's invariant** at a state: a local, `D`-compatible specialization `P` of the current
level that reads the constants as `P0` (a local specialization of `K'`), `x ↦ X`, every visited value
in `P.A` and sent to the evaluation of `e₀`'s subterm (read by `κ''`), and every generator's `θⱼ`, `ρⱼ`
in `P.A` with `ψ θⱼ ∈ A`, `E(ψ θⱼ) = ψ ρⱼ · E(ψ₀ hⱼ)`. -/
structure SpecInvC (P0 : Const.LocalSpec (0 : Derivation ℤ K K) L) (κ'' : K₀ →+* L)
    (e₀ : ExprK K₀) (S : ExpLog L) (X : L) (s : StC K) where
  P : Const.LocalSpec s.T.D L
  hx : LvlK.x s.n ∈ P.A ∧ F P (LvlK.x s.n) = X
  hc : ∀ c ∈ P0.A, LvlK.cst s.n c ∈ P.A ∧ F P (LvlK.cst s.n c) = F P0 c
  hval : ∀ pv ∈ s.val, pv.2 ∈ P.A ∧ F P pv.2 = (e₀.subterms.getD pv.1 .x).eval κ'' S X
  hθ : ∀ j, s.T.theta j ∈ P.A ∧ s.T.rad j ∈ P.A ∧ F P (s.T.theta j) ∈ S.A ∧
    S.E (F P (s.T.theta j)) = F P (s.T.rad j) * S.E (F P0 (s.shF j))

variable {P0 : Const.LocalSpec (0 : Derivation ℤ K K) L} {κ'' : K₀ →+* L} {e₀ : ExprK K₀}
  {S : ExpLog L} {X : L}

theorem SpecInvC.set {s : StC K} (I : SpecInvC P0 κ'' e₀ S X s) (p : ℕ) (v : LvlK K s.n)
    (h : v ∈ I.P.A) (hv : F I.P v = (e₀.subterms.getD p .x).eval κ'' S X) :
    Nonempty (SpecInvC P0 κ'' e₀ S X (s.set p v)) := by
  refine ⟨⟨I.P, I.hx, I.hc, ?_, I.hθ⟩⟩
  intro pv hpv
  change pv ∈ s.val ++ [(p, v)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact I.hval pv hpv
  · rw [List.mem_singleton.mp hpv]; exact ⟨h, hv⟩

theorem SpecInvC.push {s : StC K} (hs : s.sh.length = s.n) (I : SpecInvC P0 κ'' e₀ S X s)
    (st : StepK K s.n) (p : ℕ) (hh : K) (f : LvlK K (s.n + 1) → LvlK K (s.n + 1))
    (Q : Const.LocalSpec (s.T.snoc st).D L)
    (hup : ∀ a ∈ I.P.A, LvlK.up a ∈ Q.A ∧ F Q (LvlK.up a) = F I.P a)
    (hv : f (LvlK.t s.n) ∈ Q.A ∧ F Q (f (LvlK.t s.n)) = (e₀.subterms.getD p .x).eval κ'' S X)
    (hlast : (s.T.snoc st).theta (Fin.last s.n) ∈ Q.A ∧ (s.T.snoc st).rad (Fin.last s.n) ∈ Q.A ∧
      F Q ((s.T.snoc st).theta (Fin.last s.n)) ∈ S.A ∧
      S.E (F Q ((s.T.snoc st).theta (Fin.last s.n))) =
        F Q ((s.T.snoc st).rad (Fin.last s.n)) * S.E (F P0 hh)) :
    Nonempty (SpecInvC P0 κ'' e₀ S X (s.push st p hh f)) := by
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
    · obtain ⟨hθ, hρ, hA, hE⟩ := I.hθ i
      obtain ⟨hθ', hθv⟩ := hup _ hθ
      obtain ⟨hρ', hρv⟩ := hup _ hρ
      change (s.T.snoc st).theta i.castSucc ∈ Q.A ∧ (s.T.snoc st).rad i.castSucc ∈ Q.A ∧
        F Q ((s.T.snoc st).theta i.castSucc) ∈ S.A ∧
        S.E (F Q ((s.T.snoc st).theta i.castSucc)) =
          F Q ((s.T.snoc st).rad i.castSucc) * S.E (F P0 ((s.push st p hh f).shF i.castSucc))
      rw [thetaK_castSucc, radK_castSucc, StC.shF_push_castSucc s hs]
      exact ⟨hθ', hρ', hθv ▸ hA, by rw [hθv, hρv]; exact hE⟩

end SpecWalk

end Risch.TB
