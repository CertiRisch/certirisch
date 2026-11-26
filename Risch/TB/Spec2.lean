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
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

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
  · simp only [hm.mpr he, he, ↓reduceIte]
  · simp only [hm, he, ↓reduceIte, List.map_append, List.map_singleton]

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
theorem exists_locSpec (A : Subring F) (ψ : A →+* L) (hc : ∀ a, (ψ a)′ = 0) (Kc : Subfield L)
    (hKc : ∀ a, ψ a ∈ Kc) :
    ∃ P : Const.LocalSpec (0 : Derivation ℤ F F) L,
      (∀ a (ha : a ∈ A), ∃ h : a ∈ P.A, P.ψ ⟨a, h⟩ = ψ ⟨a, ha⟩) ∧
      ∀ a (ha : a ∈ P.A), P.ψ ⟨a, ha⟩ ∈ Kc := by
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
  have hvalK : ∀ f : A', ψ' f ∈ Kc := by
    intro f
    obtain ⟨P, Q, hQ, hf⟩ := (r f).2
    change Const.psiE (r f) ∈ Kc
    rw [Const.psiE_eq (r f) hQ hf]
    have e : ∀ R : Polynomial A, Const.ev ψ (0 : L) R = ψ (R.coeff 0) := fun R => by
      simp [Const.ev, Polynomial.eval₂_at_zero]
    rw [e, e]
    exact Kc.div_mem (hKc _) (hKc _)
  refine ⟨⟨A', ψ', fun _ _ => A'.zero_mem, fun a ha => ?_, fun a ha h0 => ?_⟩, fun a ha => ?_,
    fun a ha => hvalK ⟨a, ha⟩⟩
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

theorem zcomb_memF {m : ℕ} (k : Fin m → ℤ) {g : Fin m → Fd} (hg : ∀ j, g j ∈ P.A) :
    zcomb k g ∈ P.A ∧ F P (zcomb k g) = zcomb k fun j => F P (g j) := by
  have hm : ∀ j, (k j : Fd) * g j ∈ P.A := fun j => P.A.mul_mem (intCast_mem P.A _) (hg j)
  obtain ⟨h1, h2⟩ := sum_mem (P := P) hm
  refine ⟨h1, ?_⟩
  rw [zcomb, h2, zcomb]
  exact Finset.sum_congr rfl fun j _ => by rw [F_mul (intCast_mem P.A _) (hg j), F_intCast]

theorem F_deriv {a : Fd} (ha : a ∈ P.A) : F P (D a) = (F P a)′ := by
  rw [F_of (P.hD a ha), F_of ha]; exact P.hψ a ha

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

/-! ## Combinations in a local specialization -/

section Comb

open LocalSpecF

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L] [CharZero L]

theorem ratCast_memF {n : ℕ} {D : Derivation ℤ (LvlK K n) (LvlK K n)} (P : Const.LocalSpec D L)
    (q : ℚ) : ((q : ℚ) : LvlK K n) ∈ P.A ∧ F P ((q : ℚ) : LvlK K n) = (q : L) := by
  have hd : ((q.den : ℕ) : LvlK K n) ∈ P.A := by exact_mod_cast intCast_mem P.A (q.den : ℤ)
  have hdF : F P ((q.den : ℕ) : LvlK K n) ≠ 0 := by rw [F_natCast]; exact_mod_cast q.den_ne_zero
  obtain ⟨hi, hiv⟩ := inv_mem hd hdF
  have e : ((q : ℚ) : LvlK K n) = (q.num : LvlK K n) * ((q.den : ℕ) : LvlK K n)⁻¹ := by
    rw [← div_eq_mul_inv]; exact Rat.cast_def q
  rw [e]
  refine ⟨P.A.mul_mem (intCast_mem P.A _) hi, ?_⟩
  rw [F_mul (intCast_mem P.A _) hi, F_intCast, hiv, F_natCast, ← div_eq_mul_inv]
  exact (Rat.cast_def q).symm

theorem combQK_memF {n m : ℕ} {D : Derivation ℤ (LvlK K n) (LvlK K n)} (P : Const.LocalSpec D L)
    (r : Fin m → ℚ) {g : Fin m → LvlK K n} (hg : ∀ j, g j ∈ P.A) :
    combQK r g ∈ P.A ∧ F P (combQK r g) = ∑ j, (r j : L) * F P (g j) := by
  have hm : ∀ j, ((r j : ℚ) : LvlK K n) * g j ∈ P.A := fun j =>
    P.A.mul_mem (ratCast_memF P (r j)).1 (hg j)
  obtain ⟨h1, h2⟩ := sum_mem (P := P) hm
  refine ⟨h1, ?_⟩
  rw [combQK, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F_mul (ratCast_memF P (r j)).1 (hg j), (ratCast_memF P (r j)).2]

theorem combZ_memF {n : ℕ} {D : Derivation ℤ (LvlK K n) (LvlK K n)} (P : Const.LocalSpec D L)
    (k : Fin n → ℤ) {g : Fin n → LvlK K n} (hg : ∀ j, g j ∈ P.A) :
    combZ k g ∈ P.A ∧ F P (combZ k g) = zcomb k fun j => F P (g j) := by
  obtain ⟨h1, h2⟩ := combQK_memF P (fun j => (k j : ℚ)) hg
  exact ⟨h1, by rw [combZ, h2, zcomb]; simp⟩

theorem radProd_memF {n m : ℕ} {D : Derivation ℤ (LvlK K n) (LvlK K n)} (P : Const.LocalSpec D L)
    (k : Fin m → ℤ) {g : Fin m → LvlK K n} (hg : ∀ j, g j ∈ P.A) (h0 : ∀ j, F P (g j) ≠ 0) :
    radProdK k g ∈ P.A ∧ F P (radProdK k g) = zprod k fun j => F P (g j) := by
  have hm : ∀ j, g j ^ k j ∈ P.A := fun j => (zpow_mem (hg j) (k j) (fun _ => h0 j)).1
  obtain ⟨h1, h2⟩ := prod_mem (P := P) hm
  refine ⟨h1, ?_⟩
  rw [radProdK, h2, zprod]
  exact Finset.prod_congr rfl fun j _ => (zpow_mem (hg j) (k j) (fun _ => h0 j)).2

/-- **The ledger's identities read by `P0`, combined** (per flag; coefficients on absolute entries
even). -/
theorem ledger_combP (P0 : Const.LocalSpec (0 : Derivation ℤ K K) L) (S : ExpLog L) (σ : List K) :
    ∀ (Lg : List (LedgerE K)), (∀ ent ∈ Lg, ent.a σ ∈ P0.A ∧ ent.b σ ∈ P0.A ∧
      F P0 (ent.a σ) ∈ S.A ∧ FlagId S ent (F P0 (ent.a σ)) (F P0 (ent.b σ))) →
      ∀ m : List ℤ, absEven Lg m = true →
        combA σ Lg m ∈ P0.A ∧ combB σ Lg m ∈ P0.A ∧ F P0 (combA σ Lg m) ∈ S.A ∧
        S.E (F P0 (combA σ Lg m)) = F P0 (combB σ Lg m)
  | [], _, m, _ => by
    simp only [combA, combB, List.zip_nil_left, List.foldr_nil]
    exact ⟨P0.A.zero_mem, P0.A.one_mem, by rw [F_zero]; exact S.A.zero_mem, by rw [F_zero, F_one, S.E_zero]⟩
  | ent :: Lg, _, [], _ => by
    simp only [combA, combB, List.zip_nil_right, List.foldr_nil]
    exact ⟨P0.A.zero_mem, P0.A.one_mem, by rw [F_zero]; exact S.A.zero_mem, by rw [F_zero, F_one, S.E_zero]⟩
  | ent :: Lg, hL, z :: m, hev => by
    rw [absEven_cons, Bool.and_eq_true] at hev
    obtain ⟨hcA, hcB, hFA, hE⟩ :=
      ledger_combP P0 S σ Lg (fun e he => hL e (List.mem_cons_of_mem _ he)) m hev.2
    obtain ⟨ha, hb, hFa, hEab⟩ := hL ent List.mem_cons_self
    have hb0 : F P0 (ent.b σ) ≠ 0 := flagId_ne S ent hFa hEab
    obtain ⟨hbz, hbzv⟩ := zpow_mem hb z (fun _ => hb0)
    have hza : (z : K) * ent.a σ ∈ P0.A := P0.A.mul_mem (intCast_mem P0.A z) ha
    have hzF : F P0 ((z : K) * ent.a σ) = (z : L) * F P0 (ent.a σ) := by
      rw [F_mul (intCast_mem P0.A z) ha, F_intCast]
    have hzA : (z : L) * F P0 (ent.a σ) ∈ S.A := by rw [← zsmul_eq_mul]; exact S.A.zsmul_mem hFa z
    have hc : combA σ (ent :: Lg) (z :: m) = (z : K) * ent.a σ + combA σ Lg m := by
      simp [combA, List.zip_cons_cons, List.foldr_cons]
    have hd : combB σ (ent :: Lg) (z :: m) = ent.b σ ^ z * combB σ Lg m := by
      simp [combB, List.zip_cons_cons, List.foldr_cons, zpowB_eq]
    rw [hc, hd]
    refine ⟨P0.A.add_mem hza hcA, P0.A.mul_mem hbz hcB, ?_, ?_⟩
    · rw [F_add hza hcA, hzF]; exact S.A.add_mem hzA hFA
    · rw [F_add hza hcA, hzF, S.E_add _ hzA _ hFA, hE, F_mul hbz hcB, hbzv,
        flagId_pow S ent hFa hEab z hev.1]

end Comb

/-! ## The invariant along the walk -/

section SpecWalk

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
  [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- The generators of a tower, at its top level (`tⱼ` lifted). -/
def genTop : {n : ℕ} → TowerK K n → Fin n → LvlK K n
  | 0, .base => Fin.elim0
  | _, .snoc T _ => Fin.lastCases (LvlK.t _) fun i => LvlK.up (genTop T i)

/-- The subfield generated by the constants `Kc`, `X` and the generators' values. -/
noncomputable def FldC (Kc : Subfield L) (X : L) {s : StC K} (P : Const.LocalSpec s.T.D L) :
    Subfield L :=
  Subfield.closure (↑Kc ∪ insert X (Set.range fun j => F P (genTop s.T j)))

/-- **TB-S2a's invariant** at a state: a local, `D`-compatible specialization `P` of the current
level that reads the constants as `P0` (a local specialization of `K'`), `x ↦ X`, every visited value
in `P.A` and sent to the evaluation of `e₀`'s subterm (read by `κ''`), and every generator's `θⱼ`, `ρⱼ`
in `P.A` with `ψ θⱼ ∈ A`, `E(ψ θⱼ) = ψ ρⱼ · E(ψ₀ hⱼ)`; the generators in `P.A`, and the values of the
visited positions and of the `θⱼ`, `ρⱼ` in the subfield generated by `Kc`, `X` and the generators'
values (for TB-S3's generation hypothesis). -/
structure SpecInvC (P0 : Const.LocalSpec (0 : Derivation ℤ K K) L) (Kc : Subfield L)
    (κ'' : K₀ →+* L) (e₀ : ExprK K₀) (S : ExpLog L) (X : L) (s : StC K) where
  P : Const.LocalSpec s.T.D L
  hx : LvlK.x s.n ∈ P.A ∧ F P (LvlK.x s.n) = X
  hc : ∀ c ∈ P0.A, LvlK.cst s.n c ∈ P.A ∧ F P (LvlK.cst s.n c) = F P0 c
  hval : ∀ pv ∈ s.val, pv.2 ∈ P.A ∧ F P pv.2 = (e₀.subterms.getD pv.1 .x).eval κ'' S X
  hθ : ∀ j, s.T.theta j ∈ P.A ∧ s.T.rad j ∈ P.A ∧ F P (s.T.theta j) ∈ S.A ∧
    S.E (F P (s.T.theta j)) = F P (s.T.rad j) * S.E (F P0 (s.shF j))
  hgt : ∀ j, genTop s.T j ∈ P.A
  hfv : ∀ pv ∈ s.val, F P pv.2 ∈ FldC Kc X P
  hfθ : ∀ j, F P (s.T.theta j) ∈ FldC Kc X P ∧ F P (s.T.rad j) ∈ FldC Kc X P

variable {P0 : Const.LocalSpec (0 : Derivation ℤ K K) L} {Kc : Subfield L} {κ'' : K₀ →+* L}
  {e₀ : ExprK K₀} {S : ExpLog L} {X : L}

theorem SpecInvC.set {s : StC K} (I : SpecInvC P0 Kc κ'' e₀ S X s) (p : ℕ) (v : LvlK K s.n)
    (h : v ∈ I.P.A) (hv : F I.P v = (e₀.subterms.getD p .x).eval κ'' S X)
    (hf : F I.P v ∈ FldC Kc X I.P) :
    Nonempty (SpecInvC P0 Kc κ'' e₀ S X (s.set p v)) := by
  refine ⟨⟨I.P, I.hx, I.hc, ?_, I.hθ, I.hgt, ?_, I.hfθ⟩⟩
  · intro pv hpv
    change pv ∈ s.val ++ [(p, v)] at hpv
    rcases List.mem_append.mp hpv with hpv | hpv
    · exact I.hval pv hpv
    · rw [List.mem_singleton.mp hpv]; exact ⟨h, hv⟩
  · intro pv hpv
    change pv ∈ s.val ++ [(p, v)] at hpv
    rcases List.mem_append.mp hpv with hpv | hpv
    · exact I.hfv pv hpv
    · rw [List.mem_singleton.mp hpv]; exact hf

/-- The subfield only grows along a push. -/
theorem SpecInvC.fld_mono {s : StC K} (I : SpecInvC P0 Kc κ'' e₀ S X s) (st : StepK K s.n)
    (Q : Const.LocalSpec (s.T.snoc st).D L)
    (hup : ∀ a ∈ I.P.A, LvlK.up a ∈ Q.A ∧ F Q (LvlK.up a) = F I.P a) (p : ℕ) (hh : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) :
    FldC Kc X I.P ≤ FldC (s := s.push st p hh f) Kc X Q := by
  apply Subfield.closure_mono
  rintro y (hy | rfl | ⟨j, rfl⟩)
  · exact Or.inl hy
  · exact Or.inr (Set.mem_insert _ _)
  · refine Or.inr (Set.mem_insert_of_mem _ ⟨j.castSucc, ?_⟩)
    change F Q (genTop (s.T.snoc st) j.castSucc) = _
    simp only [genTop, Fin.lastCases_castSucc]
    exact (hup _ (I.hgt j)).2

theorem SpecInvC.push {s : StC K} (hs : s.sh.length = s.n) (I : SpecInvC P0 Kc κ'' e₀ S X s)
    (st : StepK K s.n) (p : ℕ) (hh : K) (f : LvlK K (s.n + 1) → LvlK K (s.n + 1))
    (Q : Const.LocalSpec (s.T.snoc st).D L)
    (hup : ∀ a ∈ I.P.A, LvlK.up a ∈ Q.A ∧ F Q (LvlK.up a) = F I.P a)
    (ht : LvlK.t s.n ∈ Q.A)
    (hv : f (LvlK.t s.n) ∈ Q.A ∧ F Q (f (LvlK.t s.n)) = (e₀.subterms.getD p .x).eval κ'' S X)
    (hlast : (s.T.snoc st).theta (Fin.last s.n) ∈ Q.A ∧ (s.T.snoc st).rad (Fin.last s.n) ∈ Q.A ∧
      F Q ((s.T.snoc st).theta (Fin.last s.n)) ∈ S.A ∧
      S.E (F Q ((s.T.snoc st).theta (Fin.last s.n))) =
        F Q ((s.T.snoc st).rad (Fin.last s.n)) * S.E (F P0 hh))
    (hfv : F Q (f (LvlK.t s.n)) ∈ FldC (s := s.push st p hh f) Kc X Q)
    (hflast : F Q ((s.T.snoc st).theta (Fin.last s.n)) ∈ FldC (s := s.push st p hh f) Kc X Q ∧
      F Q ((s.T.snoc st).rad (Fin.last s.n)) ∈ FldC (s := s.push st p hh f) Kc X Q) :
    Nonempty (SpecInvC P0 Kc κ'' e₀ S X (s.push st p hh f)) := by
  have hmono := I.fld_mono st Q hup p hh f
  refine ⟨⟨Q, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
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
  · intro j
    change Fin (s.n + 1) at j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change genTop (s.T.snoc st) (Fin.last s.n) ∈ Q.A
      simp only [genTop, Fin.lastCases_last]; exact ht
    · change genTop (s.T.snoc st) i.castSucc ∈ Q.A
      simp only [genTop, Fin.lastCases_castSucc]; exact (hup _ (I.hgt i)).1
  · intro pv hpv
    change pv ∈ s.val.map (fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, f (LvlK.t s.n))] at hpv
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
      obtain ⟨h0, -⟩ := I.hval pv0 hpv0
      change F Q (LvlK.up pv0.2) ∈ _
      rw [(hup _ h0).2]; exact hmono (I.hfv pv0 hpv0)
    · rw [List.mem_singleton.mp hpv]; exact hfv
  · intro j
    change Fin (s.n + 1) at j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact hflast
    · obtain ⟨hθ, hρ, -, -⟩ := I.hθ i
      change F Q ((s.T.snoc st).theta i.castSucc) ∈ _ ∧ F Q ((s.T.snoc st).rad i.castSucc) ∈ _
      rw [thetaK_castSucc, radK_castSucc, (hup _ hθ).2, (hup _ hρ).2]
      exact ⟨hmono (I.hfθ i).1, hmono (I.hfθ i).2⟩

end SpecWalk

section SpecVisitPre

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
  [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]
variable {P0 : Const.LocalSpec (0 : Derivation ℤ K K) L} {Kc : Subfield L} {κ'' : K₀ →+* L} {e₀ : ExprK K₀}
  {S : ExpLog L} {X : L}

theorem F0_const {c : K} (hc : c ∈ P0.A) : (F P0 c)′ = 0 := by
  rw [← F_deriv hc]; simp [F_zero]

theorem getElem?_subterms_mapC {ι : K₀ → K} (hι : Function.Injective ι) {p : ℕ} {node : ExprK K}
    (h : (e₀.mapC ι).subterms[p]? = some node) :
    ∃ node₀, e₀.subterms[p]? = some node₀ ∧ node = node₀.mapC ι := by
  rw [subterms_mapC hι, List.getElem?_map] at h
  cases h0 : e₀.subterms[p]? with
  | none => rw [h0] at h; cases h
  | some node₀ => rw [h0] at h; exact ⟨node₀, rfl, (Option.some.inj h).symm⟩

theorem SpecInvC.child {ι : K₀ → K} (hι : Function.Injective ι) {s : StC K}
    (I : SpecInvC P0 Kc κ'' e₀ S X s) {p : ℕ} {node₀ b₀ : ExprK K₀}
    (hn₀ : e₀.subterms[p]? = some node₀) (hc : b₀ ∈ node₀.children) {vb : LvlK K s.n}
    (hb : s.get (posOf (e₀.mapC ι).subterms (b₀.mapC ι)) = some vb) :
    vb ∈ I.P.A ∧ F I.P vb = b₀.eval κ'' S X := by
  obtain ⟨h, hv⟩ := I.hval _ (StC.mem_val_of_get hb)
  refine ⟨h, ?_⟩
  rw [hv, subterms_mapC hι, posOf_map hι, getD_of_getElem?K (getElem?_posOf
    (ExprK.child_mem_subterms (List.mem_of_getElem? hn₀) hc))]

theorem SpecInvC.rad_ne_zero {s : StC K} (I : SpecInvC P0 Kc κ'' e₀ S X s) (j : Fin s.n) :
    F I.P (s.T.rad j) ≠ 0 := by
  intro h0
  obtain ⟨-, -, hA, hE⟩ := I.hθ j
  rw [h0, zero_mul] at hE
  exact S.P_ne_zero _ (S.E_mem _ hA) hE

/-- **The base state**: `P0` extended by `x ↦ X`. -/
theorem SpecInvC.init (hX : X′ = 1) : Nonempty (SpecInvC P0 Kc κ'' e₀ S X StC.init) := by
  obtain ⟨Q, hup, hX0, hXv⟩ := P0.extend (CompPoly.CPolynomial.C 1) (Polynomial.C 1)
    (by
      let _ : Differential K := ⟨0⟩
      simp [Frac.tpRF, Const.emb]) X (by simp [Const.ev, hX])
  let Q' : Const.LocalSpec (StC.init : StC K).T.D L := Q
  have hX' : LvlK.x (StC.init : StC K).n ∈ Q'.A := hX0
  refine ⟨⟨Q', ⟨hX', by rw [F_of hX']; exact hXv⟩, fun c hc => ?_,
    fun pv hpv => absurd hpv List.not_mem_nil, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
    fun pv hpv => absurd hpv List.not_mem_nil, fun j => Fin.elim0 j⟩⟩
  obtain ⟨h, hv⟩ := hup c hc
  have h' : LvlK.cst (StC.init : StC K).n c ∈ Q'.A := h
  exact ⟨h', by rw [F_of h', F_of hc]; exact hv⟩

theorem SpecInvC.childF {ι : K₀ → K} {s : StC K} (I : SpecInvC P0 Kc κ'' e₀ S X s)
    {vb : LvlK K s.n} {b : ExprK K} (hb : s.get (posOf (e₀.mapC ι).subterms b) = some vb) :
    F I.P vb ∈ FldC Kc X I.P := I.hfv _ (StC.mem_val_of_get hb)

theorem fld_X {s : StC K} (P : Const.LocalSpec s.T.D L) : X ∈ FldC Kc X P :=
  Subfield.subset_closure (Or.inr (Set.mem_insert _ _))

theorem fld_Kc {s : StC K} (P : Const.LocalSpec s.T.D L) {y : L} (hy : y ∈ Kc) : y ∈ FldC Kc X P :=
  Subfield.subset_closure (Or.inl hy)

theorem fld_t {s : StC K} (st : StepK K s.n) (p : ℕ) (hh : K) (f : LvlK K (s.n + 1) → LvlK K (s.n + 1))
    (Q : Const.LocalSpec (s.T.snoc st).D L) : F Q (LvlK.t s.n) ∈ FldC (s := s.push st p hh f) Kc X Q :=
  Subfield.subset_closure (Or.inr (Set.mem_insert_of_mem _ ⟨Fin.last s.n, by
    change F Q (genTop (s.T.snoc st) (Fin.last s.n)) = _
    simp only [genTop, Fin.lastCases_last]⟩))

theorem zprod_mem_fld {Fl : Subfield L} {m : ℕ} (k : Fin m → ℤ) {g : Fin m → L} (hg : ∀ j, g j ∈ Fl) :
    zprod k g ∈ Fl := Fl.prod_mem fun j _ => Fl.zpow_mem (hg j) _

theorem zcomb_mem_fld {Fl : Subfield L} {m : ℕ} (k : Fin m → ℤ) {g : Fin m → L} (hg : ∀ j, g j ∈ Fl) :
    zcomb k g ∈ Fl := Fl.sum_mem fun j _ => Fl.mul_mem (Fl.intCast_mem _) (hg j)

end SpecVisitPre

section SpecVisit

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
  [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]
variable {P0 : Const.LocalSpec (0 : Derivation ℤ K K) L} {Kc : Subfield L} {κ'' : K₀ →+* L} {e₀ : ExprK K₀}
  {S : ExpLog L} {X : L}

/-- **One visit keeps TB-S2a's invariant** (no regularity, no hypothesis on the values). -/
theorem SpecInvC.visit {ι : K₀ → K} (hι : Function.Injective ι)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    (hP0 : ∀ c₀, ι c₀ ∈ P0.A ∧ F P0 (ι c₀) = κ'' c₀) (hP0Kc : ∀ c ∈ P0.A, F P0 c ∈ Kc)
    {σ : List K} {Lg : List (LedgerE K)}
    (hL : ∀ ent ∈ Lg, ent.a σ ∈ P0.A ∧ ent.b σ ∈ P0.A ∧ F P0 (ent.a σ) ∈ S.A ∧
      FlagId S ent (F P0 (ent.a σ)) (F P0 (ent.b σ)))
    {s s' : StC K} {p : ℕ} {a : AnnC K} (hv : VisitedC σ Lg (e₀.mapC ι).subterms s p a s')
    (hs : s.sh.length = s.n) (hshA : ∀ j, s.shF j ∈ P0.A ∧ F P0 (s.shF j) ∈ S.A)
    (hnew : ∀ h', a = .genL h' → h' ∈ P0.A ∧ F P0 h' ∈ S.A)
    (hdiv : ∀ d c q m, a = .genE d c q m → ∀ y ∈ S.A, y / (d : L) ∈ S.A)
    (I : SpecInvC P0 Kc κ'' e₀ S X s) : Nonempty (SpecInvC P0 Kc κ'' e₀ S X s') := by
  have _ : CharZero L := (RingHom.charZero_iff κ''.injective).mp inferInstance
  have hloc : ∀ {node₀ : ExprK K₀}, e₀.subterms[p]? = some node₀ → node₀.LocalOK κ'' S X :=
    fun hn => hdef _ (List.mem_of_getElem? hn)
  cases hv with
  | x hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    exact I.set _ _ I.hx.1 (by rw [I.hx.2, getD_of_getElem?K hn₀]; rfl) (by rw [I.hx.2]; exact fld_X _)
  | cst c hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i c₀
    subst he
    obtain ⟨h, hv⟩ := I.hc _ (hP0 c₀).1
    exact I.set _ _ h (by rw [hv, (hP0 c₀).2, getD_of_getElem?K hn₀]; rfl)
      (by rw [hv]; exact fld_Kc _ (hP0Kc _ (hP0 c₀).1))
  | add b c vb vc hn hb hc =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ c₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨h2, v2⟩ := I.child hι hn₀ (by simp [ExprK.children]) hc
    exact I.set _ _ (I.P.A.add_mem h1 h2)
      (by rw [F_add h1 h2, v1, v2, getD_of_getElem?K hn₀]; rfl)
      (by rw [F_add h1 h2]; exact add_mem (I.childF hb) (I.childF hc))
  | mul b c vb vc hn hb hc =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ c₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨h2, v2⟩ := I.child hι hn₀ (by simp [ExprK.children]) hc
    exact I.set _ _ (I.P.A.mul_mem h1 h2)
      (by rw [F_mul h1 h2, v1, v2, getD_of_getElem?K hn₀]; rfl)
      (by rw [F_mul h1 h2]; exact mul_mem (I.childF hb) (I.childF hc))
  | neg b vb hn hb =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    exact I.set _ _ (I.P.A.neg_mem h1) (by rw [F_neg h1, v1, getD_of_getElem?K hn₀]; rfl)
      (by rw [F_neg h1]; exact neg_mem (I.childF hb))
  | inv b vb hn hb h0 =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    have hF : F I.P vb ≠ 0 := by rw [v1]; exact hloc hn₀
    obtain ⟨hi, hiv⟩ := inv_mem h1 hF
    exact I.set _ _ hi (by rw [hiv, v1, getD_of_getElem?K hn₀]; rfl)
      (by rw [hiv]; exact inv_mem (I.childF hb))
  | zpow b z vb hn hb h0 =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀ z₀
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    obtain ⟨hz, hzv⟩ := zpow_mem h1 z (fun hz => by rw [v1]; exact hloc hn₀ hz)
    exact I.set _ _ hz (by rw [hzv, v1, getD_of_getElem?K hn₀]; rfl)
      (by rw [hzv]; exact zpow_mem (I.childF hb) z)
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
    refine I.push hs _ p hh _ Q hup ht ⟨Q.A.sub_mem ht hcu', ?_⟩ ?_ ?_ ?_
    · rw [F_sub ht hcu', htv, show F Q (LvlK.cst (s.n + 1) hh) = F Q (LvlK.up (LvlK.cst s.n hh))
        from rfl, hcuv, hcstv, hτdef, add_sub_cancel_right, getD_of_getElem?K hn₀]; rfl
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      obtain ⟨hu, huv⟩ := hup _ h1
      refine ⟨ht, hu, ?_, ?_⟩
      · rw [htv]; exact S.A.add_mem (S.Lg_mem _ hP) hhA
      · rw [htv, huv, v1, hτdef, S.E_add _ (S.Lg_mem _ hP) _ hhA, S.E_Lg _ hP]
    · rw [F_sub ht hcu', show F Q (LvlK.cst (s.n + 1) hh) = F Q (LvlK.up (LvlK.cst s.n hh))
        from rfl, hcuv, hcstv]
      exact Subfield.sub_mem _ (fld_t _ p hh _ Q) (fld_Kc _ (hP0Kc _ hh0))
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      obtain ⟨hu, huv⟩ := hup _ h1
      exact ⟨fld_t _ p hh _ Q, by rw [huv]; exact I.fld_mono _ Q hup p hh _ (I.childF hb)⟩
  | genE b vb d c q m hn hb hd hlen hq =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    have hA : b₀.eval κ'' S X ∈ S.A := hloc hn₀
    have hk : c.length = s.n := hlen.1
    obtain ⟨hcA0, hcB0, hcA, hcE⟩ := ledger_combP P0 S σ Lg hL m hlen.2.2
    have hθ : ∀ j, s.T.theta j ∈ I.P.A := fun j => (I.hθ j).1
    have hρ : ∀ j, s.T.rad j ∈ I.P.A := fun j => (I.hθ j).2.1
    obtain ⟨hz, hzv⟩ := combZ_memF I.P (vecOf c s.n) hθ
    obtain ⟨hshz0, hshzv⟩ := zcomb_memF (P := P0) (vecOf c s.n) (fun j => (hshA j).1)
    have hshzA : F P0 (zcomb (vecOf c s.n) s.shF) ∈ S.A := by
      rw [hshzv]; exact S.zcomb_mem _ fun j => (hshA j).2
    have hEθ : S.E (zcomb (vecOf c s.n) fun j => F I.P (s.T.theta j)) =
        zprod (vecOf c s.n) (fun j => F I.P (s.T.rad j)) * S.E (F P0 (zcomb (vecOf c s.n) s.shF)) := by
      rw [S.E_zcomb _ fun j => (I.hθ j).2.2.1, hshzv, S.E_zcomb _ fun j => (hshA j).2, ← zprod_mul]
      congr 1; funext j; exact (I.hθ j).2.2.2
    have hθA : (zcomb (vecOf c s.n) fun j => F I.P (s.T.theta j)) ∈ S.A :=
      S.zcomb_mem _ fun j => (I.hθ j).2.2.1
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
    have hN0A : N0 ∈ S.A := S.A.add_mem (S.A.sub_mem hA (by rw [hqF]; exact S.A.add_mem hcA hshzA)) hθA
    have hargA : N0 / (d : L) ∈ S.A := hdiv d c q m rfl _ hN0A
    set τ := S.E (N0 / (d : L)) with hτdef
    have hτ : τ′ = F I.P (s.T.D ((vb - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) /
        ((d : ℕ) : LvlK K s.n))) * τ := by
      rw [hτdef, S.deriv_E _ hargA, F_deriv hargM, hargF]
    obtain ⟨Q, hup, ht, htv⟩ := extend_exp I.P hargM τ hτ
    obtain ⟨hr, hrv⟩ := radProd_memF I.P (fun j => - vecOf c s.n j) hρ (fun j => I.rad_ne_zero j)
    obtain ⟨hcb, hcbv⟩ := I.hc _ hcB0
    have hcorr := I.P.A.mul_mem hr hcb
    obtain ⟨hcu, hcuv⟩ := hup _ hcorr
    obtain ⟨htd, htdv⟩ := LocalSpecF.pow_mem ht d
    refine I.push hs _ p 0 _ Q hup ht ⟨?_, ?_⟩ ?_ ?_ ?_
    · rw [npowB_eq]; exact Q.A.mul_mem htd hcu
    · rw [npowB_eq, F_mul htd hcu, htdv, hcuv, F_mul hr hcb, hrv, hcbv, htv, zprod_neg,
        getD_of_getElem?K hn₀]
      change _ = S.E (b₀.eval κ'' S X)
      have hyd : τ ^ d = S.E N0 := by
        rw [hτdef, ← zpow_natCast, ← S.E_zsmul hargA, natCast_zsmul, nsmul_eq_mul,
          mul_div_cancel₀ _ hdL]
      have hsplit : N0 = b₀.eval κ'' S X + -(F P0 (combA σ Lg m)) +
          (-(F P0 (zcomb (vecOf c s.n) s.shF)) + zcomb (vecOf c s.n) fun j => F I.P (s.T.theta j)) := by
        rw [hN0, hqF]; ring
      rw [hyd, hsplit, S.E_add _ (S.A.add_mem hA (S.A.neg_mem hcA)) _
          (S.A.add_mem (S.A.neg_mem hshzA) hθA), S.E_add _ hA _ (S.A.neg_mem hcA),
        S.E_add _ (S.A.neg_mem hshzA) _ hθA, hEθ, ← hcE]
      have hne1 := S.E_neg_mul hshzA
      have hne2 := S.E_neg_mul hcA
      have hZ : (zprod (vecOf c s.n) fun j => F I.P (s.T.rad j)) ≠ 0 :=
        zprod_ne_zero _ _ fun j => I.rad_ne_zero j
      field_simp
      linear_combination (S.E (b₀.eval κ'' S X) * S.E (-F P0 (combA σ Lg m)) *
        S.E (F P0 (combA σ Lg m))) * hne1 + S.E (b₀.eval κ'' S X) * hne2
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      obtain ⟨hu, huv⟩ := hup _ hargM
      refine ⟨hu, ht, ?_, ?_⟩
      · rw [huv, hargF]; exact hargA
      · rw [huv, hargF, htv, F_zero, S.E_zero, mul_one]
    · rw [npowB_eq, F_mul htd hcu, htdv, hcuv, F_mul hr hcb, hrv, hcbv]
      exact Subfield.mul_mem _ (Subfield.pow_mem _ (fld_t _ p 0 _ Q) d)
        (I.fld_mono _ Q hup p 0 _ (Subfield.mul_mem _ (zprod_mem_fld _ fun j => (I.hfθ j).2)
          (fld_Kc _ (hP0Kc _ hcB0))))
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      obtain ⟨hu, huv⟩ := hup _ hargM
      refine ⟨?_, fld_t _ p 0 _ Q⟩
      rw [huv, hargF]
      apply I.fld_mono _ Q hup p 0 _
      refine Subfield.div_mem _ (Subfield.add_mem _ (Subfield.sub_mem _ ?_
        (fld_Kc _ (hP0Kc _ hq0))) (zcomb_mem_fld _ fun j => (I.hfθ j).1)) (natCast_mem _ d)
      rw [← v1]; exact I.childF hb
  | rwE b vb k m q hn hb hlen hvq hq =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    obtain ⟨h1, v1⟩ := I.child hι hn₀ (by simp [ExprK.children]) hb
    have hk : k.length = s.n := hlen.1
    obtain ⟨hcA0, hcB0, hcA, hcE⟩ := ledger_combP P0 S σ Lg hL m hlen.2.2
    have hθ : ∀ j, s.T.theta j ∈ I.P.A := fun j => (I.hθ j).1
    have hρ : ∀ j, s.T.rad j ∈ I.P.A := fun j => (I.hθ j).2.1
    obtain ⟨hz, hzv⟩ := combZ_memF I.P (vecOf k s.n) hθ
    obtain ⟨hshz0, hshzv⟩ := zcomb_memF (P := P0) (vecOf k s.n) (fun j => (hshA j).1)
    have hshzA : F P0 (zcomb (vecOf k s.n) s.shF) ∈ S.A := by
      rw [hshzv]; exact S.zcomb_mem _ fun j => (hshA j).2
    have hEθ : S.E (zcomb (vecOf k s.n) fun j => F I.P (s.T.theta j)) =
        zprod (vecOf k s.n) (fun j => F I.P (s.T.rad j)) * S.E (F P0 (zcomb (vecOf k s.n) s.shF)) := by
      rw [S.E_zcomb _ fun j => (I.hθ j).2.2.1, hshzv, S.E_zcomb _ fun j => (hshA j).2, ← zprod_mul]
      congr 1; funext j; exact (I.hθ j).2.2.2
    have hθA : (zcomb (vecOf k s.n) fun j => F I.P (s.T.theta j)) ∈ S.A :=
      S.zcomb_mem _ fun j => (I.hθ j).2.2.1
    have hq0 : q ∈ P0.A := by
      have : q = combA σ Lg m - s.shK k := by rw [← hq]; ring
      rw [this, s.shK_eq k hk hs]; exact P0.A.sub_mem hcA0 hshz0
    have hqF : F P0 q = F P0 (combA σ Lg m) - F P0 (zcomb (vecOf k s.n) s.shF) := by
      rw [← F_sub hcA0 hshz0, ← s.shK_eq k hk hs, ← hq, add_sub_cancel_right]
    obtain ⟨hcq, hcqv⟩ := I.hc q hq0
    obtain ⟨hcb, hcbv⟩ := I.hc _ hcB0
    obtain ⟨hr, hrv⟩ := radProd_memF I.P (vecOf k s.n) hρ (fun j => I.rad_ne_zero j)
    refine I.set _ _ (I.P.A.mul_mem hr hcb) ?_ (by
      rw [F_mul hr hcb, hrv, hcbv]
      exact Subfield.mul_mem _ (zprod_mem_fld _ fun j => (I.hfθ j).2) (fld_Kc _ (hP0Kc _ hcB0)))
    rw [getD_of_getElem?K hn₀]
    change _ = S.E (b₀.eval κ'' S X)
    rw [F_mul hr hcb, hrv, hcbv, ← v1, hvq, F_add hz hcq, hzv, hcqv, hqF,
      S.E_add _ hθA _ (S.A.sub_mem hcA hshzA), hEθ, sub_eq_add_neg,
      S.E_add _ hcA _ (S.A.neg_mem hshzA), hcE]
    have hne := S.E_neg_mul hshzA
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
    obtain ⟨hcA0, hcB0, hcA, hcE⟩ := ledger_combP P0 S σ Lg hL m hlen.2.2
    have hθ : ∀ j, s.T.theta j ∈ I.P.A := fun j => (I.hθ j).1
    have hρ : ∀ j, s.T.rad j ∈ I.P.A := fun j => (I.hθ j).2.1
    obtain ⟨hshz0, hshzv⟩ := zcomb_memF (P := P0) (vecOf k s.n) (fun j => (hshA j).1)
    have hshzA : F P0 (zcomb (vecOf k s.n) s.shF) ∈ S.A := by
      rw [hshzv]; exact S.zcomb_mem _ fun j => (hshA j).2
    have hEθ : S.E (zcomb (vecOf k s.n) fun j => F I.P (s.T.theta j)) =
        zprod (vecOf k s.n) (fun j => F I.P (s.T.rad j)) * S.E (F P0 (zcomb (vecOf k s.n) s.shF)) := by
      rw [S.E_zcomb _ fun j => (I.hθ j).2.2.1, hshzv, S.E_zcomb _ fun j => (hshA j).2, ← zprod_mul]
      congr 1; funext j; exact (I.hθ j).2.2.2
    have hθA : (zcomb (vecOf k s.n) fun j => F I.P (s.T.theta j)) ∈ S.A :=
      S.zcomb_mem _ fun j => (I.hθ j).2.2.1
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
    refine I.set _ _ (I.P.A.add_mem hq hcl) ?_ (by
      rw [F_add hq hcl, hqv, hclv]
      exact Subfield.add_mem _ (Subfield.sum_mem _ fun j _ => Subfield.mul_mem _
        (SubfieldClass.ratCast_mem _ _) (I.hfθ j).1) (fld_Kc _ (hP0Kc _ hlam0)))
    rw [getD_of_getElem?K hn₀]
    change _ = S.Lg (b₀.eval κ'' S X)
    set w := F I.P (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta +
      LvlK.cst s.n ((combA σ Lg m - s.shK k) / (N : K))) with hw
    have hNw : (N : L) * w = (zcomb (vecOf k s.n) fun j => F I.P (s.T.theta j)) +
        (F P0 (combA σ Lg m) - F P0 (zcomb (vecOf k s.n) s.shF)) := by
      rw [hw, F_add hq hcl, hqv, hclv, hlamF, mul_add, Finset.mul_sum, zcomb]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        field_simp
      · field_simp
    have hNwA : (N : L) * w ∈ S.A := by rw [hNw]; exact S.A.add_mem hθA (S.A.sub_mem hcA hshzA)
    obtain ⟨hr, hrv⟩ := radProd_memF I.P (vecOf k s.n) hρ (fun j => I.rad_ne_zero j)
    obtain ⟨hcb, hcbv⟩ := I.hc _ hcB0
    have hpowF : F I.P vb ^ N = F P0 (combB σ Lg m) * zprod (vecOf k s.n) fun j => F I.P (s.T.rad j) := by
      rw [← (LocalSpecF.pow_mem h1 N).2, hpow, F_mul hcb hr, hcbv, hrv]
    have hENw : S.E ((N : L) * w) = (b₀.eval κ'' S X) ^ N := by
      rw [hNw, S.E_add _ hθA _ (S.A.sub_mem hcA hshzA), hEθ, sub_eq_add_neg,
        S.E_add _ hcA _ (S.A.neg_mem hshzA), hcE, ← v1, hpowF]
      have hne := S.E_neg_mul hshzA
      set Z := zprod (vecOf k s.n) fun j => F I.P (s.T.rad j)
      linear_combination (Z * F P0 (combB σ Lg m)) * hne
    have h2 : (N : L) * w = (N : L) * S.Lg (b₀.eval κ'' S X) := by
      rw [← S.Lg_E _ hNwA, hENw, S.Lg_pow hP]
    exact mul_left_cancel₀ hNL h2

end SpecVisit

/-! ## TB-S2a -/

section S2a

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- A well-formed ledger: entry `i` is about symbol `i`. -/
theorem ledgerOK_idx {J : ℕ} {Lg : List (LedgerE K)} (h : ledgerOK J Lg = true) :
    Lg.length ≤ J ∧ ∀ i (hi : i < Lg.length),
      (∃ c b ab, Lg[i] = .logK i c b ab) ∨ (∃ a, Lg[i] = .expK i a) := by
  unfold ledgerOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := h.2 (Lg[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
  cases hL : Lg[i] with
  | logK j c b ab =>
    rw [hL] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact Or.inl ⟨c, b, ab, by rw [this.1.1]⟩
  | expK j a =>
    rw [hL] at this
    simp only [beq_iff_eq] at this
    exact Or.inr ⟨a, by rw [this]⟩

set_option linter.unusedSimpArgs false in
/-- A checked certificate (with or without a descent): the walk and the output read off its end
state. -/
theorem repOfC_ok_walk {ι : K₀ → K} {J : ℕ} {σ : List K} {e : ExprK K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} (h : repOfC ι J σ e c = .ok o) :
    σ.length = J ∧ ledgerOK J c.ledger = true ∧ exactOK c.ledger c.visit = true ∧
    ∃ s, walkC σ c.ledger e.subterms c.visit = .ok s ∧ s.val.length = e.subterms.length ∧
      ∃ v dsc, s.get (e.subterms.length - 1) = some v ∧
        o = ⟨s.n, s.T, s.val, s.sh, v, c.ledger, dsc⟩ := by
  unfold repOfC at h
  by_cases h1 : σ.length = J
  swap; · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2 : ledgerOK J c.ledger = true
  swap; · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2' : exactOK c.ledger c.visit = true
  swap; · simp [h1, h2, h2', throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  refine ⟨h1, h2, h2', ?_⟩
  cases hw : walkC σ c.ledger e.subterms c.visit with
  | error m => simp [h1, h2, h2', hw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  | ok s =>
    by_cases h3 : s.val.length = e.subterms.length
    swap; · simp [h1, h2, h2', hw, h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    cases hv : s.get (e.subterms.length - 1) with
    | none => simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    | some v =>
      simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure, StC.getE] at h
      refine ⟨s, rfl, h3, v, ?_⟩
      split at h
      · split_ifs at h; cases h; exact ⟨none, hv, rfl⟩
      · split_ifs at h <;> first | (cases h; exact ⟨_, hv, rfl⟩) | cases h

/-- TB-S2a's proof, with the invariant at the end of the walk (for TB-S2). -/
theorem walk_specInv (ι : K₀ → K) (J : ℕ) (σ : List K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o) (hW : c.hasW = false)
    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    Function.Injective ι ∧ ∃ P0 : Const.LocalSpec (0 : Derivation ℤ K K) L,
      (∀ c₀, ι c₀ ∈ P0.A ∧ F P0 (ι c₀) = (algebraMap C L).comp κ c₀) ∧
      (∀ c ∈ P0.A, F P0 c ∈ (algebraMap C L).fieldRange) ∧
      Nonempty (SpecInvC P0 (algebraMap C L).fieldRange ((algebraMap C L).comp κ) e₀ S X
        ⟨o.n, o.T, o.vals, o.sh⟩) := by
  obtain ⟨hσJ, hok, -, st, hw, -, v, dsc, -, rfl⟩ := repOfC_ok_walk h
  obtain ⟨ψ, h1, h2, h3, h4⟩ := hA
  set κ'' : K₀ →+* L := (algebraMap C L).comp κ
  have hmemι : ∀ c₀, ι c₀ ∈ (Subring.closure (Set.range ι ∪ {y | y ∈ σ})) := fun c₀ => Subring.subset_closure (Or.inl ⟨c₀, rfl⟩)
  have hmemσ : ∀ i, σ.getD i 0 ∈ (Subring.closure (Set.range ι ∪ {y | y ∈ σ})) := by
    intro i
    by_cases hi : i < σ.length
    · rw [List.getD_eq_getElem _ _ hi]; exact Subring.subset_closure (Or.inr (List.getElem_mem _))
    · rw [List.getD_eq_default _ _ (by omega)]; exact (Subring.closure (Set.range ι ∪ {y | y ∈ σ})).zero_mem
  have hι : Function.Injective ι := by
    intro a b hab
    apply κ.injective
    rw [← h1 a (hmemι a), ← h1 b (hmemι b)]
    congr 1; exact Subtype.ext hab
  -- the base specialization of `K'`
  obtain ⟨P0, hP0, hP0K⟩ := exists_locSpec (Subring.closure (Set.range ι ∪ {y | y ∈ σ}))
    ((algebraMap C L).comp ψ) (fun a => hconst _) (algebraMap C L).fieldRange
    (fun a => ⟨ψ a, rfl⟩)
  have hP0Kc : ∀ c ∈ P0.A, F P0 c ∈ (algebraMap C L).fieldRange := fun c hc => by
    rw [F_of hc]; exact hP0K c hc
  have hP0F : ∀ a (ha : a ∈ (Subring.closure (Set.range ι ∪ {y | y ∈ σ}))), a ∈ P0.A ∧ F P0 a = algebraMap C L (ψ ⟨a, ha⟩) := by
    intro a ha
    obtain ⟨h, hv⟩ := hP0 a ha
    exact ⟨h, by rw [F_of h]; exact hv⟩
  have hP0ι : ∀ c₀, ι c₀ ∈ P0.A ∧ F P0 (ι c₀) = κ'' c₀ := by
    intro c₀
    obtain ⟨h, hv⟩ := hP0F _ (hmemι c₀)
    exact ⟨h, by rw [hv, h1]; rfl⟩
  -- the ledger's identities under `P0`
  have hL : ∀ ent ∈ c.ledger, ent.a σ ∈ P0.A ∧ ent.b σ ∈ P0.A ∧ F P0 (ent.a σ) ∈ S.A ∧
      FlagId S ent (F P0 (ent.a σ)) (F P0 (ent.b σ)) := by
    intro ent hent
    obtain ⟨hlen, hidx⟩ := ledgerOK_idx hok
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
    have hiJ : i < J := lt_of_lt_of_le hi hlen
    have hiσ : i < σ.length := hσJ ▸ hiJ
    have hσi : ψ ⟨σ.getD i 0, hmemσ i⟩ = s.getD i 0 := by
      have := h2 i hiσ (hmemσ i)
      rw [this, List.getD_eq_getElem _ _ (by simpa [hs.1, ← hσJ] using hiσ)]
    have hsv := hs.2 i hiJ
    have hLDi := hLD _ hent
    have hiL : c.ledger[i]? = some c.ledger[i] := List.getElem?_eq_getElem hi
    rw [hiL] at hsv
    rcases hidx i hi with ⟨cc, bb, ab, he⟩ | ⟨aa, he⟩
    · rw [he] at hsv ⊢
      have hent' : LedgerE.logK i cc bb ab ∈ c.ledger := he ▸ List.getElem_mem hi
      obtain ⟨c₀, b₀, hc₀, hb₀, -, hbP⟩ := hLD _ hent'
      obtain ⟨haC, haA⟩ := h3 ((LedgerE.logK i cc bb ab).a σ)
        (List.mem_append_right _ (List.mem_map_of_mem hent'))
      obtain ⟨ha0, haF⟩ := hP0F _ haC
      have hbC : (LedgerE.logK i cc bb ab).b σ ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ}) := by
        simp only [LedgerE.b]; rw [← hb₀]; exact hmemι b₀
      obtain ⟨hb0, hbF⟩ := hP0F _ hbC
      refine ⟨ha0, hb0, by rw [haF]; exact haA, ?_⟩
      have haval : algebraMap C L (ψ ⟨(LedgerE.logK i cc bb ab).a σ, haC⟩) =
          algebraMap C L (κ c₀) * algebraMap C L (s.getD i 0) := by
        rw [← hσi, ← map_mul, ← h1 c₀ (hmemι c₀), ← map_mul]
        congr 2
        apply Subtype.ext
        simp only [LedgerE.a, Subring.coe_mul, hc₀]
      have hbval : F P0 ((LedgerE.logK i cc bb ab).b σ) = algebraMap C L (κ b₀) := by
        rw [hbF, ← h1 b₀ (hmemι b₀)]
        congr 2; exact Subtype.ext (by simp only [LedgerE.b]; exact hb₀.symm)
      have hsv' := hsv c₀ b₀ hc₀ hb₀
      cases ab with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hsv' hbP
        show S.E _ = _
        rw [haF, haval, hsv', S.E_Lg _ hbP, hbval]
      | true =>
        simp only [↓reduceIte] at hsv' hbP
        show S.E (2 * _) = _
        rw [haF, haval, ← mul_assoc, hsv', S.E_Lg _ hbP, hbval]
    · rw [he] at hsv ⊢
      have hent' : LedgerE.expK i aa ∈ c.ledger := he ▸ List.getElem_mem hi
      obtain ⟨a₀, ha₀⟩ := hLD _ hent'
      obtain ⟨haC, haA⟩ := h3 ((LedgerE.expK i aa).a σ)
        (List.mem_append_right _ (List.mem_map_of_mem hent'))
      obtain ⟨ha0, haF⟩ := hP0F _ haC
      obtain ⟨hb0, hbF⟩ := hP0F _ (hmemσ i)
      refine ⟨ha0, hb0, by rw [haF]; exact haA, ?_⟩
      simp only [LedgerE.b]
      rw [hbF, hσi, hsv a₀ ha₀, haF, ← h1 a₀ (hmemι a₀)]
      congr 3; exact Subtype.ext (by simp only [LedgerE.a]; exact ha₀.symm)
  have hshP : ∀ y ∈ st.sh, y ∈ P0.A ∧ F P0 y ∈ S.A := by
    intro y hy
    obtain ⟨hyC, hyA⟩ := h3 y (List.mem_append_left _ hy)
    obtain ⟨h0, hF⟩ := hP0F _ hyC
    exact ⟨h0, by rw [hF]; exact hyA⟩
  have hW' : ∀ pa ∈ c.visit, ∀ u h, pa.2 ≠ .genW u h := by
    intro pa hpa u h' heq
    have : c.hasW = true := List.any_eq_true.mpr ⟨pa, hpa, by rw [heq]⟩
    rw [hW] at this; cases this
  have hloc := (ExprK.defined_iff κ'' S X e₀).mp hdef
  have key := walkC_induction' (σ := σ) (L := c.ledger) (sub := (e₀.mapC ι).subterms)
    (fun s => s.sh.length = s.n ∧ ((∀ y ∈ s.sh, y ∈ P0.A ∧ F P0 y ∈ S.A) →
      Nonempty (SpecInvC P0 (algebraMap C L).fieldRange κ'' e₀ S X s))) ⟨rfl, fun _ => SpecInvC.init hX⟩ ?_ hW' hw
  · exact ⟨hι, P0, hP0ι, hP0Kc, key.2 hshP⟩
  · intro s' p a s'' hmem _ hv ⟨hs', ih⟩
    refine ⟨hv.len hs', fun hsh'' => ?_⟩
    obtain ⟨I⟩ := ih (fun y hy => hsh'' y (hv.sh_sub y hy))
    refine SpecInvC.visit hι hloc hP0ι hP0Kc hL hv hs' (fun j => hsh'' _ (hv.sh_sub _ ?_))
      (fun h' ha => hsh'' _ (hv.genL_mem h' ha)) (fun d cv q m ha => h4 _ hmem d cv q m ha) I
    simp only [StC.shF]
    rw [List.getD_eq_getElem _ _ (by rw [hs']; exact j.isLt)]
    exact List.getElem_mem _


/-- **TB-S2a (v3, M2: the specialization step, proved from `Defined`).** Under TB-S2's hypotheses,
the walk's values lie in a subring `R` of the tower over `K'` on which `CertInA`'s `ψ` extends to a
differential ring hom into `L` (`x ↦ X`, each generator to its realized value) sending each
subterm's value to its evaluation. -/
theorem walk_specialize (ι : K₀ → K) (J : ℕ) (σ : List K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o) (hW : c.hasW = false)
    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    ∃ (R : Subring (LvlK K o.n)) (ψ' : R →+* L),
      (∀ a (ha : a ∈ R), ∃ hD : o.T.D a ∈ R, ψ' ⟨_, hD⟩ = (ψ' ⟨a, ha⟩)′) ∧
      ∀ p v, (p, v) ∈ o.vals → ∃ hv : v ∈ R,
        ψ' ⟨v, hv⟩ = (e₀.subterms.getD p .x).eval ((algebraMap C L).comp κ) S X := by
  obtain ⟨-, P0, -, -, ⟨I⟩⟩ := walk_specInv ι J σ e₀ c o h hW κ hconst S X hX hLD s hs hA hdef
  refine ⟨I.P.A, I.P.ψ, fun a ha => ⟨I.P.hD a ha, I.P.hψ a ha⟩, fun p v hpv => ?_⟩
  obtain ⟨hv, hvF⟩ := I.hval _ hpv
  exact ⟨hv, by rw [← F_of hv]; exact hvF⟩

set_option linter.unusedSimpArgs false in
/-- A checked certificate with a descent: the descent's checks hold for the output's descent. -/
theorem repOfC_ok_some {ι : K₀ → K} {J : ℕ} {σ : List K} {e : ExprK K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} (h : repOfC ι J σ e c = .ok o) {T₀ : TowerK K₀ o.n} {top₀ : LvlK K₀ o.n}
    (hd : o.descent = some (T₀, top₀)) :
    towEq (TowerK.mapF ι T₀) o.T = true ∧ LvlK.mapF ι o.n top₀ = o.top ∧ IsRegularTowerK T₀ ∧
      ∃ L₀ : List (LedgerE K₀), o.ledger = L₀.map (LedgerE.map ι) := by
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
      simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure, StC.getE] at h
      split at h
      · split_ifs at h; cases h; simp at hd
      · rename_i d _
        split_ifs at h with hn h4 h5 h6 h7 h8
        cases h
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        refine ⟨by simpa using h4, by simpa using h5, (PF.regularS_iff _).mp (by simpa using h8),
          d.ledger₀, by simpa using h6⟩

/-- Every position is visited (any descent; no witness generator). -/
theorem repOfC_covers {ι : K₀ → K} {J : ℕ} {σ : List K} {e : ExprK K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} (h : repOfC ι J σ e c = .ok o) (hW : c.hasW = false) :
    ∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals := by
  obtain ⟨-, -, -, st, hw, hl, v, dsc, -, rfl⟩ := repOfC_ok_walk h
  have hW' : ∀ pa ∈ c.visit, ∀ u h, pa.2 ≠ .genW u h := by
    intro pa hpa u h' heq
    have : c.hasW = true := List.any_eq_true.mpr ⟨pa, hpa, by rw [heq]⟩
    rw [hW] at this; cases this
  have hpos : PosInvC e.subterms st :=
    walkC_induction' (PosInvC e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
      (fun _ _ _ _ _ hn hv h => h.visit hn hv) hW' hw
  exact hpos.covers hl

end S2a

end Risch.TB
