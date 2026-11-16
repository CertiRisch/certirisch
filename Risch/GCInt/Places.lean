import Risch.GCInt.Family
import Risch.GCInt.GI1

/-!
# ADR 0032 stage GI2: places of a realization from Laurent-series data

For a realization `R : GReal inp Ck L` (`Ck` algebraically closed), a pair `(s, yₜ)` of Laurent
series with `s` nonconstant and `f(s, yₜ) = 0` gives a place `φ : L → Ck⸨t⸩` (`x ↦ s`, `y ↦ yₜ`),
compatible with the derivation through `w = d/dt s` (a `DPlace`). This file: the base-specific step
(the base is `Ck(x)`, through `x ↦ s`; noted for the integrator-architecture spike).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.GCInt

open Risch Risch.GC Polynomial CompPoly
open scoped Differential

/-- Over an algebraically closed field, an integral element lies in the base. -/
lemma mem_range_of_isIntegral_algClosed {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {z : K} (hz : IsIntegral k z) : z ∈ (algebraMap k K).range := by
  have hq : (minpoly k z).leadingCoeff = 1 := minpoly.monic hz
  have h : (minpoly k z).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hz)
  have h0 : aeval z (minpoly k z) = 0 := minpoly.aeval k z
  rw [eq_X_add_C_of_degree_eq_one h, hq, C_1, one_mul, aeval_add, aeval_X, aeval_C,
    add_eq_zero_iff_eq_neg] at h0
  exact ⟨-(minpoly k z).coeff 0, by rw [map_neg]; exact h0.symm⟩

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- `x` is transcendental over `Ck`: an algebraic `x` would lie in `Ck` and be constant. -/
lemma GReal.aeval_x_ne_zero_Ck {p : Ck[X]} (hp : p ≠ 0) : aeval R.x p ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := mem_range_of_isIntegral_algClosed (show IsAlgebraic Ck R.x from ⟨p, hp, h0⟩).isIntegral
  have := R.x_deriv
  rw [← hk, R.const k] at this
  exact zero_ne_one this

/-- `ψ : Ck(X) → L`, `X ↦ x`. -/
noncomputable def GReal.ψ : RatFunc Ck →+* L :=
  RatFunc.liftRingHom (aeval R.x).toRingHom fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero_Ck (nonZeroDivisors.ne_zero hp))

lemma GReal.ψ_algebraMap (p : Ck[X]) : R.ψ (algebraMap Ck[X] (RatFunc Ck) p) = aeval R.x p := by
  have := RatFunc.liftRingHom_apply_div (aeval R.x).toRingHom (fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.aeval_x_ne_zero_Ck (nonZeroDivisors.ne_zero hp))) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma GReal.ψ_C (k : Ck) : R.ψ (RatFunc.C k) = algebraMap Ck L k := by
  rw [← RatFunc.algebraMap_C, R.ψ_algebraMap, aeval_C]

lemma GReal.ψ_X : R.ψ RatFunc.X = R.x := by
  rw [← RatFunc.algebraMap_X, R.ψ_algebraMap, aeval_X]

/-! ## `Ck⟮x⟯ ≅ Ck(X)` -/

/-- The field `K′ = Ck⟮x⟯` inside `L`. -/
abbrev GReal.Kx : IntermediateField Ck L := IntermediateField.adjoin Ck {R.x}

lemma GReal.ψ_mem (r : RatFunc Ck) : R.ψ r ∈ R.Kx := by
  induction r using RatFunc.induction_on with
  | f p q _ =>
    rw [map_div₀, R.ψ_algebraMap, R.ψ_algebraMap]
    have hx : R.x ∈ R.Kx := IntermediateField.mem_adjoin_simple_self Ck R.x
    have hmem : ∀ p : Ck[X], aeval R.x p ∈ R.Kx := by
      intro p
      induction p using Polynomial.induction_on with
      | C a => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ a
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | monomial k a _ =>
        rw [map_mul, map_pow, aeval_C, aeval_X]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hx _)
    exact div_mem (hmem p) (hmem q)

lemma GReal.Kx_le_range : R.Kx ≤ (R.ψ.fieldRange).toIntermediateField (fun k => ⟨RatFunc.C k, R.ψ_C k⟩) := by
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  exact ⟨RatFunc.X, R.ψ_X⟩

/-- `ψ : Ck(X) ≃ K′`. -/
noncomputable def GReal.eψ : RatFunc Ck ≃+* R.Kx :=
  RingEquiv.ofBijective (R.ψ.codRestrict R.Kx.toSubfield R.ψ_mem)
    ⟨fun a b h => R.ψ.injective (congrArg Subtype.val h), fun z => by
      obtain ⟨r, hr⟩ := R.Kx_le_range z.2
      exact ⟨r, Subtype.ext hr⟩⟩

lemma GReal.eψ_apply (r : RatFunc Ck) : (R.eψ r : L) = R.ψ r := rfl

/-! ## `f` is the minimal polynomial of `y` over `K′`; `L = K′⟮y⟯` -/

/-- `ℚ[x] → K′`. -/
noncomputable def GReal.σ : ℚ[X] →+* R.Kx :=
  R.eψ.toRingHom.comp ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck)))

lemma GReal.σ_val (p : ℚ[X]) : (R.σ p : L) = p.eval₂ (algebraMap ℚ L) R.x := by
  show R.ψ _ = _
  rw [RingHom.comp_apply, coe_mapRingHom, R.ψ_algebraMap, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext fun a => by simp only [eq_ratCast, map_ratCast]

/-- `f` over `K′`. -/
noncomputable def GReal.fK : R.Kx[X] := inp.C.toPoly.map R.σ

lemma GReal.fK_monic : R.fK.Monic := by
  unfold GReal.fK Curve.toPoly
  refine Polynomial.Monic.map _ (Polynomial.monic_X_pow_add ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (CPolynomial.toPoly (inp.C.low.getD i 0)) *
    Polynomial.X ^ i)]
  exact Polynomial.degree_sum_fin_lt _

lemma GReal.aeval_y_fK : aeval R.y R.fK = 0 := by
  rw [GReal.fK, aeval_def, eval₂_map]
  have : (algebraMap R.Kx L).comp R.σ = Polynomial.eval₂RingHom (algebraMap ℚ L) R.x :=
    RingHom.ext fun p => R.σ_val p
  rw [this]; exact R.curve

lemma GReal.y_isIntegral : IsIntegral R.Kx R.y := ⟨R.fK, R.fK_monic, R.aeval_y_fK⟩

lemma GReal.adjoin_y_eq_top : IntermediateField.adjoin R.Kx {R.y} = ⊤ := by
  have h := IntermediateField.adjoin_simple_adjoin_simple Ck (α := R.x) R.y
  rw [show (IntermediateField.adjoin Ck {R.x, R.y} : IntermediateField Ck L) = ⊤ from R.gen] at h
  exact IntermediateField.restrictScalars_injective Ck (h.trans IntermediateField.restrictScalars_top.symm)

lemma toPoly_monic' (C : Curve) : C.toPoly.Monic := by
  unfold Curve.toPoly
  refine Polynomial.monic_X_pow_add ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (CPolynomial.toPoly (C.low.getD i 0)) *
    Polynomial.X ^ i)]
  exact Polynomial.degree_sum_fin_lt _

lemma toPoly_natDegree' (C : Curve) : C.toPoly.natDegree = C.n := by
  unfold Curve.toPoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow, ← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (CPolynomial.toPoly (C.low.getD i 0)) *
    Polynomial.X ^ i)]
  exact Polynomial.degree_sum_fin_lt _

lemma GReal.fK_natDegree : R.fK.natDegree = inp.C.n := by
  rw [GReal.fK, (toPoly_monic' inp.C).natDegree_map, toPoly_natDegree']

/-- **`f` is the minimal polynomial of `y` over `K′`** (by `deg` and `gen`). -/
lemma GReal.minpoly_y : minpoly R.Kx R.y = R.fK := by
  have hfin : Module.finrank R.Kx (IntermediateField.adjoin R.Kx {R.y}) = inp.C.n := by
    rw [R.adjoin_y_eq_top, IntermediateField.finrank_top']; exact R.deg
  rw [IntermediateField.adjoin.finrank R.y_isIntegral] at hfin
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic R.y_isIntegral) R.fK_monic
    (minpoly.dvd _ _ R.aeval_y_fK) ?_).symm
  rw [R.fK_natDegree, hfin]

/-! ## The bivariate chain rule (generic: any Leibniz map killing `ℚ`) -/

section Chain

variable {A : Type*} [CommRing A] [Algebra ℚ A] (D : A → A) (hadd : ∀ a b, D (a + b) = D a + D b)
  (hmul : ∀ a b, D (a * b) = a * D b + b * D a) (hrat : ∀ q : ℚ, D (algebraMap ℚ A q) = 0)
include hadd hmul hrat

lemma D_zero : D 0 = 0 := by
  have := hrat 0; rwa [map_zero] at this

lemma D_sum {ι : Type*} (s : Finset ι) (g : ι → A) : D (∑ i ∈ s, g i) = ∑ i ∈ s, D (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact D_zero D hadd hmul hrat
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

lemma D_pow (a : A) (k : ℕ) : D (a ^ k) = (k : A) * a ^ (k - 1) * D a := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    have := hrat 1; rwa [map_one] at this
  | succ k ih =>
    rw [pow_succ, hmul, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- The univariate chain rule: `D (p(a)) = p′(a) · D a` for `p ∈ ℚ[X]`. -/
lemma D_eval₂ (p : ℚ[X]) (a : A) :
    D (p.eval₂ (algebraMap ℚ A) a) = (derivative p).eval₂ (algebraMap ℚ A) a * D a := by
  induction p using Polynomial.induction_on with
  | C c => rw [eval₂_C, hrat, derivative_C, eval₂_zero, zero_mul]
  | add p q hp hq => rw [eval₂_add, hadd, hp, hq, derivative_add, eval₂_add, add_mul]
  | monomial k c _ =>
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, hmul, hrat, mul_zero, add_zero, D_pow D hadd hmul hrat,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, eval₂_mul, eval₂_C,
      eval₂_mul, eval₂_C, eval₂_X_pow, map_natCast]
    ring

/-- `∂P/∂x`: the coefficients differentiated. -/
noncomputable def dx2 (P : ℚ[X][X]) : ℚ[X][X] := P.sum fun i c => Polynomial.C (derivative c) * X ^ i

/-- **The bivariate chain rule:** `D(P(a, b)) = P_x(a, b)·D a + P_y(a, b)·D b`. -/
lemma D_eval₂₂ (P : ℚ[X][X]) (a b : A) :
    D (P.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ A) a) b) =
      (dx2 P).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ A) a) b * D a +
        (derivative P).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ A) a) b * D b := by
  induction P using Polynomial.induction_on with
  | C c =>
    rw [eval₂_C, dx2, sum_C_index (by simp), eval₂_mul, eval₂_C, eval₂_X_pow, pow_zero, mul_one,
      derivative_C, eval₂_zero, zero_mul, add_zero]
    simp only [coe_eval₂RingHom]
    exact D_eval₂ D hadd hmul hrat c a
  | add P Q hP hQ =>
    have hs : dx2 (P + Q) = dx2 P + dx2 Q := by
      unfold dx2
      exact sum_add_index P Q _ (fun i => by simp) (fun i c₁ c₂ => by simp [add_mul])
    rw [eval₂_add, hadd, hP, hQ, hs, derivative_add, eval₂_add, eval₂_add]
    ring
  | monomial k c _ =>
    have hdx : dx2 (Polynomial.C c * X ^ (k + 1)) = Polynomial.C (derivative c) * X ^ (k + 1) := by
      rw [dx2, C_mul_X_pow_eq_monomial]
      exact sum_monomial_index _ _ (by simp)
    rw [hdx, eval₂_mul, eval₂_C, eval₂_X_pow, hmul, D_pow D hadd hmul hrat]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, eval₂_mul,
      eval₂_C, eval₂_X_pow, map_natCast, coe_eval₂RingHom, eval₂_natCast, Nat.add_sub_cancel]
    rw [D_eval₂ D hadd hmul hrat]
    ring

end Chain

end Risch.GCInt
