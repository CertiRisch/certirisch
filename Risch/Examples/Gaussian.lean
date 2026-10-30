import Risch.Monomial.ExpCriterion
import Risch.Rational.LogDeriv

/-!
# `∫ exp(−x²)` is not elementary: H6, H6′ (ADR 0004, T12)

Over `C(x)` with `C` any field of characteristic 0 with the trivial
derivation (ADR 0004 D7: `[IsAlgClosed C]` dropped):

1. **Regularity**: `(−x²)′ = −2x` is a nonzero polynomial, so not the
   logarithmic derivative of a `C(x)`-radical; H2b gives no new constants.
2. **H5** reduces the question to `a′ − 2x·a = 1` in `C(x)`.
3. **Unsolvable** (Rosenlicht 1972 p.971; Conrad Ex. 4.6): a pole of `a`
   becomes one order higher in `a′`, which nothing cancels, so `a` is a
   polynomial; then the coefficient of `x^{deg a + 1}` is `−2·lc(a) ≠ 0`.

`gaussian_not_elementary` (H6) has the same-constants meaning: no elementary
extension of `E` with the constants of `E` contains an antiderivative of `t`.
-/

namespace Risch

open Polynomial IsDedekindDomain WithZero
open scoped Differential Risch

universe u

section Unsolvable

variable {C : Type*} [Field C] [CharZero C] [Differential C] [Fact (∀ c : C, c′ = 0)]

local notation "φ" => algebraMap C[X] (RatFunc C)

omit [CharZero C] in
/-- The scoped derivation of `C(x)` is the model's, with `η = 1`. -/
lemma ratFunc_deriv_eq_monomialDerivation (y : RatFunc C) :
    y′ = monomialDerivation (φ (Polynomial.C 1)) y := by
  rw [show φ (Polynomial.C 1) = 1 by simp, monomialDerivation_one]
  rfl

omit [CharZero C] [Differential C] [Fact (∀ c : C, c′ = 0)] in
lemma neg_two_X_eq : (-2 * RatFunc.X : RatFunc C) = φ (Polynomial.C (-2) * X) := by
  rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_neg, map_ofNat]

/-- `a′ − 2x·a = 1` has no solution in `C(x)` (Rosenlicht 1972 p.971). -/
theorem not_exists_deriv_add_mul_neg_two_X_eq_one :
    ¬ ∃ a : RatFunc C, (1 : RatFunc C) = a′ + a * (-2 * RatFunc.X) := by
  rintro ⟨a, ha⟩
  have hnc : ModelNoNewConstants (Polynomial.C (1 : C)) :=
    modelNoNewConstants_of_primitive 1 fun v hv =>
      one_ne_zero (hv.symm.trans ((Fact.out : ∀ c : C, c′ = 0) v))
  -- 1. `a` has no pole
  have hpole : ∀ (p : C[X]) (hp : Irreducible p), valuationAt hp a ≤ 1 := by
    intro p hp
    by_contra hlt
    push Not at hlt
    have hn := not_dvd_implicitDeriv_of_primitive 1 hnc hp
    have ha0 : a ≠ 0 := by rintro rfl; simp at hlt
    obtain ⟨e, he⟩ := exists_valuation_eq_exp hp ha0
    rw [he, ← exp_zero, exp_lt_exp] at hlt
    obtain ⟨r, hr⟩ : ∃ r : ℕ, -e = (r : ℤ) + 1 := ⟨(-e - 1).toNat, by omega⟩
    rw [hr] at he
    have hd := valuation_deriv_of_pole hp (Polynomial.C 1) hn he
    rw [← ratFunc_deriv_eq_monomialDerivation] at hd
    have hX : valuationAt hp (-2 * RatFunc.X : RatFunc C) ≤ 1 := by
      rw [neg_two_X_eq]
      exact valuation_algebraMap_le_one hp _
    have hsmall : valuationAt hp (a * (-2 * RatFunc.X)) < valuationAt hp a′ := by
      rw [map_mul, hd, he]
      calc exp ((r : ℤ) + 1) * valuationAt hp (-2 * RatFunc.X : RatFunc C)
          ≤ exp ((r : ℤ) + 1) * 1 := by gcongr
        _ < exp ((r : ℤ) + 2) := by rw [mul_one, exp_lt_exp]; omega
    have h1 := congrArg (valuationAt hp) ha
    rw [Valuation.map_add_eq_of_lt_left _ hsmall, hd, map_one] at h1
    exact absurd (exp_eq_one.mp h1.symm) (by omega)
  -- 2. `a` is a polynomial `q`, and `q′ − 2x·q = 1` fails at degree `deg q + 1`
  have hq := eq_algebraMap_num_of_valuation_le_one hpole
  set q := a.num
  rw [hq, deriv_algebraMap_polynomial, neg_two_X_eq, ← map_mul, ← map_add,
    show (1 : RatFunc C) = φ 1 by simp] at ha
  have hpoly := IsFractionRing.injective C[X] (RatFunc C) ha
  have hq0 : q ≠ 0 := by
    rintro h0
    rw [h0, derivative_zero, zero_mul, add_zero] at hpoly
    exact one_ne_zero hpoly
  rw [← mul_assoc] at hpoly
  have hc := congrArg (fun r => r.coeff (q.natDegree + 1)) hpoly
  simp only [coeff_one, coeff_add, coeff_derivative, coeff_mul_X, coeff_mul_C] at hc
  rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < q.natDegree + 1 + 1), zero_mul,
    zero_add] at hc
  have hlc : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  simp only [Nat.add_one_ne_zero, ↓reduceIte] at hc
  exact hlc (by linear_combination hc / 2)

end Unsolvable

/-- **H6** (formal-spec §6.1 without `[IsAlgClosed C]`). Same-constants
meaning: no elementary extension of `E` with the constants of `E` contains
an antiderivative of `t`. For the plain meaning see H6c (Phase 2, T15). -/
theorem gaussian_not_elementary (C : Type u) [Field C] [CharZero C]
    [Differential C] [Fact (∀ c : C, c′ = 0)]
    {E : Type u} [Field E] [Differential E] [Algebra (RatFunc C) E]
    [DifferentialAlgebra (RatFunc C) E] (t : E)
    (ht : Transcendental (RatFunc C) t)
    (hgen : IntermediateField.adjoin (RatFunc C) {t} = ⊤)
    (hdt : t′ = algebraMap (RatFunc C) E (-2 * RatFunc.X) * t) :
    ¬ HasElementaryIntegral E t := by
  intro h
  have hg : (-RatFunc.X ^ 2 : RatFunc C)′ = -2 * RatFunc.X := by
    rw [Derivation.map_neg, Derivation.leibniz_pow, deriv_X]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  have ht' : t′ = algebraMap (RatFunc C) E (-RatFunc.X ^ 2 : RatFunc C)′ * t := by rw [hg, hdt]
  have hreg : IsRegular (RatFunc C) t := ⟨ht, noNewConstants_of_exponential t _ ht' ht (by
    rw [hg, neg_two_X_eq]
    exact not_isLogDerivRadical_algebraMap_polynomial (mul_ne_zero (by simp) X_ne_zero))⟩
  obtain ⟨a, ha⟩ := (hasElementaryIntegral_mul_exp_iff t _ 1 ht' hreg hgen).mp
    (by rwa [map_one, one_mul])
  rw [hg] at ha
  exact not_exists_deriv_add_mul_neg_two_X_eq_one ⟨a, ha⟩

/-- **H6′**, non-vacuity: H6 applied to the model. -/
theorem gaussian_not_elementary_model (C : Type u) [Field C] [CharZero C]
    [Differential C] [Fact (∀ c : C, c′ = 0)] :
    ¬ HasElementaryIntegral (MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X))
      (MonomialExt.t : MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X)) :=
  gaussian_not_elementary C _ (MonomialExt.transcendental_t _) (MonomialExt.adjoin_t _)
    (MonomialExt.deriv_t_of_eq_C_mul_X rfl)

/-- T12 (iv): the closed same-constants corollary at `C = AlgebraicClosure ℚ`,
with statement-level `letI` (no `Differential` instance is added). -/
theorem gaussian_not_elementary_algebraicClosure_sameConstants :
    letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    ¬ HasElementaryIntegral
      (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (Polynomial.C (-2 * RatFunc.X) * X))
      MonomialExt.t :=
  letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
  letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
  gaussian_not_elementary_model (AlgebraicClosure ℚ)

end Risch
