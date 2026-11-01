import Risch

/-!
# S23 sanity tests: normal, special, simple, reduced (ADR 0005, P4)

Over `k = ℚ(x)` with `D = d/dx`, for the monomials `log x` (`Dt = 1/x`), `exp x`
(`Dt = t`) and `tan x` (`Dt = 1 + t²`). Negative controls: `t²` is not normal for
`log x`; `t` is not special for `log x`; `t` is not normal and `t + 1` is not special
for `exp x`; `1/t` is not simple for `exp x`; `1/t²` is neither simple nor reduced for
`log x` (so the Hermite spec is not met by `(0, f, 0)` or `(0, 0, f)`).
-/

namespace Risch.MonomialHermiteTest

open Risch Polynomial
open scoped Differential Risch

abbrev k := RatFunc ℚ
noncomputable def x : k := RatFunc.X

-- log x: `Dt = 1/x`: `t` is normal; `t²` is not
example : IsNormalPoly (C (1 / x)) (X : k[X]) := by
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  refine ⟨0, C x, ?_⟩
  rw [Differential.implicitDeriv_X, zero_mul, zero_add, ← C_mul, mul_one_div_cancel hx, C_1]

example : ¬ IsNormalPoly (C (1 / x)) (X ^ 2 : k[X]) := by
  intro h
  have hd1 : (X : k[X]) ∣ X ^ 2 := dvd_pow_self X two_ne_zero
  have hd2 : (X : k[X]) ∣ Differential.implicitDeriv (C (1 / x)) (X ^ 2) := by
    rw [Derivation.leibniz_pow, Differential.implicitDeriv_X, nsmul_eq_mul, smul_eq_mul, pow_one]
    exact ⟨(2 : ℕ) * C (1 / x), by ring⟩
  exact not_isUnit_X (h.isUnit_of_dvd' hd1 hd2)

-- exp x: `Dt = t`: `t` is special, not normal
example : IsSpecialPoly (C 1 * X) (X : k[X]) := by
  simp [IsSpecialPoly]

example : ¬ IsNormalPoly (C 1 * X) (X : k[X]) := by
  intro h
  exact not_isUnit_X (h.isUnit_of_dvd' dvd_rfl (by simp))

-- tan x: `Dt = 1 + t²`: `t² + 1` is special
example : IsSpecialPoly (1 + X ^ 2) (X ^ 2 + 1 : k[X]) := by
  refine ⟨2 * X, ?_⟩
  simp only [map_add, Derivation.leibniz_pow, Differential.implicitDeriv_X, smul_eq_mul]
  rw [show (1 : k[X]) = C 1 from C_1.symm, Differential.implicitDeriv_C, Derivation.map_one_eq_zero]
  simp; ring

-- polynomials are simple and reduced; `1/t` is simple for log, reduced and not simple for exp
example (η p : k[X]) : IsSimpleElt η (algebraMap _ _ p) ∧ IsReducedElt η (algebraMap _ _ p) := by
  simp [IsSimpleElt, IsReducedElt, IsNormalPoly, IsSpecialPoly, RatFunc.denom_algebraMap,
    isCoprime_one_left]

theorem denom_inv_X : (RatFunc.X⁻¹ : RatFunc k).denom = X := by
  rw [← one_div, ← RatFunc.algebraMap_X, ← map_one (algebraMap k[X] (RatFunc k)),
    RatFunc.denom_div _ X_ne_zero]
  simp

example : IsSimpleElt (C (1 / x)) (RatFunc.X⁻¹ : RatFunc k) := by
  rw [IsSimpleElt, denom_inv_X]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  refine ⟨0, C x, ?_⟩
  rw [Differential.implicitDeriv_X, zero_mul, zero_add, ← C_mul, mul_one_div_cancel hx, C_1]

example : IsReducedElt (C 1 * X) (RatFunc.X⁻¹ : RatFunc k) ∧
    ¬ IsSimpleElt (C 1 * X) (RatFunc.X⁻¹ : RatFunc k) := by
  rw [IsReducedElt, IsSimpleElt, denom_inv_X]
  exact ⟨by simp [IsSpecialPoly], fun h => not_isUnit_X (h.isUnit_of_dvd' dvd_rfl (by simp))⟩





theorem denom_inv_X_sq : ((RatFunc.X ^ 2)⁻¹ : RatFunc k).denom = X ^ 2 := by
  rw [← one_div, ← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap k[X] (RatFunc k)),
    RatFunc.denom_div _ (pow_ne_zero 2 X_ne_zero)]
  simp

/-- Non-vacuity of the Hermite spec: `1/t²` in `log x` is neither simple nor reduced. -/
example : ¬ IsSimpleElt (C (1 / x)) ((RatFunc.X ^ 2)⁻¹ : RatFunc k) ∧
    ¬ IsReducedElt (C (1 / x)) ((RatFunc.X ^ 2)⁻¹ : RatFunc k) := by
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hD : Differential.implicitDeriv (C (1 / x)) (X ^ 2 : k[X]) = C (2 / x) * X := by
    rw [Derivation.leibniz_pow, Differential.implicitDeriv_X, nsmul_eq_mul, smul_eq_mul, pow_one]
    rw [show (2 / x : k) = 2 * (1 / x) by ring, C_mul]; simp only [one_div, map_ofNat]; ring
  rw [IsSimpleElt, IsReducedElt, denom_inv_X_sq, IsNormalPoly, IsSpecialPoly, hD]
  refine ⟨fun h => not_isUnit_X (h.isUnit_of_dvd' (dvd_pow_self X two_ne_zero)
    (dvd_mul_left _ _)), fun h => ?_⟩
  have := natDegree_le_of_dvd h (mul_ne_zero (C_ne_zero.mpr (by simp [hx])) X_ne_zero)
  rw [natDegree_C_mul_X _ (by simp [hx])] at this
  simp at this


/-- Negative control (lead, 2026-11-01): `t` is not special for `log x`. -/
example : ¬ IsSpecialPoly (C (1 / x)) (X : k[X]) := by
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  rw [IsSpecialPoly, Differential.implicitDeriv_X, X_dvd_iff, coeff_C_zero]
  exact one_div_ne_zero hx

/-- Negative control (lead, 2026-11-01): `t + 1` is not special for `exp x`. -/
example : ¬ IsSpecialPoly (C 1 * X) (X + 1 : k[X]) := by
  rw [IsSpecialPoly, map_add, Differential.implicitDeriv_X,
    show (1 : k[X]) = C 1 from C_1.symm, Differential.implicitDeriv_C,
    Derivation.map_one_eq_zero, map_zero, add_zero, C_1, one_mul,
    show (X + 1 : k[X]) = X - C (-1) by simp, dvd_iff_isRoot]
  simp

end Risch.MonomialHermiteTest
