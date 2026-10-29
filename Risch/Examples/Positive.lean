import Risch.Certificate.Checker

/-!
# Headline examples: verified antiderivatives in `ℚ(x)`

Headline theorems (statements signed off by the human, 2026-10-29). Three
`integral` answers restated as plain `RatFunc ℚ` identities, with the
scoped derivations (`0` on `ℚ`, `d/dx` on `ℚ(x)`). Each certificate is
checked by `decide +kernel` and turned into the identity by
`checkIntegral_sound`; `simp` only translates `Poly`/`RatFn` notation into
`RatFunc`. Each identity says `f = v′ + Σ cᵢ·Gᵢ′/Gᵢ`, i.e.
`∫ f = v + Σ cᵢ log Gᵢ`; it is not `HasElementaryIntegral` (Phase 2).

* `∫ 2x/(x² − 2) = log(x² − 2)`;
* corpus `B-2.1.3`: `∫ 1/(x³ + x) = log x − ½ log(x² + 1)`;
* corpus `B-2.5.2`: `∫ 36/(x⁵ − 2x⁴ − 2x³ + 4x² + x − 2)
  = (12x + 6)/(x² − 1) + 4 log(x − 2) − 4 log(x + 1)`.

Sources, checked against the page images of Bronstein, *Symbolic
Integration I*, 2nd ed. (2026-10-29):
* `B-2.1.3`: this answer is (2.2), p.37 (Example 2.1.1, same integrand).
  Example 2.1.3, p.38, which the corpus cites, integrates the same `f` over
  `ℚ(√−1)` and refers back to (2.2).
* `B-2.5.2`: Example 2.5.2, p.53, (2.9): `(12x + 6)/(x² − 1) +
  Σ_{α² − 16 = 0} α log(x − 1/2 − 3α/8)`; the roots `α = ±4` give
  `4 log(x − 2) − 4 log(x + 1)`.

Negative controls: a wrong coefficient, a wrong rational part, and a missing
logarithm are rejected by the checker.
-/

namespace Risch.RationalExamples

open scoped Differential Risch
open CompPoly.CPolynomial (C X toPoly_mul toPoly_add toPoly_sub toPoly_pow C_toPoly X_toPoly
  toPoly_one toPoly_zero)

local notation "x" => (RatFunc.X : RatFunc ℚ)

/-! ## `∫ 2x/(x² − 2) = log(x² − 2)` -/

def f₁ : RatFn ℚ := ⟨C 2 * X, X ^ 2 - C 2, by decide +kernel⟩
def c₁ : IntegralCert ℚ := ⟨⟨0, 1, by decide +kernel⟩, [(1, X ^ 2 - C 2)]⟩

theorem integral_two_x_div : 2 * x / (x ^ 2 - 2) = Differential.logDeriv (x ^ 2 - 2) := by
  obtain ⟨h, -⟩ := checkIntegral_sound (f := f₁) (c := c₁) (by decide +kernel)
  simpa [f₁, c₁, RatFn.toRatFunc_def, toPoly_mul, toPoly_sub, toPoly_pow, C_toPoly, X_toPoly,
    toPoly_zero, toPoly_one] using h

/-- Negative control: `2 log(x² − 2)` is rejected. -/
example : checkIntegral f₁ ⟨⟨0, 1, by decide +kernel⟩, [(2, X ^ 2 - C 2)]⟩ = false := by
  decide +kernel

/-! ## `B-2.1.3`: `∫ 1/(x³ + x) = log x − ½ log(x² + 1)` -/

def f₂ : RatFn ℚ := ⟨1, X ^ 3 + X, by decide +kernel⟩
def c₂ : IntegralCert ℚ := ⟨⟨0, 1, by decide +kernel⟩, [(1, X), (-1 / 2, X ^ 2 + 1)]⟩

theorem integral_B_2_1_3 :
    1 / (x ^ 3 + x) = Differential.logDeriv x - 1 / 2 * Differential.logDeriv (x ^ 2 + 1) := by
  obtain ⟨h, -⟩ := checkIntegral_sound (f := f₂) (c := c₂) (by decide +kernel)
  simp [f₂, c₂, RatFn.toRatFunc_def, toPoly_add, toPoly_pow, X_toPoly, toPoly_one,
    toPoly_zero] at h
  rw [one_div, h]; ring

/-- Negative control: dropping `−½ log(x² + 1)` is rejected. -/
example : checkIntegral f₂ ⟨⟨0, 1, by decide +kernel⟩, [(1, X)]⟩ = false := by
  decide +kernel

/-! ## `B-2.5.2`: a rational part and two logarithms -/

def f₃ : RatFn ℚ :=
  ⟨C 36, X ^ 5 - C 2 * X ^ 4 - C 2 * X ^ 3 + C 4 * X ^ 2 + X - C 2, by decide +kernel⟩
def c₃ : IntegralCert ℚ :=
  ⟨⟨C 12 * X + C 6, X ^ 2 - 1, by decide +kernel⟩, [(4, X - C 2), (-4, X + 1)]⟩

theorem integral_B_2_5_2 :
    36 / (x ^ 5 - 2 * x ^ 4 - 2 * x ^ 3 + 4 * x ^ 2 + x - 2) =
      ((12 * x + 6) / (x ^ 2 - 1))′ + 4 * Differential.logDeriv (x - 2) -
        4 * Differential.logDeriv (x + 1) := by
  obtain ⟨h, -⟩ := checkIntegral_sound (f := f₃) (c := c₃) (by decide +kernel)
  simp [f₃, c₃, RatFn.toRatFunc_def, toPoly_mul, toPoly_add, toPoly_sub, toPoly_pow, C_toPoly,
    X_toPoly, toPoly_one] at h
  rw [h]; ring

/-- Negative control: the rational part with the wrong sign is rejected. -/
example : checkIntegral f₃
    ⟨⟨-(C 12 * X + C 6), X ^ 2 - 1, by decide +kernel⟩, [(4, X - C 2), (-4, X + 1)]⟩ = false := by
  decide +kernel

end Risch.RationalExamples
