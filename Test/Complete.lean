import Risch.Rational.Complete

/-!
# `integrateRational_integral_iff` on concrete inputs

The integrator's answer, evaluated in the kernel, decides whether
`logResultant f` splits over `ℚ`:

* `2x/(x² − 2)`: `integral`, so the resultant splits;
* negative control, `1/(x² − 2)`: not `integral`, so the resultant does not
  split (it is `1 − 8z²`, `Test/LogResultant.lean`).
-/

namespace Risch.CompleteTest

open CompPoly CPolynomial
open scoped Differential Risch

def isIntegral : RationalIntegral → Bool
  | .integral _ => true
  | _ => false

lemma exists_of_isIntegral {r : RationalIntegral} (h : isIntegral r = true) :
    ∃ c, r = .integral c := by
  cases r <;> simp_all [isIntegral]

/-- `2x/(x² − 2)`. -/
def f₁ : RatFn ℚ := ⟨C 2 * X, X ^ 2 - C 2, by decide +kernel⟩
/-- `1/(x² − 2)`. -/
def f₂ : RatFn ℚ := ⟨1, X ^ 2 - C 2, by decide +kernel⟩

example : (logResultant f₁.toRatFunc).Splits :=
  (integrateRational_integral_iff f₁).mp
    (exists_of_isIntegral (by decide +kernel : isIntegral (integrateRational f₁) = true))

/-- Negative control. -/
example : ¬ (logResultant f₂.toRatFunc).Splits := by
  rw [← integrateRational_integral_iff]
  rintro ⟨c, hc⟩
  have : isIntegral (integrateRational f₂) = false := by decide +kernel
  rw [hc] at this
  exact Bool.false_ne_true this.symm

end Risch.CompleteTest
