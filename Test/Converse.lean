import Risch.Monomial.Converse
import Risch.Rational.Hermite

/-!
# T13 controls (ADR 0004): H8, the converse of Liouville

* positive: `1/x` over `ℚ(x)` (a log that must be adjoined, since `1/x` is
  not a derivative in `ℚ(x)`); `2/x + 1/x − 3x²`, where the extension can
  skip the second logarithm;
* H4 + H8: `HasElementaryIntegral F f` iff `f` has a Liouville form;
* negative: `1` over `ℚ` has no Liouville form, so H8 cannot give
  `HasElementaryIntegral ℚ 1` (H8 is not vacuously applicable).
-/

namespace Risch.Converse.Test

open Polynomial
open scoped Differential Risch

local notation "F" => RatFunc ℚ

example : HasElementaryIntegral F RatFunc.X⁻¹ :=
  hasElementaryIntegral_of_liouville ⟨Unit, inferInstance, fun _ => 1, fun _ => by simp,
    fun _ => RatFunc.X, 0, by simp [Differential.logDeriv, deriv_X]⟩

/-- `2/x + 1/x − 3x² = 2·(x)′/x + 1·(x)′/x + (−x³)′`. -/
example : HasElementaryIntegral F (2 * RatFunc.X⁻¹ + RatFunc.X⁻¹ - 3 * RatFunc.X ^ 2) := by
  refine hasElementaryIntegral_of_liouville ⟨Bool, inferInstance, fun b => if b then 2 else 1,
    fun b => by
      cases b
      · simp
      · show (2 : F)′ = 0
        rw [show (2 : F) = ((2 : ℕ) : F) by norm_num, Derivation.map_natCast],
    fun _ => RatFunc.X, -RatFunc.X ^ 3, ?_⟩
  simp only [Differential.logDeriv, deriv_X, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false, Derivation.map_neg, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
  ring

/-- H4 and H8 together: the Liouville form characterizes elementary integrability. -/
example {K : Type} [Field K] [CharZero K] [Differential K] (f : K) :
    HasElementaryIntegral K f ↔
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → K) (_ : ∀ i, (c i)′ = 0) (u : ι → K) (v : K),
        f = ∑ i, c i * Differential.logDeriv (u i) + v′ :=
  elementary_iff_liouville_form

/-- Negative control: `1` over `ℚ` has no Liouville form, so H8's hypothesis
is not always satisfiable. -/
example : ¬ ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℚ) (_ : ∀ i, (c i)′ = 0) (u : ι → ℚ) (v : ℚ),
    (1 : ℚ) = ∑ i, c i * Differential.logDeriv (u i) + v′ := by
  rintro ⟨ι, _, c, -, u, v, h⟩
  simp [Differential.logDeriv, rat_deriv_eq_zero] at h

end Risch.Converse.Test
