import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.Lint.DroppedHyp
import Risch.Monomial.Converse
import Risch.Rational.Hermite
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.RothsteinTrager
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.MapDeriv
import Risch.Tower.Model
import Risch.Tower.ModelOver
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness

universe u

/-!
# Generic declarations from `Exists`

The declarations of `Risch.G0K.Exists` (ADR 0012, stage S3: K2, realizations exist for every embedding (signed off
as at `5a759ea`)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they
use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.G0K
open Risch Polynomial
open scoped Differential Risch
section Model

/-- `d/dX` is `monomialDerivation 1` over constants with the zero derivation. -/
lemma ratDeriv_eq_monomialDeriv {F : Type*} [Field F] (f : RatFunc F) :
    letI : Differential F := ⟨0⟩
    ratDeriv f = monomialDeriv 1 f := by
  let _ : Differential F := ⟨0⟩
  have : Fact (∀ c : F, c′ = 0) := ⟨fun _ => rfl⟩
  rw [← monomialDerivation_apply, monomialDerivation_one]
  rfl

end Model
end Risch.G0K

set_option linter.unusedSectionVars false
namespace Risch.G0K
open Risch Polynomial
open scoped Differential Risch
section Model
variable (C : Type u) [Field C] [CharZero C]

/-- The constants of `C(s)` with `d/ds` are `C`. -/
lemma ratFunc_constants (y : RatFunc C) (hy : ratDeriv y = 0) : ∃ c, RatFunc.C c = y := by
  let _ : Differential C := ⟨0⟩
  obtain ⟨c, hc⟩ := MO_constants C Tower.base IsRegularTower.base (show MO C 0 from y) (by
    change monomialDerivation (1 : RatFunc C) y = 0
    rw [monomialDerivation_apply, ← ratDeriv_eq_monomialDeriv]
    exact hy)
  exact ⟨c, hc⟩

end Model
end Risch.G0K
