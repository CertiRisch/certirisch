import Mathlib.FieldTheory.RatFunc.IntermediateField
import Risch.Certificate.Checker
import Risch.DifferentialAlgebra.Elementary
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver

universe u

/-!
# Generic declarations from `Field`

The declarations of `Risch.Hyp.Field` (ADR 0011 S2: the field of a realization) that do not depend on ℚ: no ℚ in
their types, and nothing ℚ-located among the declarations they use. They live here so that the generic layer (layer
2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.Hyp
open Risch Risch.Run Polynomial
open scoped Differential
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]

/-- A derivation along a ring hom out of `C(X)` that kills the constants is fixed by its value on
`X`. -/
lemma ratFunc_deriv_eq {M : Type*} [Field M] (f : RatFunc C →+* M) (D : M → M)
    (hadd : ∀ a b, D (a + b) = D a + D b) (hmul : ∀ a b, D (a * b) = a * D b + b * D a)
    (hC : ∀ c, D (f (RatFunc.C c)) = 0) (g : RatFunc C) :
    D (f g) = f (ratDeriv g) * D (f RatFunc.X) := by
  have hS : IntermediateField.adjoin C ({RatFunc.X} : Set (RatFunc C)) = ⊤ := RatFunc.adjoin_X
  have h := deriv_eq_of_adjoin (F := C) hS f (fun g => D (f g))
    (fun g => f (ratDeriv g) * D (f RatFunc.X))
    (fun a b => by rw [map_add, hadd]) (fun a b => by rw [map_mul, hmul])
    (fun a b => by rw [ratDeriv_add, map_add, add_mul])
    (fun a b => by rw [ratDeriv_mul, map_add, map_mul, map_mul]; ring)
    (fun c => by rw [RatFunc.algebraMap_eq_C, hC])
    (fun c => by
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratDeriv_algebraMap, derivative_C,
        map_zero, map_zero, zero_mul])
    (fun s hs => by
      rw [Set.mem_singleton_iff.mp hs, ← RatFunc.algebraMap_X, ratDeriv_algebraMap,
        derivative_X, map_one, map_one, one_mul])
  exact congrFun h g

end Risch.Hyp
