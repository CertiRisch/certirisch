import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.DifferentialAlgebra.Elementary
import Risch.Lint.DroppedHyp
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver
import Risch.Algebraic.Generic.Hyp.Field
import Risch.Algebraic.Generic.Hyp.Laurent

universe u

/-!
# Generic declarations from `Places`

The declarations of `Risch.Hyp.Places` (ADR 0011 S2: places and residues) that do not depend on ℚ: no ℚ in their
types, and nothing ℚ-located among the declarations they use. They live here so that the generic layer (layer 2c)
can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.Hyp
open Risch Polynomial Laurent LaurentSeries HahnSeries
open scoped Differential
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]

/-- `s` is transcendental over `C`: no nonzero polynomial vanishes at it. -/
def IsTransc (s : C⸨X⸩) : Prop := ∀ p : C[X], p ≠ 0 → Polynomial.aeval s p ≠ 0

/-- The expansion `C(X) → C((t))`, `X ↦ s`. -/
noncomputable def expand (s : C⸨X⸩) (hs : IsTransc s) : RatFunc C →+* C⸨X⸩ :=
  RatFunc.liftRingHom (Polynomial.aeval s).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    exact hs p hp

lemma expand_algebraMap (s : C⸨X⸩) (hs : IsTransc s) (p : C[X]) :
    expand s hs (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval s p := by
  rw [expand, ← div_one (algebraMap C[X] (RatFunc C) p), ← map_one (algebraMap C[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

lemma expand_X (s : C⸨X⸩) (hs : IsTransc s) : expand s hs RatFunc.X = s := by
  rw [← RatFunc.algebraMap_X, expand_algebraMap, aeval_X]

lemma expand_C (s : C⸨X⸩) (hs : IsTransc s) (c : C) :
    expand s hs (RatFunc.C c) = algebraMap C C⸨X⸩ c := by
  rw [← RatFunc.algebraMap_C, expand_algebraMap, aeval_C]

lemma ld_C (c : C) : ld (algebraMap C C⸨X⸩ c) = 0 := by
  have e : algebraMap C C⸨X⸩ c = HahnSeries.ofPowerSeries ℤ C (PowerSeries.C c) := by
    rw [HahnSeries.algebraMap_apply']; rfl
  rw [e, ld, derivative_coe, PowerSeries.derivative_C, map_zero]

/-- The expansion is compatible with the derivations: `(Φ g)_t = Φ(g′)·s_t`. -/
lemma ld_expand (s : C⸨X⸩) (hs : IsTransc s) (g : RatFunc C) :
    ld (expand s hs g) = expand s hs (ratDeriv g) * ld s := by
  rw [ratFunc_deriv_eq (expand s hs) ld ld_add (fun a b => ld_mul a b)
    (fun c => by rw [expand_C, ld_C]), expand_X]

end Risch.Hyp
