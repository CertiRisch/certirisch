import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing

open Polynomial

variable {K : Type*} [Field K]

noncomputable def testDeriv :
    @Derivation ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K)) :=
  @Derivation.mk ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K))
    (0 : RatFunc K →ₗ[ℤ] RatFunc K) rfl (by simp)
