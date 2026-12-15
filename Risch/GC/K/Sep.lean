import Risch.GC.K.Infinity
import Risch.GC.K.MaximalRed

/-!
# ADR 0065 C5c-1 (D-C5c-1): separability of `FF C` over `K(x)` as the hypothesis of GC/K

GC/K's Dedekind instances (`instDedekindOC`, and the same for `C.atInf`) need `FF C` separable over `RatFunc K`.
Before C5c-1 they took `[CharZero K]`. They now take Mathlib's `Algebra.IsSeparable (RatFunc K) (FF C)`, which:
* holds in characteristic 0 (`sep_of_charZero`, an instance, so every call site over `ℚ` and the `Kᵢ` is unchanged);
* transfers to the curve at infinity through `x ↦ 1/x` (`sep_atInf`, an instance);
* holds for any curve whose `checkMax` passes, in any characteristic (L0, `isSeparable_of_checkMax`, ADR §19.3).
-/

namespace Risch.GC.K

open Polynomial

variable {K : Type} [Field K] [DecidableEq K]

/-- In characteristic 0 every `FF C` is separable over `K(x)` (`RatFunc K` is perfect). -/
instance sep_of_charZero [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)] :
    Algebra.IsSeparable (RatFunc K) (FF C) :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- Separability passes to the curve at infinity, through `x ↦ 1/x` on `K(x)` and S5's isomorphism. -/
instance sep_atInf (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] : Algebra.IsSeparable (RatFunc K) (FF C.atInf) := by
  obtain ⟨φ, hx, -, hc⟩ := atInf_equiv_any C
  refine Algebra.IsSeparable.of_equiv_equiv (sigE (K := K)) φ ?_
  refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K)) ?_
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [RingHom.comp_apply, RingHom.coe_coe, sigE_coe]
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply,
      sigK_const, ← IsScalarTower.algebraMap_apply]
    exact (hc a).symm
  · simp only [RingHom.comp_apply, RingHom.coe_coe, sigE_coe]
    rw [RatFunc.algebraMap_X, sigK_X, map_inv₀, ← xF, ← xF, hx]

end Risch.GC.K
