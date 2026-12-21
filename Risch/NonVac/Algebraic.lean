import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Derivation.MapCoeffs
import Risch.Lint.DroppedHyp

/-!
# ADR 0030: constants of an algebraic extension (a proved helper of L2)

Moved from the signed-off draft (ADR 0030 v2, Appendix A), from the spike `spike/non-vacuity`.
Used by L2: the radicals' splitting field adds no constant.
-/

namespace Risch.NonVac

open scoped Differential

section Helpers
open Polynomial

theorem constants_of_algebraic {C K M : Type*} [Field C] [IsAlgClosed C] [Field K] [Field M]
    [Differential K] [Differential M] [Algebra K M] [DifferentialAlgebra K M]
    [Algebra.IsAlgebraic K M] (ι : C →+* K) (hK : ∀ z : K, z′ = 0 → z ∈ ι.range)
    (z : M) (hz : z′ = 0) : z ∈ ((algebraMap K M).comp ι).range := by
  have hint : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  set m := minpoly K z with hm
  have hmon : m.Monic := minpoly.monic hint
  have hm0 : m ≠ 0 := hmon.ne_zero
  -- the coefficient polynomial of the derivative vanishes at `z`
  have h1 : aeval z (Differential.mapCoeffs m) = 0 := by
    have := Differential.deriv_aeval_eq (A := K) z m
    rw [minpoly.aeval, hz, mul_zero, add_zero, Derivation.map_zero] at this
    exact this.symm
  -- it has degree `< deg m`, so it is zero
  have h2 : Differential.mapCoeffs m = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero K z hne h1
    rw [← hm] at hle
    have hlt : (Differential.mapCoeffs m).degree < m.degree := by
      rw [Polynomial.degree_eq_natDegree hm0, Polynomial.degree_lt_iff_coeff_zero]
      intro n hn
      rw [Differential.coeff_mapCoeffs]
      rcases hn.lt_or_eq with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, Derivation.map_zero]
      · rw [← h, ← Polynomial.leadingCoeff, hmon.leadingCoeff, Derivation.map_one_eq_zero]
    exact absurd hle (not_le.mpr hlt)
  -- so `m` has constant coefficients: it lifts to `m₀ ∈ C[X]`
  have hlift : m ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    apply hK
    rw [← Differential.coeff_mapCoeffs, h2, Polynomial.coeff_zero]
  obtain ⟨m₀, hm₀⟩ := (Polynomial.mem_lifts m).mp hlift
  have hm₀0 : m₀ ≠ 0 := by
    rintro rfl; rw [Polynomial.map_zero] at hm₀; exact hm0 hm₀.symm
  -- `m₀` splits over `C`, and `z` is a root of its image
  apply (IsAlgClosed.splits m₀).mem_range_of_isRoot hm₀0
  rw [Polynomial.IsRoot, ← Polynomial.map_map, hm₀, Polynomial.eval_map_algebraMap]
  exact minpoly.aeval K z

end Helpers


end Risch.NonVac
