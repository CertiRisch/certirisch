import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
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
import Risch.Algebraic.Generic.Hyp.Explicit
import Risch.Algebraic.Generic.Hyp.Places
import Risch.Algebraic.Generic.Hyp.Units

universe u

/-!
# Generic declarations from `Bound`

The declarations of `Risch.Hyp.Bound` (ADR 0011 S3: H6, the pole and degree bound) that do not depend on ℚ: no ℚ in
their types, and nothing ℚ-located among the declarations they use. They live here so that the generic layer (layer
2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.Hyp
open Risch Polynomial Laurent HahnSeries
open scoped Differential
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

lemma order_expand_shift_poly_nonneg (α : C) {q : C[X]} :
    expand _ (isTransc_shift α) (algebraMap C[X] (RatFunc C) q) = 0 ∨
      0 ≤ (expand _ (isTransc_shift α) (algebraMap C[X] (RatFunc C) q)).order := by
  right
  rw [expand_shift_poly, kap_eq]
  exact order_ofPowerSeries_nonneg _

/-- A rational function with no pole at any `x = α` is a polynomial. -/
lemma poly_of_no_finite_poles (b : RatFunc C)
    (h : ∀ α : C, b ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) b).order) :
    ∃ q : C[X], b = algebraMap C[X] (RatFunc C) q := by
  by_cases hb : b = 0
  · exact ⟨0, by rw [hb, map_zero]⟩
  set n := b.num
  set d := b.denom
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero b
  have hn0 : n ≠ 0 := RatFunc.num_ne_zero hb
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom b
  have hbe : b = algebraMap C[X] (RatFunc C) n / algebraMap C[X] (RatFunc C) d :=
    (RatFunc.num_div_denom b).symm
  have hd : d.natDegree = 0 := by
    by_contra hdeg
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root d (by
      rw [Polynomial.degree_eq_natDegree hd0]; exact_mod_cast hdeg)
    have hnα : n.eval α ≠ 0 := by
      intro h0
      exact not_isUnit_X_sub_C α (hcop.isUnit_of_dvd' (dvd_iff_isRoot.mpr h0)
        (dvd_iff_isRoot.mpr hα))
    have h1 := h α hb
    rw [hbe, map_div₀, expand_shift_poly, expand_shift_poly] at h1
    have htd : taylor α d ≠ 0 := fun h0 => hd0 (taylor_injective α (by rw [h0, map_zero]))
    have hkn := order_kap_eq_zero (q := taylor α n) (by rwa [taylor_coeff_zero])
    have hkd := order_kap_pos htd (by rw [taylor_coeff_zero]; exact hα)
    rw [order_div (kap_ne_zero fun h0 => hn0 (taylor_injective α (by rw [h0, map_zero])))
      (kap_ne_zero htd), hkn] at h1
    omega
  have hd1 : d = 1 := (RatFunc.monic_denom b).natDegree_eq_zero.mp hd
  exact ⟨n, by rw [hbe, hd1, map_one, div_one]⟩

end Risch.Hyp
