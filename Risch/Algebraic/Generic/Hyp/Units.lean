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
import Risch.Algebraic.Generic.Hyp.ResInf

universe u

/-!
# Generic declarations from `Units`

The declarations of `Risch.Hyp.Units` (ADR 0011 S2: no zeros or poles at the explicit places ⇒ constant) that do not
depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the
generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.Hyp
open Risch Polynomial Laurent HahnSeries
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

lemma order_T_inv_pow (k : ℕ) : ((T⁻¹ : LaurentSeries C) ^ k).order = -(k : ℤ) := by
  rw [T_inv_pow_eq, HahnSeries.order_single one_ne_zero]

lemma order_T : (T : LaurentSeries C).order = 1 := by
  rw [T, HahnSeries.order_single one_ne_zero]

lemma order_kap_eq_zero {q : C[X]} (hq : q.coeff 0 ≠ 0) : (kap q).order = 0 := by
  rw [kap_eq]; apply order_ofPowerSeries_eq_zero; rwa [ofPS_coe_constantCoeff]

lemma order_kap_pos {q : C[X]} (hq0 : q ≠ 0) (hq : q.coeff 0 = 0) : 1 ≤ (kap q).order := by
  obtain ⟨r, rfl⟩ : X ∣ q := X_dvd_iff.mpr hq
  have hr : r ≠ 0 := by rintro rfl; simp at hq0
  rw [map_mul, kap, aeval_X, ← kap, HahnSeries.order_mul T_ne_zero (kap_ne_zero hr), order_T]
  have := order_ofPowerSeries_nonneg (C := C) (r : PowerSeries C)
  rw [← kap_eq] at this
  omega

lemma order_inv {f : LaurentSeries C} (hf : f ≠ 0) : (f⁻¹).order = -f.order := by
  have h := HahnSeries.order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at h
  omega

lemma order_div {f g : LaurentSeries C} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f / g).order = f.order - g.order := by
  rw [div_eq_mul_inv, HahnSeries.order_mul hf (inv_ne_zero hg), order_inv hg]; ring

lemma expand_shift_poly (α : C) (q : C[X]) :
    expand _ (isTransc_shift α) (algebraMap C[X] (RatFunc C) q) = kap (taylor α q) := by
  rw [expand_algebraMap, aeval_shift]

/-- A rational function with no pole at any `x = α` and at `∞` is a constant. -/
lemma ratFunc_const (a : RatFunc C)
    (hfin : ∀ α : C, a ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) a).order)
    (hinf : a ≠ 0 → 0 ≤ (expand T⁻¹ isTransc_inv a).order) : ∃ c, a = RatFunc.C c := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero]⟩
  set n := a.num
  set d := a.denom
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero a
  have hn0 : n ≠ 0 := RatFunc.num_ne_zero ha
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom a
  have hae : a = algebraMap C[X] (RatFunc C) n / algebraMap C[X] (RatFunc C) d :=
    (RatFunc.num_div_denom a).symm
  -- no finite poles: `d` has no root
  have hd : d.natDegree = 0 := by
    by_contra hdeg
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root d (by
      rw [Polynomial.degree_eq_natDegree hd0]; exact_mod_cast hdeg)
    have hnα : n.eval α ≠ 0 := by
      intro h0
      have h1 : X - Polynomial.C α ∣ n := dvd_iff_isRoot.mpr h0
      have h2 : X - Polynomial.C α ∣ d := dvd_iff_isRoot.mpr hα
      exact not_isUnit_X_sub_C α (hcop.isUnit_of_dvd' h1 h2)
    have h := hfin α ha
    rw [hae, map_div₀, expand_shift_poly, expand_shift_poly] at h
    have htd : taylor α d ≠ 0 := fun h0 => hd0 (taylor_injective α (by rw [h0, map_zero]))
    have hkn := order_kap_eq_zero (q := taylor α n) (by rwa [taylor_coeff_zero])
    have hkd := order_kap_pos htd (by rw [taylor_coeff_zero]; exact hα)
    rw [order_div (kap_ne_zero fun h0 => hn0 (taylor_injective α (by rw [h0, map_zero])))
      (kap_ne_zero htd), hkn] at h
    omega
  have hd1 : d = 1 := (RatFunc.monic_denom a).natDegree_eq_zero.mp hd
  rw [hd1, map_one, div_one] at hae
  -- no pole at `∞`: `n` is a constant
  have hn : n.natDegree = 0 := by
    by_contra hdeg
    have h := hinf ha
    rw [hae, expand_algebraMap, aeval_inv, HahnSeries.order_mul (kap_ne_zero ?_)
      (pow_ne_zero _ (inv_ne_zero T_ne_zero)), order_T_inv_pow, order_kap_eq_zero] at h
    · omega
    · rw [coeff_zero_reverse, ne_eq, Polynomial.leadingCoeff_eq_zero]; exact hn0
    · intro h0
      have := coeff_zero_reverse n
      rw [h0, Polynomial.coeff_zero, eq_comm, Polynomial.leadingCoeff_eq_zero] at this
      exact hn0 this
  refine ⟨n.coeff 0, ?_⟩
  rw [hae, Polynomial.eq_C_of_natDegree_eq_zero hn, RatFunc.algebraMap_C]
  simp

end Risch.Hyp
