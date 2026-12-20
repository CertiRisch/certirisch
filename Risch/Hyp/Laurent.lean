import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Risch.Lint.DroppedHyp

/-!
# ADR 0011 S2: Laurent-series calculus over a field

The local expansions of stage 2a land in `LaurentSeries C` (decision 6). This file gives what H5's
residue argument needs there, for a field `C` of characteristic 0:
- `LaurentSeries.derivative` is a derivation (`lderiv`, Leibniz);
- the residue `res f = f.coeff (-1)` kills derivatives: `res (f′) = 0`;
- the residue of a logarithmic derivative is the order: `res (f′/f) = ord f`.
-/

namespace Risch.Hyp.Laurent

open LaurentSeries HahnSeries PowerSeries

variable {C : Type*} [Field C]

/-- The coefficient formula: `(f′)ₙ = (n + 1)·f_{n+1}`. -/
lemma coeff_derivative (f : C⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative C f).coeff n = ((n + 1 : ℤ) : C) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right,
    zsmul_eq_mul]

/-- Leibniz for a monomial times any series. -/
lemma derivative_single_mul (k : ℤ) (h : C⸨X⸩) :
    LaurentSeries.derivative C (single k 1 * h) =
      single (k - 1) (k : C) * h + single k 1 * LaurentSeries.derivative C h := by
  ext n
  rw [coeff_derivative, HahnSeries.coeff_add, coeff_single_mul, coeff_single_mul,
    coeff_single_mul, coeff_derivative]
  have e1 : n + 1 - k = n - (k - 1) := by ring
  have e2 : n - k + 1 = n - (k - 1) := by ring
  rw [e1, e2]
  push_cast
  ring

/-- The derivative of a power series as a Laurent series. -/
lemma derivative_coe (F : C⟦X⟧) :
    LaurentSeries.derivative C (F : C⸨X⸩) = ((PowerSeries.derivative (R := C) F : C⟦X⟧) : C⸨X⸩) := by
  ext n
  rw [coeff_derivative, coeff_coe, coeff_coe]
  rcases lt_or_ge n 0 with hn | hn
  · rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
    · simp [hn, show n + 1 < 0 by omega]
    · simp [hn, h1]
  · rw [if_neg (show ¬ n + 1 < 0 by omega), if_neg (show ¬ n < 0 by omega),
      PowerSeries.coeff_derivative]
    have : (n + 1).natAbs = n.natAbs + 1 := by omega
    rw [this]
    have hn' : ((n + 1 : ℤ) : C) = (n.natAbs : C) + 1 := by
      have : (n + 1 : ℤ) = ((n.natAbs + 1 : ℕ) : ℤ) := by omega
      rw [this, Int.cast_natCast, Nat.cast_succ]
    rw [hn']; ring

lemma single_pred_eq (k : ℤ) :
    (single (k - 1) (k : C) : C⸨X⸩) = HahnSeries.C (k : C) * single k 1 * single (-1) 1 := by
  rw [HahnSeries.C_apply, single_mul_single, single_mul_single, zero_add, mul_one, mul_one,
    ← sub_eq_add_neg]

/-- **Leibniz** for the Laurent-series derivative. -/
lemma derivative_mul (f g : C⸨X⸩) :
    LaurentSeries.derivative C (f * g) =
      f * LaurentSeries.derivative C g + g * LaurentSeries.derivative C f := by
  rw [← single_order_mul_powerSeriesPart f, ← single_order_mul_powerSeriesPart g]
  set F := f.powerSeriesPart
  set G := g.powerSeriesPart
  have hs : (single (f.order + g.order) (1 : C) : C⸨X⸩) = single f.order 1 * single g.order 1 := by
    rw [single_mul_single, one_mul]
  rw [show (single f.order (1 : C) : C⸨X⸩) * (F : C⸨X⸩) * (single g.order 1 * (G : C⸨X⸩)) =
      single (f.order + g.order) 1 * ((F * G : C⟦X⟧) : C⸨X⸩) by rw [map_mul, hs]; ring]
  rw [derivative_single_mul, derivative_single_mul, derivative_single_mul, derivative_coe,
    derivative_coe, derivative_coe, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    single_pred_eq, single_pred_eq, single_pred_eq, Int.cast_add, map_add, hs]
  simp only [map_add, map_mul]
  ring

/-- Notation-free name for the derivative. -/
noncomputable abbrev ld (f : C⸨X⸩) : C⸨X⸩ := LaurentSeries.derivative C f

lemma ld_mul (f g : C⸨X⸩) : ld (f * g) = f * ld g + g * ld f := derivative_mul f g

lemma ld_one : ld (1 : C⸨X⸩) = 0 := by
  ext n
  rw [ld, coeff_derivative, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

lemma ld_add (f g : C⸨X⸩) : ld (f + g) = ld f + ld g := map_add _ f g

lemma ld_inv {f : C⸨X⸩} (hf : f ≠ 0) : ld f⁻¹ = -(ld f) / f ^ 2 := by
  have h := ld_mul f f⁻¹
  rw [mul_inv_cancel₀ hf, ld_one] at h
  have h' : f * ld f⁻¹ = -(f⁻¹ * ld f) := by linear_combination -h
  rw [eq_div_iff (pow_ne_zero 2 hf)]
  calc ld f⁻¹ * f ^ 2 = f * (f * ld f⁻¹) := by ring
    _ = f * (-(f⁻¹ * ld f)) := by rw [h']
    _ = -(ld f) := by rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]

/-! ## Residues -/

/-- The residue: the coefficient of `X⁻¹`. -/
def res (f : C⸨X⸩) : C := f.coeff (-1)

lemma res_add (f g : C⸨X⸩) : res (f + g) = res f + res g := HahnSeries.coeff_add

lemma res_smul (c : C) (f : C⸨X⸩) : res (HahnSeries.C c * f) = c * res f := by
  rw [res, HahnSeries.C_apply, coeff_single_mul, sub_zero]; rfl

/-- `res (f′) = 0`. -/
lemma res_deriv (f : C⸨X⸩) : res (ld f) = 0 := by
  rw [res, ld, coeff_derivative]; simp

/-- A power series with a nonzero constant term is invertible as a Laurent series, with a power
series inverse. -/
lemma constantCoeff_powerSeriesPart {f : C⸨X⸩} (hf : f ≠ 0) :
    PowerSeries.constantCoeff f.powerSeriesPart ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesPart_coeff, Nat.cast_zero,
    add_zero]
  exact HahnSeries.coeff_order_eq_zero.not.mpr hf

lemma res_coe (F : C⟦X⟧) : res (F : C⸨X⸩) = 0 := by
  rw [res, coeff_coe, if_pos (by norm_num)]

/-- **The residue of a logarithmic derivative is the order**: `res (f′/f) = ord f`. -/
lemma res_logDeriv {f : C⸨X⸩} (hf : f ≠ 0) : res (ld f / f) = (f.order : C) := by
  have hF := constantCoeff_powerSeriesPart hf
  have hfe := single_order_mul_powerSeriesPart f
  set F := f.powerSeriesPart
  set cF : C⸨X⸩ := HahnSeries.ofPowerSeries ℤ C F with hcF
  set cG : C⸨X⸩ := HahnSeries.ofPowerSeries ℤ C F⁻¹ with hcG
  set cD : C⸨X⸩ := HahnSeries.ofPowerSeries ℤ C (PowerSeries.derivative (R := C) F) with hcD
  set s₁ : C⸨X⸩ := single f.order 1
  set s₂ : C⸨X⸩ := single (-f.order) 1
  set u : C⸨X⸩ := single (-1) 1
  have hs : s₁ * s₂ = 1 := by
    rw [single_mul_single, add_neg_cancel, one_mul]; rfl
  have e2 : cF * cG = 1 := by
    rw [hcF, hcG, ← map_mul, PowerSeries.mul_inv_cancel F hF, map_one]
  have hfinv : f⁻¹ = s₂ * cG := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hfe]
    calc s₁ * cF * (s₂ * cG) = (s₁ * s₂) * (cF * cG) := by ring
      _ = 1 := by rw [hs, e2, one_mul]
  have hld : ld f = HahnSeries.C (f.order : C) * s₁ * u * cF + s₁ * cD := by
    conv_lhs => rw [← hfe]
    rw [ld, derivative_single_mul, single_pred_eq, derivative_coe]
  have : ld f / f = HahnSeries.C (f.order : C) * u +
      HahnSeries.ofPowerSeries ℤ C (PowerSeries.derivative (R := C) F * F⁻¹) := by
    rw [div_eq_mul_inv, hfinv, hld, map_mul, ← hcD, ← hcG]
    calc (HahnSeries.C (f.order : C) * s₁ * u * cF + s₁ * cD) * (s₂ * cG)
        = HahnSeries.C (f.order : C) * u * (s₁ * s₂) * (cF * cG) + (s₁ * s₂) * (cD * cG) := by
          ring
      _ = _ := by rw [hs, e2, mul_one, one_mul, mul_one]
  rw [this, res_add, res_coe, add_zero, res_smul, res, HahnSeries.coeff_single_same, mul_one]

end Risch.Hyp.Laurent
