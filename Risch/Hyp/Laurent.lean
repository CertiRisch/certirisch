import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Risch.Lint.DroppedHyp
import Risch.Algebraic.Generic.Hyp.Laurent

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


lemma ld_one : ld (1 : C⸨X⸩) = 0 := by
  ext n
  rw [ld, coeff_derivative, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp


lemma ld_inv {f : C⸨X⸩} (hf : f ≠ 0) : ld f⁻¹ = -(ld f) / f ^ 2 := by
  have h := ld_mul f f⁻¹
  rw [mul_inv_cancel₀ hf, ld_one] at h
  have h' : f * ld f⁻¹ = -(f⁻¹ * ld f) := by linear_combination -h
  rw [eq_div_iff (pow_ne_zero 2 hf)]
  calc ld f⁻¹ * f ^ 2 = f * (f * ld f⁻¹) := by ring
    _ = f * (-(f⁻¹ * ld f)) := by rw [h']
    _ = -(ld f) := by rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]

/-! ## Residues -/


end Risch.Hyp.Laurent
