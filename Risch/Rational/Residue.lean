import Mathlib.RingTheory.LaurentSeries
import Risch.Rational.Derivation

/-!
# Residues of rational functions at points of `K`

`residue f a` is the coefficient of `(x − a)⁻¹` in the Laurent expansion of
`f ∈ K(x)` at `a ∈ K` (ADR 0003 §1; definition approved 2026-10-29). It is
computed by translating `x ↦ x + a` (`shiftRatFunc`) and reading off the
coefficient of `x⁻¹` in Mathlib's embedding `K(x) → K((x))`.

**Scope.** This covers poles at points of `K` only. Residues at algebraic
points (needed for Rothstein–Trager over `ℚ`) will need a base-change lemma
or a per-irreducible-factor definition later.

Computation lemmas, for `q(a) ≠ 0`:
* `residue_eq_zero_of_eval_ne_zero`: `p/q` has residue `0` at `a`;
* `residue_div_X_sub_C_pow_succ`: the residue of `p/((x − a)ᵏ⁺¹ q)` at `a` is
  the `k`-th coefficient of the power series `p(x + a)/q(x + a)`;
* `residue_div_X_sub_C`: the residue of `p/((x − a) q)` at `a` is
  `p(a)/q(a)`.
-/

namespace Risch

open Polynomial

variable {K : Type*} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- Translation `x ↦ x + a` on `K(x)`, induced by `Polynomial.taylor a`. -/
noncomputable def shiftRatFunc (a : K) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom (taylorAlgHom a) fun p hp =>
    mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero hp (taylor_injective a (by simpa using h0))

open scoped RatFunc in
/-- The residue of `f` at `a`: the coefficient of `(x − a)⁻¹` in the Laurent
expansion of `f` at `a`, i.e. of `x⁻¹` in the expansion of `f(x + a)` at `0`.

This covers poles at points of `K` only; residues at algebraic points (needed
for Rothstein–Trager over `ℚ`) will need a base-change lemma or a
per-irreducible-factor definition later. -/
noncomputable def residue (f : RatFunc K) (a : K) : K :=
  (algebraMap (RatFunc K) (LaurentSeries K) (shiftRatFunc a f)).coeff (-1)

lemma taylorAlgHom_nonZeroDivisors (a : K) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors K[X]).comap (taylorAlgHom a) :=
  fun p hp => mem_nonZeroDivisors_of_ne_zero fun h0 =>
    nonZeroDivisors.ne_zero hp (taylor_injective a (by simpa using h0))

lemma shiftRatFunc_algebraMap (a : K) (p : K[X]) :
    shiftRatFunc a (ι p) = ι (taylor a p) := by
  change RatFunc.map (taylorAlgHom a) (taylorAlgHom_nonZeroDivisors a) (ι p) = _
  have h := RatFunc.map_apply_div (taylorAlgHom a) (taylorAlgHom_nonZeroDivisors a) p 1
  rw [map_one, div_one, map_one, map_one, div_one] at h
  rw [h]
  rfl

open scoped RatFunc in
lemma laurent_algebraMap (p : K[X]) :
    algebraMap (RatFunc K) (LaurentSeries K) (ι p) =
      HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K) :=
  (RatFunc.coe_coe p).symm

lemma constantCoeff_taylor (a : K) (q : K[X]) :
    PowerSeries.constantCoeff (taylor a q : PowerSeries K) = q.eval a := by
  rw [constantCoeff_coe, taylor_coeff_zero]

open scoped RatFunc in
/-- The Laurent expansion at `a` of `p / ((x − a)ᵏ q)` with `q(a) ≠ 0`:
`x⁻ᵏ` times the power series `p(x + a)/q(x + a)`. -/
lemma laurent_shift_div (p q : K[X]) (a : K) (k : ℕ) (hq : q.eval a ≠ 0) :
    algebraMap (RatFunc K) (LaurentSeries K)
        (shiftRatFunc a (ι p / (ι (X - C a) ^ k * ι q))) =
      HahnSeries.single (-(k : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K
        ((taylor a p : PowerSeries K) * (taylor a q : PowerSeries K)⁻¹) := by
  have hc := constantCoeff_taylor a q
  have hinv := PowerSeries.mul_inv_cancel _ (hc ▸ hq)
  set P := HahnSeries.ofPowerSeries ℤ K (taylor a p : PowerSeries K)
  set Q := HahnSeries.ofPowerSeries ℤ K (taylor a q : PowerSeries K)
  set I := HahnSeries.ofPowerSeries ℤ K (taylor a q : PowerSeries K)⁻¹
  set S : LaurentSeries K := HahnSeries.single (-(k : ℤ)) 1
  have e1 : Q * I = 1 := by rw [← map_mul, hinv, map_one]
  have hX : algebraMap (RatFunc K) (LaurentSeries K) (ι (taylor a (X - C a) ^ k)) =
      HahnSeries.single (k : ℤ) 1 := by
    rw [laurent_algebraMap, map_sub, taylor_X, taylor_C, add_sub_cancel_right, coe_pow, coe_X,
      map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, nsmul_one]
  have e2 : HahnSeries.single (k : ℤ) (1 : K) * S = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
  rw [map_div₀, map_mul, map_mul, map_pow, shiftRatFunc_algebraMap, shiftRatFunc_algebraMap,
    shiftRatFunc_algebraMap, ← map_pow, map_div₀, map_mul, hX, laurent_algebraMap,
    laurent_algebraMap]
  change P / (HahnSeries.single (k : ℤ) 1 * Q) = S * (P * I)
  rw [div_eq_iff (mul_ne_zero (left_ne_zero_of_mul_eq_one e2) (left_ne_zero_of_mul_eq_one e1))]
  linear_combination (-P * (HahnSeries.single (k : ℤ) 1 * S)) * e1 - P * e2

/-- No pole: if `q(a) ≠ 0` then `p/q` has residue `0` at `a`. -/
lemma residue_eq_zero_of_eval_ne_zero (p q : K[X]) {a : K} (hq : q.eval a ≠ 0) :
    residue (ι p / ι q) a = 0 := by
  have h := laurent_shift_div p q a 0 hq
  simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero, HahnSeries.single_zero_one] at h
  rw [residue, h, PowerSeries.coeff_coe]
  simp

/-- A pole of order `k + 1`: if `q(a) ≠ 0`, the residue of `p/((x − a)ᵏ⁺¹ q)`
at `a` is the `k`-th coefficient of `p(x + a)/q(x + a)`. -/
lemma residue_div_X_sub_C_pow_succ (p q : K[X]) {a : K} (k : ℕ) (hq : q.eval a ≠ 0) :
    residue (ι p / (ι (X - C a) ^ (k + 1) * ι q)) a =
      PowerSeries.coeff k ((taylor a p : PowerSeries K) * (taylor a q : PowerSeries K)⁻¹) := by
  rw [residue, laurent_shift_div p q a (k + 1) hq,
    show (-1 : ℤ) = k + -((k + 1 : ℕ) : ℤ) by push_cast; ring,
    HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe]
  simp

/-- A simple pole: if `q(a) ≠ 0`, the residue of `p/((x − a) q)` at `a` is
`p(a)/q(a)`. -/
lemma residue_div_X_sub_C (p q : K[X]) {a : K} (hq : q.eval a ≠ 0) :
    residue (ι p / (ι (X - C a) * ι q)) a = p.eval a / q.eval a := by
  have h := residue_div_X_sub_C_pow_succ p q 0 hq
  rw [zero_add, pow_one] at h
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    constantCoeff_taylor, constantCoeff_taylor, div_eq_mul_inv]

end Risch
