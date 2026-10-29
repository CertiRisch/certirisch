import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Risch.Rational.Hermite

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

/-! ## The residue of a derivative is zero (ADR 0003 §1, task 6a)

Proof by power series, without a derivative on Laurent series: translation
commutes with `d/dx`; at `0`, write `G = P/(xᵏQ)` with `Q(0) ≠ 0`; then
`G′ = N/(xᵏ⁺¹Q²)` with `N/Q² = x·h′ − k·h` for the power series `h = P/Q`,
whose `k`-th coefficient is `k·hₖ − k·hₖ = 0`. -/

lemma taylor_derivative (a : K) (p : K[X]) :
    taylor a (derivative p) = derivative (taylor a p) := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul]

/-- Translation commutes with `d/dx`. -/
lemma shiftRatFunc_ratDeriv (a : K) (f : RatFunc K) :
    shiftRatFunc a (ratDeriv f) = ratDeriv (shiftRatFunc a f) := by
  induction f using RatFunc.induction_on with | f p q hq => ?_
  have htq : taylor a q ≠ 0 := fun h => hq (taylor_injective a (by rw [h, map_zero]))
  rw [ratDeriv_div p hq, map_div₀, map_div₀, shiftRatFunc_algebraMap, shiftRatFunc_algebraMap,
    ratDeriv_div _ htq]
  simp only [map_sub, map_mul, map_pow, shiftRatFunc_algebraMap, taylor_derivative]

lemma shiftRatFunc_zero (f : RatFunc K) : shiftRatFunc 0 f = f := by
  induction f using RatFunc.induction_on with | f p q _ => ?_
  rw [map_div₀, shiftRatFunc_algebraMap, shiftRatFunc_algebraMap, taylor_zero, taylor_zero]

/-- The residue at `a` is the residue at `0` after translating by `a`. -/
lemma residue_eq_residue_shift (f : RatFunc K) (a : K) :
    residue f a = residue (shiftRatFunc a f) 0 := by
  rw [residue, residue, shiftRatFunc_zero]

/-- The residue at `0` of a derivative is zero. -/
lemma residue_ratDeriv_zero (G : RatFunc K) : residue (ratDeriv G) 0 = 0 := by
  obtain ⟨k, Q, hXQ, hD⟩ := WfDvdMonoid.max_power_factor G.denom_ne_zero irreducible_X
  set P := G.num
  have hD0 : X ^ k * Q ≠ 0 := hD ▸ G.denom_ne_zero
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hD0
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact fun h => hXQ (X_dvd_iff.mpr h)
  have hXk : X * derivative (X ^ k : K[X]) = C (k : K) * X ^ k := by
    cases k with
    | zero => simp
    | succ n =>
      rw [derivative_X_pow, Nat.add_sub_cancel]
      ring
  set N := X * (derivative P * Q - P * derivative Q) - C (k : K) * P * Q
  have hpoly : (derivative P * (X ^ k * Q) - P * derivative (X ^ k * Q)) * (X ^ (k + 1) * Q ^ 2) =
      N * (X ^ k * Q) ^ 2 := by
    rw [derivative_mul]
    linear_combination (-P * Q ^ 3 * X ^ k) * hXk
  have hG : ratDeriv G = ι N / (ι (X - C 0) ^ (k + 1) * ι (Q ^ 2)) := by
    rw [← RatFunc.num_div_denom G, hD, ratDeriv_div _ hD0,
      div_eq_div_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero hD0))
        (mul_ne_zero (pow_ne_zero _ (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero 0)))
          (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hQ)))]
    have h := congrArg ι hpoly
    simp only [map_mul, map_sub, map_pow, map_zero, sub_zero] at h ⊢
    linear_combination h
  rw [hG, residue_div_X_sub_C_pow_succ N (Q ^ 2) k (by rw [eval_pow]; exact pow_ne_zero 2 hQ0),
    taylor_zero, taylor_zero]
  -- power series
  set q : PowerSeries K := (Q : PowerSeries K)
  set p : PowerSeries K := (P : PowerSeries K)
  have hc : PowerSeries.constantCoeff q ≠ 0 := by
    rwa [constantCoeff_coe, coeff_zero_eq_eval_zero]
  set qi := q⁻¹
  have hqi : q * qi = 1 := PowerSeries.mul_inv_cancel q hc
  have h2 : q ^ 2 * (q ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [map_pow]; exact pow_ne_zero 2 hc)
  have hinv2 : (q ^ 2)⁻¹ = qi ^ 2 := by
    linear_combination (-(q ^ 2)⁻¹ * (q * qi + 1)) * hqi + qi ^ 2 * h2
  set d : Derivation K (PowerSeries K) (PowerSeries K) := PowerSeries.derivative (R := K)
  have hlei : q * d qi + qi * d q = 0 := by
    have := d.leibniz q qi
    rw [hqi, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
    linear_combination -this
  have hdqi : d qi = -qi ^ 2 * d q := by
    linear_combination (-d qi) * hqi + qi * hlei
  set h := p * qi
  have hdh : d h = d p * qi + p * d qi := by
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hN : ((N : K[X]) : PowerSeries K) * qi ^ 2 =
      PowerSeries.X * d h - PowerSeries.C (k : K) * h := by
    simp only [N, coe_sub, coe_mul, coe_X, coe_C]
    rw [← PowerSeries.derivative_coe, ← PowerSeries.derivative_coe, hdh, hdqi]
    linear_combination (PowerSeries.X * (PowerSeries.derivative (R := K)) p * qi -
      PowerSeries.C (k : K) * p * qi) * hqi
  rw [coe_pow, hinv2, hN, map_sub, PowerSeries.coeff_C_mul]
  cases k with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- **The residue of a derivative is zero** at every point of `K`. -/
lemma residue_ratDeriv (g : RatFunc K) (a : K) : residue (ratDeriv g) a = 0 := by
  rw [residue_eq_residue_shift, shiftRatFunc_ratDeriv, residue_ratDeriv_zero]

section Instance

open scoped Differential Risch

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

/-- **The residue at `a` of the derivative of any `g ∈ K(x)` is zero** (ADR 0003 §1,
statement as approved). -/
theorem residue_deriv_eq_zero (g : RatFunc K) (a : K) : residue (g′) a = 0 :=
  residue_ratDeriv g a

end Instance

end Risch
