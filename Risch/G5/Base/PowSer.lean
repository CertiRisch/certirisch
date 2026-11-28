import Risch.G5.Base.ResStep
import Risch.G5.Defs

/-! Moved verbatim from `Risch.G5.PowSer` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- **The recurrence from the differential equation.** -/
lemma coeff_rec (α : K) (Fs G : PowerSeries K) (hF0 : PowerSeries.coeff 0 Fs = 1)
    (hode : Fs * PowerSeries.derivative G = PowerSeries.C α * PowerSeries.derivative Fs * G)
    (k : ℕ) : ((k : K) + 1) * PowerSeries.coeff (k + 1) G =
      ∑ i ∈ Finset.range (k + 1), (α * ((i : K) + 1) - ((k : K) - i)) *
        PowerSeries.coeff (i + 1) Fs * PowerSeries.coeff (k - i) G := by
  have h := congrArg (PowerSeries.coeff k) hode
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.coeff_derivative] at h
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero, hF0, one_mul] at h
  -- the shifted left sum, extended by a zero term
  have hL : ∑ i ∈ Finset.range k, PowerSeries.coeff (i + 1) Fs *
      (PowerSeries.coeff (k - (i + 1) + 1) G * (((k - (i + 1) : ℕ) : K) + 1)) =
      ∑ i ∈ Finset.range (k + 1), ((k : K) - i) * PowerSeries.coeff (i + 1) Fs *
        PowerSeries.coeff (k - i) G := by
    rw [Finset.sum_range_succ, sub_self, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [show k - (i + 1) + 1 = k - i by omega, show ((k - (i + 1) : ℕ) : K) + 1 = (k : K) - i by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
    ring
  rw [hL] at h
  rw [show ∑ i ∈ Finset.range (k + 1), (α * ((i : K) + 1) - ((k : K) - i)) *
      PowerSeries.coeff (i + 1) Fs * PowerSeries.coeff (k - i) G =
      α * ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff (i + 1) Fs * ((i : K) + 1) *
        PowerSeries.coeff (k - i) G -
      ∑ i ∈ Finset.range (k + 1), ((k : K) - i) * PowerSeries.coeff (i + 1) Fs *
        PowerSeries.coeff (k - i) G by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring]
  linear_combination h

end Risch.G5
