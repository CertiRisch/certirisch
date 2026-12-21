import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Risch.Lint.DroppedHyp

/-!
# ADR 0062 P7 (B, P7-S3's first step): the Wronskian of linearly independent power series is nonzero

Over a field `L` of characteristic 0, `g` power series that are linearly independent over `L` have a nonzero Wronskian
`det [(d/dX)^k f_i]_{i,k<g}` (`det_wmat_ne_zero`). By induction on `g`:
* `W(w·h) = w^g·W(h)` (`det_wmat_mul`): Leibniz makes `wmat (w·h) = wmat h * T`, with `T` upper triangular with
  diagonal `w`;
* factor `X^o` (`o` the least order) and the unit `h_{i₀}` out of every `f_i`, so that `q_{i₀} = 1`;
* expand along row `i₀`, which is `(1, 0, …, 0)`: what is left is the Wronskian of the `q_j′`, `j ≠ i₀`, which are
  independent because a series with zero derivative is constant (characteristic 0).
-/

open PowerSeries

namespace Risch.AlgC.M4.P7

section Leibniz

variable {L : Type*} [CommRing L]

/-- The iterated Leibniz rule for `d/dX`. -/
theorem iterate_derivative_mul (a b : L⟦X⟧) (k : ℕ) :
    (PowerSeries.derivative (R := L))^[k] (a * b) =
      ∑ i ∈ Finset.range (k + 1), k.choose i •
        ((PowerSeries.derivative (R := L))^[i] a * (PowerSeries.derivative (R := L))^[k - i] b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_choose_succ_nsmul (fun i j => (PowerSeries.derivative (R := L))^[i] a *
      (PowerSeries.derivative (R := L))^[j] b), Function.iterate_succ_apply', ih, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [map_nsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← nsmul_add,
      show k + 1 - i = k - i + 1 by omega, Function.iterate_succ_apply', Function.iterate_succ_apply']
    congr 1
    ring

end Leibniz

section Wronski

variable {L : Type*} [Field L]

/-- **The Wronskian matrix** `[(d/dX)^k f_i]_{i,k}`. -/
noncomputable def wmat {g : ℕ} (f : Fin g → L⟦X⟧) : Matrix (Fin g) (Fin g) L⟦X⟧ :=
  fun i k => (PowerSeries.derivative (R := L))^[k] (f i)

/-- The triangular factor of `wmat (w·h)`. -/
noncomputable def tmat {g : ℕ} (w : L⟦X⟧) : Matrix (Fin g) (Fin g) L⟦X⟧ :=
  fun j k => if (j : ℕ) ≤ k then ((k : ℕ).choose j : L⟦X⟧) * (PowerSeries.derivative (R := L))^[(k : ℕ) - j] w else 0

theorem wmat_mul {g : ℕ} (w : L⟦X⟧) (h : Fin g → L⟦X⟧) :
    wmat (fun i => w * h i) = wmat h * tmat w := by
  refine Matrix.ext fun i k => ?_
  simp only [wmat, Matrix.mul_apply, tmat, mul_ite, mul_zero]
  rw [mul_comm w, iterate_derivative_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_nbij' (fun j => if hj : j < g then (⟨j, hj⟩ : Fin g) else k) (fun j => (j : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    have : j < g := lt_of_le_of_lt (Nat.lt_succ_iff.1 hj) k.2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dif_pos this]
    exact Nat.lt_succ_iff.1 hj
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_coe, Finset.mem_range]; omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    have : j < g := lt_of_le_of_lt (Nat.lt_succ_iff.1 hj) k.2
    simp [dif_pos this]
  · intro j _; simp
  · intro j hj
    simp only [Finset.mem_range] at hj
    have : j < g := lt_of_le_of_lt (Nat.lt_succ_iff.1 hj) k.2
    simp only [dif_pos this, nsmul_eq_mul]
    ring

theorem det_tmat {g : ℕ} (w : L⟦X⟧) : (tmat (g := g) w).det = w ^ g := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [tmat]
  · intro i j hij
    simp only [tmat]
    rw [if_neg (by have : (j : ℕ) < i := hij; omega)]

/-- **`W(w·h) = w^g·W(h)`.** -/
theorem det_wmat_mul {g : ℕ} (w : L⟦X⟧) (h : Fin g → L⟦X⟧) :
    (wmat (fun i => w * h i)).det = w ^ g * (wmat h).det := by
  rw [wmat_mul, Matrix.det_mul, det_tmat, mul_comm]

variable [CharZero L]

theorem eq_C_of_derivative_eq_zero (f : L⟦X⟧) (h : PowerSeries.derivative (R := L) f = 0) : f = C (constantCoeff f) := by
  ext n
  rcases n with _ | n
  · simp
  · have := congrArg (coeff n) h
    rw [coeff_derivative, map_zero, mul_eq_zero] at this
    rw [coeff_C, if_neg (Nat.succ_ne_zero n)]
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 (by exact_mod_cast Nat.succ_ne_zero n)

/-- **P7-W1. The Wronskian of linearly independent power series is nonzero** (characteristic 0). -/
theorem det_wmat_ne_zero : ∀ (g : ℕ) (f : Fin g → L⟦X⟧), LinearIndependent L f → (wmat f).det ≠ 0
  | 0, f, _ => by simp
  | g + 1, f, hf => by
    classical
    have hf0 : ∀ i, f i ≠ 0 := fun i => hf.ne_zero i
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => (f i).order
    set o := (f i₀).order.toNat with ho
    have hoeq : ((o : ℕ) : ℕ∞) = (f i₀).order := by
      rw [ho, ENat.natCast_toNat (order_eq_top.not.2 (hf0 i₀))]
    have hdvd : ∀ i, X ^ o ∣ f i := fun i => by
      rw [X_pow_dvd_iff]
      intro m hm
      exact coeff_of_lt_order m (lt_of_lt_of_le (by rw [← hoeq]; exact_mod_cast hm) (hi₀ i))
    choose h hh using hdvd
    have hu : constantCoeff (h i₀) ≠ 0 := by
      intro h0
      have := coeff_order (hf0 i₀)
      rw [← ho] at this
      rw [hh i₀, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply, h0] at this
      exact this rfl
    set u := h i₀ with hudef
    set q : Fin (g + 1) → L⟦X⟧ := fun i => u⁻¹ * h i with hqdef
    have huq : ∀ i, h i = u * q i := fun i => by
      rw [hqdef]; simp only; rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hu, one_mul]
    have hq0 : q i₀ = 1 := by
      simp only [hqdef]; rw [PowerSeries.inv_mul_cancel _ hu]
    have hfq : ∀ i, f i = (X ^ o * u) * q i := fun i => by rw [hh i, huq i, ← mul_assoc]
    -- `q` is independent
    have hqi : LinearIndependent L q := by
      refine LinearIndependent.of_comp (LinearMap.mulLeft L (X ^ o * u)) ?_
      convert hf using 1
      funext i
      simp [hfq i, mul_assoc]
    -- reduce to `W(q)`
    have hW : (wmat f).det = (X ^ o * u) ^ (g + 1) * (wmat q).det := by
      have hfe : f = fun i => (X ^ o * u) * q i := funext hfq
      rw [hfe, det_wmat_mul]
    rw [hW]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_)) ?_
    · intro h0; apply hu; rw [h0, map_zero]
    -- expand along row `i₀`
    rw [Matrix.det_succ_row _ i₀, Fin.sum_univ_succ]
    have hrow : ∀ k : Fin (g + 1), wmat q i₀ k = if k = 0 then 1 else 0 := fun k => by
      simp only [wmat, hq0]
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · simp
      · rw [if_neg (Fin.succ_ne_zero k'), Fin.val_succ, Function.iterate_succ_apply, Derivation.map_one_eq_zero,
          Function.iterate_fixed (map_zero _)]
    simp only [hrow, Fin.succ_ne_zero, if_false, ite_true, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      mul_one, Fin.val_zero]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
    -- the minor is the Wronskian of the `q_j′`
    have hmin : (wmat q).submatrix i₀.succAbove (Fin.succAbove 0) = wmat fun j => PowerSeries.derivative (R := L) (q (i₀.succAbove j)) := by
      ext j k
      simp only [Matrix.submatrix_apply, wmat, Fin.succAbove_zero, Fin.val_succ]
      rw [Function.iterate_succ_apply]
    rw [hmin]
    refine det_wmat_ne_zero g _ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hd : PowerSeries.derivative (R := L) (∑ j, c j • q (i₀.succAbove j)) = 0 := by
      rw [map_sum]; simpa [map_smul] using hc
    have hconst := eq_C_of_derivative_eq_zero _ hd
    set a := constantCoeff (∑ j, c j • q (i₀.succAbove j))
    have hall := (Fintype.linearIndependent_iff.1 hqi) (Fin.insertNth i₀ (-a) c) (by
      rw [Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same, hq0]
      simp only [Fin.insertNth_apply_succAbove]
      rw [hconst, neg_smul, show C a = a • (1 : L⟦X⟧) by rw [smul_eq_C_mul, mul_one]]
      abel)
    intro j
    simpa using hall (i₀.succAbove j)

end Wronski

end Risch.AlgC.M4.P7
