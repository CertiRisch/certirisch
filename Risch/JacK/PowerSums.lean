import Risch.JacK.Defs
import Risch.Jac.Disc.Series

/-!
# ADR 0027 T3, T4: power sums as residues (Lemma P; stage K1)

T3 and T4 (signed off 2026-11-14 with K0–K5; ADR 0027 Appendix A, v2, verbatim statements).
`Sₙ(W) = resP W (Xⁿ W′)` (`psumZ`) are the power sums of the roots of a monic `W`, stated root-free:

* **T3** (`psum_gen`): `W* · Σ_{n ≥ 1} Sₙ zⁿ = −z (W*)′`, Newton's identities in generating-function
  form. Proof: with `rₙ = Xⁿ W′ mod W`, `rₙ₊₁ = X rₙ − Sₙ W` (`mod_step`), so
  `Xⁿ W′ = (Σ_{b<n} S_b X^{n−1−b}) W + rₙ` (`closed_form`); the coefficient of `X^k` (`k = deg W`)
  at `n = i + 1` gives `Σ_{b=1}^{i} W_{k−(i−b)} S_b = −i W_{k−i}` (`S₀ = k`; `newton`).
* **T4** (`res_psum`): `res_W(F W′) = Σₙ Fₙ Sₙ(W)`: the library's termwise law (`res_mul_ps`) at
  `Q = W′`.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic

section Newton

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- `Sₙ = resP W (Xⁿ W′)` over any commutative ring. -/
noncomputable def psR (W : R[X]) (n : ℕ) : R := resP W (X ^ n * derivative W)

lemma mod_step {W : R[X]} (hW : W.Monic) (hk : 1 ≤ W.natDegree) (Q : R[X]) :
    (X * Q) %ₘ W = X * (Q %ₘ W) - C ((Q %ₘ W).coeff (W.natDegree - 1)) * W := by
  set s := (Q %ₘ W).coeff (W.natDegree - 1)
  refine (div_modByMonic_unique (X * (Q /ₘ W) + C s) _ hW ⟨?_, ?_⟩).2
  · linear_combination X * (modByMonic_add_div Q W)
  · rw [degree_eq_natDegree hW.ne_zero, degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases Nat.eq_or_lt_of_le hm with h | h
    · have hs : s = (Q %ₘ W).coeff m' := by simp only [s, show W.natDegree - 1 = m' by omega]
      rw [← h, hW.coeff_natDegree, mul_one, hs, sub_self]
    · have h1 : (Q %ₘ W).coeff m' = 0 := by
        apply coeff_eq_zero_of_degree_lt
        calc (Q %ₘ W).degree < W.degree := degree_modByMonic_lt _ hW
          _ = W.natDegree := degree_eq_natDegree hW.ne_zero
          _ ≤ m' := by exact_mod_cast (by omega : W.natDegree ≤ m')
      rw [h1, coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]

lemma closed_form {W : R[X]} (hW : W.Monic) (hk : 1 ≤ W.natDegree) (n : ℕ) :
    X ^ n * derivative W =
      (∑ b ∈ Finset.range n, C (psR W b) * X ^ (n - 1 - b)) * W + (X ^ n * derivative W) %ₘ W := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, zero_mul, zero_add]
    exact ((modByMonic_eq_self_iff hW).2 (degree_derivative_lt hW.ne_zero)).symm
  | succ n ih =>
    have hstep := mod_step hW hk (X ^ n * derivative W)
    rw [← mul_assoc, ← pow_succ'] at hstep
    rw [hstep, Finset.sum_range_succ]
    have hS : ((X ^ n * derivative W) %ₘ W).coeff (W.natDegree - 1) = psR W n := rfl
    rw [hS]
    have hsum : (∑ b ∈ Finset.range n, C (psR W b) * X ^ (n + 1 - 1 - b)) =
        X * ∑ b ∈ Finset.range n, C (psR W b) * X ^ (n - 1 - b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have hb' := Finset.mem_range.1 hb
      rw [show n + 1 - 1 - b = (n - 1 - b) + 1 by omega, pow_succ]; ring
    rw [hsum, show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one, pow_succ']
    linear_combination X * ih

/-- `(reverse W).coeff j` for `j ≤ deg W` is `W.coeff (deg W − j)`, and `0` above. -/
lemma coeff_reverse' (W : R[X]) (j : ℕ) :
    W.reverse.coeff j = if j ≤ W.natDegree then W.coeff (W.natDegree - j) else 0 := by
  rw [coeff_reverse]
  split_ifs with h
  · rw [revAt_le h]
  · rw [revAt_eq_self_of_lt (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Newton's identities**, root-free: `Σ_{b=1}^{i} W*_{i−b} S_b = −i W*_i`. -/
lemma newton {W : R[X]} (hW : W.Monic) (hk : 1 ≤ W.natDegree) (i : ℕ) :
    ∑ b ∈ Finset.range (i + 1), W.reverse.coeff (i - b) * (if b = 0 then 0 else psR W b) =
      -((i : R) * W.reverse.coeff i) := by
  set k := W.natDegree with hkdef
  have hcf := Polynomial.ext_iff.1 (closed_form hW hk (i + 1)) k
  have hr0 : ((X ^ (i + 1) * derivative W) %ₘ W).coeff k = 0 :=
    coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_eq (degree_modByMonic_lt _ hW) (degree_eq_natDegree hW.ne_zero))
  rw [coeff_add, hr0, add_zero, coeff_X_pow_mul', Finset.sum_mul, finsetSum_coeff] at hcf
  have hterm : ∀ b ∈ Finset.range (i + 1),
      (C (psR W b) * X ^ (i + 1 - 1 - b) * W).coeff k = psR W b * W.reverse.coeff (i - b) := by
    intro b hb
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_reverse',
      show i + 1 - 1 - b = i - b by omega]
  rw [Finset.sum_congr rfl hterm] at hcf
  -- `S₀ = k`
  have hS0 : psR W 0 = k := by
    simp only [psR, pow_zero, one_mul, resP_def]
    rw [(modByMonic_eq_self_iff hW).2 (degree_derivative_lt hW.ne_zero), coeff_derivative,
      Nat.sub_add_cancel hk, hW.coeff_natDegree, one_mul, Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [Finset.sum_range_succ', Nat.sub_zero, hS0] at hcf
  -- the goal's sum is the same sum, without the `b = 0` term
  rw [Finset.sum_range_succ', if_pos rfl, mul_zero, add_zero]
  have hsh : ∀ b ∈ Finset.range i, W.reverse.coeff (i - (b + 1)) *
      (if b + 1 = 0 then 0 else psR W (b + 1)) = psR W (b + 1) * W.reverse.coeff (i - (b + 1)) := by
    intro b _; rw [if_neg (Nat.succ_ne_zero b), mul_comm]
  rw [Finset.sum_congr rfl hsh]
  set sm := ∑ b ∈ Finset.range i, psR W (b + 1) * W.reverse.coeff (i - (b + 1))
  by_cases hik : i < k
  · -- `(k − i) W_{k−i} = sm + k W_{k−i}`
    rw [if_pos (by omega : i + 1 ≤ k), coeff_derivative,
      show k - (i + 1) + 1 = k - i by omega] at hcf
    have hc : ((k - (i + 1) : ℕ) : R) + 1 = (k : R) - i := by
      rw [Nat.cast_sub (by omega : i + 1 ≤ k)]; push_cast; ring
    have hP : W.reverse.coeff i = W.coeff (k - i) := by rw [coeff_reverse', if_pos hik.le]
    rw [hc, ← hP] at hcf
    linear_combination -hcf
  · rw [if_neg (by omega : ¬ i + 1 ≤ k)] at hcf
    have hP : (i : R) * W.reverse.coeff i = (k : R) * W.reverse.coeff i := by
      by_cases hik' : i = k
      · rw [hik']
      · rw [coeff_reverse', if_neg (by omega : ¬ i ≤ k), mul_zero, mul_zero]
    rw [hP]
    linear_combination -hcf

end Newton

section PAdic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PSQ" => PowerSeries ℚ_[p]
local notation "∂" => PowerSeries.derivative

/-- **T3 (Lemma P, the generating function).** `W* · Σ_{n ≥ 1} Sₙ(W) zⁿ = −z (W*)′` for monic `W`. -/
theorem psum_gen {W : Polynomial ℤ_[p]} (hW : W.Monic) :
    revPS W * PowerSeries.mk (fun n => if n = 0 then 0 else psumZ W n) =
      -(PowerSeries.X * ∂ (revPS W)) := by
  by_cases hk : W.natDegree = 0
  · have h1 : W = 1 := eq_one_of_monic_natDegree_zero hW hk
    subst h1
    have h0 : ∀ n, psumZ (1 : Polynomial ℤ_[p]) n = 0 := fun n => by
      simp [psumZ, resP_one_left]
    have hr : revPS (1 : Polynomial ℤ_[p]) = 1 := by
      rw [revPS, ← C_1, reverse_C, C_1]; exact map_one psH
    rw [hr, Derivation.map_one_eq_zero, mul_zero, neg_zero, one_mul]
    ext n
    simp [h0]
  have hk1 : 1 ≤ W.natDegree := by omega
  ext i
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_neg]
  have hrhs : PowerSeries.coeff i (PowerSeries.X * ∂ (revPS W)) =
      ((i : ℚ_[p]) * (W.reverse.coeff i : ℚ_[p])) := by
    rcases i with _ | i
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, revPS, coeff_ps]
      push_cast; ring
  rw [hrhs]
  have hn := newton hW hk1 i
  have hcast := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hn
  simp only [PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_neg, PadicInt.coe_natCast] at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [Prod.swap_prod_mk, revPS, coeff_ps, PowerSeries.coeff_mk, psumZ, psR]
  split_ifs <;> simp

/-- **T4 (Lemma P, residues as power sums).** For distinguished `W` and `F` of logarithmic growth,
`res_W(F W′) = Σₙ Fₙ Sₙ(W)` (the sum converges). -/
theorem res_psum {W : Polynomial ℤ_[p]} (hW : Risch.Jac.Padic.Dist W) {F : PSQ}
    (hF : Risch.Jac.Padic.Growth F) :
    Summable (fun n => PowerSeries.coeff n F * psumZ W n) ∧
    Risch.Jac.Padic.res W (F * Risch.Jac.Padic.ps (Polynomial.derivative W)) =
      ∑' n, PowerSeries.coeff n F * psumZ W n :=
  res_mul_ps hW hF (Polynomial.derivative W)

end PAdic

end Risch.JacK
