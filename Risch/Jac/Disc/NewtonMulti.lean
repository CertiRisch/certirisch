import Mathlib.LinearAlgebra.Vandermonde
import Risch.Jac.Disc.Kernel

/-!
# Tiny Abel, part 10 (J4): linear Newton for several discs

`d` discs with centres `xᵢ` (the `x̄ᵢ` distinct), points `τᵢ` with `‖τᵢ‖ ≤ 1/p`, not all 0, and for
each `j < d` and disc `i` an integral `F_{ji}` (`F′_{ji} = ω_{ji}`) whose linear coefficient is
`ω_{ji}(0) = xᵢ^j ηᵢ` with `‖ηᵢ‖ = 1` (for `ω_j = x^j dx / y`: `ηᵢ = 1/yᵢ`).
**Theorem (`newton_multi`).** Some `λ_j = ∑ᵢ (F_{ji}(τᵢ) - F_{ji}(0))` is nonzero (`p ≥ 3`).

Proof: `λ_j = ∑ᵢ xᵢ^j ηᵢ τᵢ + (terms of norm ≤ (2/3) maxᵢ ‖τᵢ‖)` (`newton_approx`), and the linear
part is an isometry: the Vandermonde matrix has a unit determinant (`vdm_iso`, via the adjugate).

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/NewtonMulti.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PS" => PowerSeries ℚ_[p]
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- `‖F(τ) - F(0) - ω(0) τ‖ ≤ (2/3) ‖τ‖` (`p ≥ 3`, `‖τ‖ ≤ 1/p`). -/
lemma newton_approx (hp2 : p ≠ 2) {F ω : PS} (hω : Integral ω) (hF : PowerSeries.derivative F = ω)
    {τ : ℚ_[p]} (hτ : ‖τ‖ ≤ (p : ℝ)⁻¹) :
    ‖ev F τ - ev F 0 - PowerSeries.coeff 0 ω * τ‖ ≤ (2 / 3) * ‖τ‖ := by
  have hp3 : (3 : ℝ) ≤ p := by
    have := hp.out.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have hτ1 : ‖τ‖ < 1 := hτ.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  set s : ℕ → ℚ_[p] := fun n => PowerSeries.coeff n F * τ ^ n
  have hs : Summable s := by
    obtain ⟨C, hC, hg⟩ := growth_of_derivative hω hF
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    have ht : Filter.Tendsto (fun n : ℕ => C * (((n : ℝ) * ‖τ‖ ^ n) + ‖τ‖ ^ n)) Filter.atTop
        (nhds 0) := by
      have := ((tendsto_self_mul_const_pow_of_lt_one (norm_nonneg τ) hτ1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg τ) hτ1)).const_mul C
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) ht
    simp only [s, norm_mul, norm_pow]
    calc ‖PowerSeries.coeff n F‖ * ‖τ‖ ^ n ≤ C * (n + 1) * ‖τ‖ ^ n :=
          mul_le_mul_of_nonneg_right (hg n) (by positivity)
      _ = C * (((n : ℝ) * ‖τ‖ ^ n) + ‖τ‖ ^ n) := by ring
  have htail : ‖∑' n, s (n + 2)‖ ≤ (2 / 3) * ‖τ‖ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun n => ?_)
    simp only [s, norm_mul, norm_pow]
    have h1 := norm_coeff_le hω hF (n + 1)
    push_cast at h1
    have h2 : ‖τ‖ ^ (n + 2) ≤ ((p : ℝ)⁻¹) ^ (n + 1) * ‖τ‖ := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hτ _)
        (norm_nonneg _)
    have h3 := succ_succ_le p hp3 n
    have h4 : ((n : ℝ) + 2) * ((p : ℝ)⁻¹) ^ (n + 1) ≤ 2 / 3 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    calc ‖PowerSeries.coeff (n + 2) F‖ * ‖τ‖ ^ (n + 2) ≤ ((n : ℝ) + 2) *
          (((p : ℝ)⁻¹) ^ (n + 1) * ‖τ‖) :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = (((n : ℝ) + 2) * ((p : ℝ)⁻¹) ^ (n + 1)) * ‖τ‖ := by ring
      _ ≤ (2 / 3) * ‖τ‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  have h1 : PowerSeries.coeff 1 F = PowerSeries.coeff 0 ω := by
    rw [← hF, PowerSeries.coeff_derivative]; simp
  have hsplit : ev F τ = s 0 + (s 1 + ∑' n, s (n + 2)) := by
    rw [ev, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hs).tsum_eq_zero_add]
  rw [hsplit, ev_zero]
  have : s 0 + (s 1 + ∑' n, s (n + 2)) - PowerSeries.coeff 0 F - PowerSeries.coeff 0 ω * τ =
      ∑' n, s (n + 2) := by simp only [s, h1, pow_zero, mul_one, pow_one]; ring
  rw [this]; exact htail

lemma norm_sub_eq_one {a b : ℤ_[p]} (h : red a ≠ red b) : ‖a - b‖ = 1 := by
  rw [← PadicInt.isUnit_iff]
  by_contra hnu
  have : a - b ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).2 hnu
  rw [PadicInt.maximalIdeal_eq_span_p, ← show Ip p = Ideal.span {(p : ℤ_[p])} from rfl,
    ← toZMod_eq_zero_iff, map_sub, sub_eq_zero] at this
  exact h this

/-- **The Vandermonde isometry**: with the `x̄ᵢ` distinct, every `‖wᵢ‖` is at most some
`‖∑ₖ xₖ^j wₖ‖`. -/
lemma vdm_iso {d : ℕ} (x : Fin d → ℤ_[p]) (hx : Function.Injective fun i => red (x i))
    (w : Fin d → ℚ_[p]) (i : Fin d) :
    ∃ j : Fin d, ‖w i‖ ≤ ‖∑ k, ((x k : ℤ_[p]) : ℚ_[p]) ^ (j : ℕ) * w k‖ := by
  classical
  set Vz : Matrix (Fin d) (Fin d) ℤ_[p] := (Matrix.vandermonde x).transpose
  set A : Matrix (Fin d) (Fin d) ℚ_[p] := (PadicInt.Coe.ringHom (p := p)).mapMatrix Vz
  have hℓ : ∀ j, A.mulVec w j = ∑ k, ((x k : ℤ_[p]) : ℚ_[p]) ^ (j : ℕ) * w k := by
    intro j
    simp [A, Vz, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  have hdet : ‖A.det‖ = 1 := by
    rw [← RingHom.map_det, Matrix.det_transpose, Matrix.det_vandermonde]
    show ‖((∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) : ℤ_[p]) : ℚ_[p])‖ = 1
    rw [PadicInt.norm_coe, norm_prod]
    refine Finset.prod_eq_one (fun a _ => ?_)
    rw [norm_prod]
    refine Finset.prod_eq_one (fun b hb => ?_)
    rw [Finset.mem_Ioi] at hb
    exact norm_sub_eq_one (fun h => (ne_of_gt hb) (hx h))
  have hadj : ∀ a b, ‖A.adjugate a b‖ ≤ 1 := by
    intro a b
    rw [← RingHom.map_adjugate]
    exact (PadicInt.norm_coe _).trans_le (PadicInt.norm_le_one _)
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun j => ‖A.mulVec w j‖)
    ⟨i, Finset.mem_univ _⟩
  refine ⟨j, ?_⟩
  rw [← hℓ]
  have key : A.adjugate.mulVec (A.mulVec w) = A.det • w := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hwi : ‖w i‖ = ‖A.adjugate.mulVec (A.mulVec w) i‖ := by
    rw [key, Pi.smul_apply, smul_eq_mul, norm_mul, hdet, one_mul]
  rw [hwi]
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun b _ => ?_)
  rw [norm_mul]
  calc ‖A.adjugate i b‖ * ‖A.mulVec w b‖ ≤ 1 * ‖A.mulVec w b‖ :=
        mul_le_mul_of_nonneg_right (hadj i b) (norm_nonneg _)
    _ ≤ ‖A.mulVec w j‖ := by rw [one_mul]; exact hj b (Finset.mem_univ _)

/-- **Linear Newton, several discs** (`p ≥ 3`). -/
theorem newton_multi (hp2 : p ≠ 2) {d : ℕ} (x : Fin d → ℤ_[p])
    (hx : Function.Injective fun i => red (x i)) (η : Fin d → ℚ_[p]) (hη : ∀ i, ‖η i‖ = 1)
    (F ω : Fin d → Fin d → PS) (hω : ∀ j i, Integral (ω j i))
    (hF : ∀ j i, PowerSeries.derivative (F j i) = ω j i)
    (hω0 : ∀ j i, PowerSeries.coeff 0 (ω j i) = ((x i : ℤ_[p]) : ℚ_[p]) ^ (j : ℕ) * η i)
    (τ : Fin d → ℚ_[p]) (hτ : ∀ i, ‖τ i‖ ≤ (p : ℝ)⁻¹) (hτ0 : τ ≠ 0) :
    ∃ j, ∑ i, (ev (F j i) (τ i) - ev (F j i) 0) ≠ 0 := by
  obtain ⟨i₁, hi₁⟩ : ∃ i, τ i ≠ 0 := by
    by_contra h; push Not at h; exact hτ0 (funext h)
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_max_image (fun i => ‖τ i‖) ⟨i₁, Finset.mem_univ _⟩
  set T := ‖τ i₀‖
  have hT : 0 < T := lt_of_lt_of_le (norm_pos_iff.2 hi₁) (hi₀ i₁ (Finset.mem_univ _))
  obtain ⟨j, hj⟩ := vdm_iso x hx (fun i => η i * τ i) i₀
  simp only [norm_mul, hη, one_mul] at hj
  refine ⟨j, fun hzero => ?_⟩
  set ℓ := ∑ k, ((x k : ℤ_[p]) : ℚ_[p]) ^ (j : ℕ) * (η k * τ k)
  set R := ∑ i, (ev (F j i) (τ i) - ev (F j i) 0 - PowerSeries.coeff 0 (ω j i) * τ i)
  have hsum : ∑ i, (ev (F j i) (τ i) - ev (F j i) 0) = ℓ + R := by
    simp only [ℓ, R, ← Finset.sum_add_distrib, hω0]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hR : ‖R‖ ≤ (2 / 3) * T := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => ?_)
    exact (newton_approx hp2 (hω j i) (hF j i) (hτ i)).trans
      (mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ _)) (by norm_num))
  rw [hsum] at hzero
  have hne : ‖R‖ ≠ ‖ℓ‖ := by intro h; linarith
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne.symm
  rw [hzero, norm_zero] at this
  have : ‖ℓ‖ ≤ 0 := by rw [this]; exact le_max_left _ _
  linarith

end Risch.Jac.Padic
