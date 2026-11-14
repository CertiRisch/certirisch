import Risch.Jac.Disc.Trace

/-!
# Tiny Abel, part 8 (J1's power sums + J4, one disc): the one-point kernel theorem

`B = Q` (the disc's centre, `t = 0`), `E = P` with `t(P) = τ ∈ pℤ_p`, `τ ≠ 0` (`P ≡ Q`, `P ≠ Q`).
If `P - Q` were torsion, `M (P - Q) = div φ₀` with `φ₀ = (A + B y) / x^M` (`t`-coordinates), its
zeros `Z = (t - τ)^M` and poles `D = t^M` in the disc. The one-disc tiny Abel theorem then gives
`M (F(τ) - F(0)) = 0` for `F = ∫ dx/y` (the power-sum lemma `res_pow_deriv`), and linear Newton
(`newton`, `p ≥ 3`) says `F(τ) ≠ F(0)`. So `kernel_one_disc`: no such `φ₀` exists.

Remaining inputs (as in `tiny_abel_one_disc`): the divisor facts for `φ₀` (`SpecHyp`, `hιD`), the
Weierstrass data `A + B Y = (t - τ)^M u`, the branch `Y` (`Y² = f`).

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/Kernel.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PS" => PowerSeries ℚ_[p]

/-- `F(τ) = ∑ Fₙ τⁿ`. -/
noncomputable def ev (F : PS) (τ : ℚ_[p]) : ℚ_[p] := ∑' n, PowerSeries.coeff n F * τ ^ n

/-! ### Power sums (J1) -/

lemma cf_X_sub_C (τ : ℤ_[p]) (n : ℕ) : cf (X - C τ) n = (τ : ℚ_[p]) ^ n := by
  rw [cf, resP_def, modByMonic_X_sub_C_eq_C_eval, natDegree_X_sub_C, coeff_C_zero, eval_pow,
    eval_X, PadicInt.coe_pow]

lemma res_X_sub_C (τ : ℤ_[p]) (F : PS) : res (X - C τ) F = ev F τ := by
  simp only [res, ev, cf_X_sub_C]

/-- **The power-sum lemma**: `res_{(t-τ)^M} (F · ((t - τ)^M)') = M F(τ)`. -/
lemma res_pow_deriv {τ : ℤ_[p]} (hτ : τ ∈ Ip p) {F : PS} (hF : Growth F) {M : ℕ} (hM : 1 ≤ M) :
    res ((X - C τ) ^ M) (F * ps (derivative ((X - C τ) ^ M))) = (M : ℚ_[p]) * ev F τ := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hW := dist_X_sub_C hτ
  have hps : ps (C ((m + 1 : ℕ) : ℤ_[p]) * (X - C τ) ^ m) =
      ((m + 1 : ℕ) : ℚ_[p]) • ps ((X - C τ) ^ m) := by
    show psH _ = _
    rw [map_mul, psH_C, PowerSeries.smul_eq_C_mul, PadicInt.coe_natCast]
  rw [derivative_X_sub_C_pow, Nat.add_sub_cancel, hps, mul_smul_comm, res_smul, pow_succ',
    res_mul_mul hW (hW.pow m) hF, res_X_sub_C]

lemma ev_zero (F : PS) : ev F 0 = PowerSeries.coeff 0 F := by
  rw [ev, tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero])]; simp

/-! ### Linear Newton (J4) -/

/-- `‖F_m‖ ≤ m` for `m ≥ 1` when `F' = ω` is integral. -/
lemma norm_coeff_le {F ω : PS} (hω : Integral ω) (hF : PowerSeries.derivative F = ω) (n : ℕ) :
    ‖PowerSeries.coeff (n + 1) F‖ ≤ (n : ℝ) + 1 := by
  have h := hω n
  rw [← hF, PowerSeries.coeff_derivative, norm_mul] at h
  have h2 := one_le_norm_natCast_mul (p := p) (n + 1) (Nat.succ_ne_zero n)
  push_cast at h2
  have : ‖PowerSeries.coeff (n + 1) F‖ * 1 ≤ ‖PowerSeries.coeff (n + 1) F‖ *
      (‖((n : ℚ_[p]) + 1)‖ * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  nlinarith [norm_nonneg (PowerSeries.coeff (n + 1) F)]

lemma succ_succ_le (q : ℝ) (hq : 3 ≤ q) (n : ℕ) : ((n : ℝ) + 2) ≤ (2 / 3) * q ^ (n + 1) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    push_cast
    have : (2 / 3) * q ^ (n + 1 + 1) = q * ((2 / 3) * q ^ (n + 1)) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ (2 / 3) * q ^ (n + 1) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    nlinarith

/-- **Linear Newton** (`p ≥ 3`): if `F' = ω` is integral with `ω(0)` a unit and `0 < ‖τ‖ ≤ 1/p`,
then `F(τ) ≠ F(0)`; in fact `‖F(τ) - F(0)‖ = ‖τ‖`. -/
theorem newton (hp2 : p ≠ 2) {F ω : PS} (hω : Integral ω) (hF : PowerSeries.derivative F = ω)
    (hω0 : ‖PowerSeries.coeff 0 ω‖ = 1) {τ : ℚ_[p]} (hτ : ‖τ‖ ≤ (p : ℝ)⁻¹) (hτ0 : τ ≠ 0) :
    ev F τ ≠ ev F 0 := by
  have hp3 : (3 : ℝ) ≤ p := by
    have := hp.out.two_le
    have : p ≠ 2 := hp2
    exact_mod_cast (show 3 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hτ1 : ‖τ‖ < 1 := hτ.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hτpos : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  -- the terms, and summability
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
  -- the tail `∑_{n ≥ 2}` has norm `≤ (2/3) ‖τ‖`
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
  -- the linear term has norm `‖τ‖`
  have hlin : ‖s 1‖ = ‖τ‖ := by
    have h1 : PowerSeries.coeff 1 F = PowerSeries.coeff 0 ω := by
      rw [← hF, PowerSeries.coeff_derivative]; simp
    simp only [s, h1, norm_mul, hω0, pow_one, one_mul]
  intro heq
  rw [ev_zero] at heq
  have hsplit : ev F τ = s 0 + (s 1 + ∑' n, s (n + 2)) := by
    rw [ev, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hs).tsum_eq_zero_add]
  have hs0 : s 0 = PowerSeries.coeff 0 F := by simp [s]
  rw [hsplit, hs0, add_eq_left] at heq
  have hne : ‖∑' n, s (n + 2)‖ ≠ ‖s 1‖ := by rw [hlin]; intro h; linarith
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne.symm
  rw [heq, norm_zero, hlin] at this
  have : ‖τ‖ ≤ 0 := by rw [this]; exact le_max_left _ _
  linarith

/-! ### The one-point kernel theorem -/

/-- The integral of `ω` with `F(0) = 0`. -/
noncomputable def integ (ω : PS) : PS :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) ω / n

lemma derivative_integ (ω : PS) : PowerSeries.derivative (integ ω) = ω := by
  ext n
  rw [PowerSeries.coeff_derivative, integ, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
    Nat.add_sub_cancel]
  have : ((n : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast; field_simp

/-- **The one-point kernel theorem** (`d = 1`, any genus `g ≥ 1`, `p ≥ 3`): there is no
`φ₀ = (A + B y) / x^M` (`t`-coordinates centred at `Q`, `M ≥ 1`) with the divisor facts of
`M (P - Q)`, where `t(P) = τ ∈ pℤ_p ∖ {0}`. Modulo those divisor facts, `P - Q` has infinite order. -/
theorem kernel_one_disc {g : ℕ} (hg : 1 ≤ g) {f A B : ℤ_[p][X]} {Y Yinv : PowerSeries ℤ_[p]}
    {M : ℕ} (hM : 1 ≤ M) {τ : ℤ_[p]} (hτ : τ ∈ Ip p) (hτ0 : τ ≠ 0)
    (h : SpecHyp f A B Y M) (hf : f.natDegree = 2 * g + 1)
    (hY : Y ^ 2 = (f : PowerSeries ℤ_[p])) (hYi : Y * Yinv = 1)
    {u v u' : PowerSeries ℤ_[p]}
    (hZu : (A : PowerSeries ℤ_[p]) + (B : PowerSeries ℤ_[p]) * Y =
      (((X - C τ) ^ M : ℤ_[p][X]) : PowerSeries ℤ_[p]) * u) (huv : u * v = 1)
    (hιD : (A : PowerSeries ℤ_[p]) - (B : PowerSeries ℤ_[p]) * Y =
      (((X - C 0) ^ M : ℤ_[p][X]) : PowerSeries ℤ_[p]) * u') : False := by
  have hW := dist_X_sub_C hτ
  have hW0 := dist_X_sub_C (p := p) (a := 0) (zero_mem _)
  have hg1 : (0 : ℤ) ≤ (g : ℤ) - 1 := by omega
  set ω : PS := toQ ((1 : ℤ_[p][X]) * Yinv)
  have hω : Integral ω := integral_toQ _
  have hF := derivative_integ ω
  have hlam := tiny_abel_one_disc h hf hY hYi (hW.pow M) (by rw [hW.1.natDegree_pow,
    natDegree_X_sub_C, mul_one]) hZu huv (hW0.pow M) (by rw [hW0.1.natDegree_pow,
    natDegree_X_sub_C, mul_one]) hιD (dle_one.mono hg1) hF
  have hG := growth_of_derivative hω hF
  rw [res_pow_deriv hτ hG hM, res_pow_deriv (zero_mem _) hG hM, ← mul_sub, PadicInt.coe_zero]
    at hlam
  have hM0 : (M : ℚ_[p]) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hev := sub_eq_zero.1 ((mul_eq_zero.1 hlam).resolve_left hM0)
  -- `ω(0) = Y(0)⁻¹` is a unit
  have hω0 : ‖PowerSeries.coeff 0 ω‖ = 1 := by
    have hY0 : ‖PowerSeries.constantCoeff Y‖ = 1 := by
      rw [← PadicInt.isUnit_iff]
      by_contra hnu
      exact h.Y_unit ((toZMod_eq_zero_iff _).2 (by
        show _ ∈ Ideal.span {(p : ℤ_[p])}
        rw [← PadicInt.maximalIdeal_eq_span_p]; exact (IsLocalRing.mem_maximalIdeal _).2 hnu))
    have hc := congrArg PowerSeries.constantCoeff hYi
    rw [map_mul, map_one] at hc
    have hn := congrArg norm hc
    rw [norm_mul, hY0, one_mul, norm_one] at hn
    simp only [ω, PowerSeries.coeff_map, one_mul, Polynomial.coe_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PadicInt.norm_coe (PowerSeries.constantCoeff Yinv)).trans hn
  have hτn : ‖(τ : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [PadicInt.norm_coe]
    have := (PadicInt.norm_le_pow_iff_mem_span_pow τ 1).2 (by simpa using hτ)
    simpa using this
  have hτ0' : (τ : ℚ_[p]) ≠ 0 := by
    intro h0
    have := PadicInt.norm_coe τ
    rw [h0, norm_zero] at this
    exact hτ0 (norm_eq_zero.1 this.symm)
  exact newton h.p_odd hω hF hω0 hτn hτ0' hev

end Risch.Jac.Padic
