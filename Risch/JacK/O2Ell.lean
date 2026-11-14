import Risch.JacK.O2Sig
import Risch.JacK.Columns
import Risch.JacK.LogCongr
import Risch.JacK.DiscSums

/-!
# ADR 0027 K5 (Step 6 at conjugate pairs): T2 applied

For `W` distinguished over `𝒪₂` and `V = σ(W)`: the coordinates `W* = A + s B` (`coordA`, `coordB`, over
`ℚ_p`) and `L₀ = Σ 2 v_n zⁿ/n` with `Sₙ(W) = u_n + v_n s` (`ell0`) satisfy T2's equation
`(A² − aB²) L₀′ = −2(A B′ − B A′)` (`conj_ell_eq`, from T3 over `𝕂` for `W` and `σW`), so T2
(`log_congr_conj`) gives `conj_ell_congr`: `B ≡ 0 (mod p^μ)` ⇒ `L₀ ≡ −2B (mod p^{μ+1})`.
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "ψ₂" => algebraMap Q.R (PadicAlgCl p)
local notation "φq" => algebraMap ℚ_[p] (PadicAlgCl p)
local notation "PSQ" => PowerSeries ℚ_[p]
local notation "∂" => PowerSeries.derivative

/-- The coordinates of `W*`: `W* = A + s B`. -/
noncomputable def coordA (W : Polynomial Q.R) : PSQ :=
  PowerSeries.mk fun n => (Q.cu (W.reverse.coeff n) : ℚ_[p])
noncomputable def coordB (W : Polynomial Q.R) : PSQ :=
  PowerSeries.mk fun n => (Q.cv (W.reverse.coeff n) : ℚ_[p])

/-- `L₀ = Σ_{n ≥ 1} 2 v_n zⁿ / n`, `Sₙ(W) = u_n + v_n s`: `−log(W*/σW*)/s`. -/
noncomputable def ell0 (W : Polynomial Q.R) : PSQ :=
  PowerSeries.mk fun n => if n = 0 then 0 else 2 * (Q.cv (psR W n) : ℚ_[p]) / n

lemma ψ_eq (z : ℤ_[p]) : ψ z = φq (z : ℚ_[p]) := IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂 z

lemma map_coord (W : Polynomial Q.R) :
    PowerSeries.map φq (coordA W) + PowerSeries.C Q.s * PowerSeries.map φq (coordB W) =
      ((W.reverse.map ψ₂ : Polynomial 𝕂) : PowerSeries 𝕂) := by
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_map, coordA, coordB,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_map, ← ψ_eq, ← ψ_eq]
  change _ = ((W.reverse.coeff n : Q.R) : 𝕂)
  rw [Q.coord_spec (W.reverse.coeff n)]
  ring

lemma map_coord_sig (W : Polynomial Q.R) :
    PowerSeries.map φq (coordA W) - PowerSeries.C Q.s * PowerSeries.map φq (coordB W) =
      (((W.map Q.sig).reverse.map ψ₂ : Polynomial 𝕂) : PowerSeries 𝕂) := by
  ext n
  have hrev : (W.map Q.sig).reverse = W.reverse.map Q.sig := by
    rw [reverse, reverse, natDegree_map_eq_of_injective (fun x y h => by
      rw [← Q.sig_sig x, ← Q.sig_sig y, h]), reflect_map]
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_map, coordA, coordB,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_map, hrev, coeff_map,
    ← ψ_eq, ← ψ_eq]
  show _ = ((Q.sig (W.reverse.coeff n) : Q.R) : 𝕂)
  rw [Q.sig_apply (Q.coord_spec (W.reverse.coeff n))]
  ring

lemma derivative_map_q (A : PSQ) : ∂ (PowerSeries.map φq A) = PowerSeries.map φq (∂ A) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_mul, map_add, map_natCast,
    map_one]

lemma sub_sig_coe (x : Q.R) : ((x : 𝕂) - ((Q.sig x : Q.R) : 𝕂)) = 2 * ψ (Q.cv x) * Q.s := by
  rw [Q.sig_apply (Q.coord_spec x), Q.coord_spec x]; ring

lemma s_ne_zero : Q.s ≠ 0 := by
  intro h; have := Q.norm_s; rw [h, norm_zero] at this; exact zero_ne_one this

/-- **T2's equation at a conjugate pair.** -/
theorem conj_ell_eq {W : Polynomial Q.R} (hW : W.Monic) :
    (coordA W ^ 2 - PowerSeries.C (Q.a : ℚ_[p]) * coordB W ^ 2) * ∂ (ell0 W) =
      -2 * (coordA W * ∂ (coordB W) - coordB W * ∂ (coordA W)) := by
  have hinj : Function.Injective (PowerSeries.map φq) := by
    intro x y h; ext n
    have := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
    exact (algebraMap ℚ_[p] 𝕂).injective this
  apply hinj
  have hσinj : Function.Injective Q.sig := fun x y h => by rw [← Q.sig_sig x, ← Q.sig_sig y, h]
  have hψinj : Function.Injective ψ₂ := Subtype.val_injective
  have hV : (W.map Q.sig).Monic := hW.map _
  -- the generating functions over `𝕂`
  have gW := psum_gen_ring (hW.map ψ₂)
  have gV := psum_gen_ring (hV.map ψ₂)
  rw [reverse_map_inj ψ₂ hψinj] at gW gV
  rw [← map_coord] at gW
  rw [← map_coord_sig] at gV
  simp only [← psR_map ψ₂ hW, ← psR_map ψ₂ hV] at gW gV
  -- `S(W) − S(V) = s·z·(PowerSeries.map φq (ell0 W))′`
  have hS : PowerSeries.mk (fun n => if n = 0 then 0 else ψ₂ (psR W n)) -
      PowerSeries.mk (fun n => if n = 0 then 0 else ψ₂ (psR (W.map Q.sig) n)) =
      PowerSeries.C Q.s * (PowerSeries.X * ∂ (PowerSeries.map φq (ell0 W))) := by
    ext n
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    rcases n with _ | n
    · simp
    · rw [if_neg (Nat.succ_ne_zero n), if_neg (Nat.succ_ne_zero n), PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, PowerSeries.coeff_map, ell0, PowerSeries.coeff_mk,
        if_neg (Nat.succ_ne_zero n), ← psR_map Q.sig hW]
      change ((psR W (n + 1) : Q.R) : 𝕂) - ((Q.sig (psR W (n + 1)) : Q.R) : 𝕂) = _
      rw [sub_sig_coe, ψ_eq]
      have : ((n : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [map_div₀, map_mul, map_ofNat]
      push_cast
      have h' : ((n : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
  have hX : (PowerSeries.X : PowerSeries 𝕂) ≠ 0 := PowerSeries.X_ne_zero
  have hs : (PowerSeries.C Q.s : PowerSeries 𝕂) ≠ 0 := by
    intro h; exact s_ne_zero (PowerSeries.C_injective (h.trans (map_zero _).symm))
  have ha : PowerSeries.C (φq (Q.a : ℚ_[p])) = PowerSeries.C Q.s ^ 2 := by
    rw [← map_pow, Q.hs, ψ_eq]
  simp only [map_mul, map_sub, map_neg, map_pow, PowerSeries.map_C, ← derivative_map_q, ha,
    map_ofNat]
  apply mul_left_cancel₀ (mul_ne_zero hX hs)
  set SW := PowerSeries.mk (fun n => if n = 0 then 0 else ψ₂ (psR W n))
  set SV := PowerSeries.mk (fun n => if n = 0 then 0 else ψ₂ (psR (W.map Q.sig) n))
  have dA : ∂ ((PowerSeries.map φq (coordA W)) + PowerSeries.C Q.s * (PowerSeries.map φq (coordB W))) = ∂ (PowerSeries.map φq (coordA W)) + PowerSeries.C Q.s * ∂ (PowerSeries.map φq (coordB W)) := by
    rw [map_add, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
  have dB : ∂ ((PowerSeries.map φq (coordA W)) - PowerSeries.C Q.s * (PowerSeries.map φq (coordB W))) = ∂ (PowerSeries.map φq (coordA W)) - PowerSeries.C Q.s * ∂ (PowerSeries.map φq (coordB W)) := by
    rw [map_sub, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
  rw [dA] at gW
  rw [dB] at gV
  linear_combination (-((PowerSeries.map φq (coordA W)) + PowerSeries.C Q.s * (PowerSeries.map φq (coordB W))) *
      ((PowerSeries.map φq (coordA W)) - PowerSeries.C Q.s * (PowerSeries.map φq (coordB W)))) * hS +
    ((PowerSeries.map φq (coordA W)) - PowerSeries.C Q.s * (PowerSeries.map φq (coordB W))) * gW -
    ((PowerSeries.map φq (coordA W)) + PowerSeries.C Q.s * (PowerSeries.map φq (coordB W))) * gV

lemma cu_cv_of {x : Q.R} {u v : ℤ_[p]} (hx : (x : 𝕂) = ψ u + ψ v * Q.s) : Q.cu x = u ∧ Q.cv x = v :=
  Q.coord_unique ((Q.coord_spec x).symm.trans hx)

lemma coordA_zero {W : Polynomial Q.R} (hW : W.Monic) : PowerSeries.constantCoeff (coordA W) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coordA, PowerSeries.coeff_mk,
    coeff_zero_reverse, hW.leadingCoeff, (cu_cv_of (x := (1 : Q.R)) (u := 1) (v := 0) (by simp)).1]
  simp

lemma coordB_zero {W : Polynomial Q.R} (hW : W.Monic) : PowerSeries.constantCoeff (coordB W) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coordB, PowerSeries.coeff_mk,
    coeff_zero_reverse, hW.leadingCoeff, (cu_cv_of (x := (1 : Q.R)) (u := 1) (v := 0) (by simp)).2]
  simp

lemma norm_coord_le_of_mem_max {x : Q.R} (hx : x ∈ IsLocalRing.maximalIdeal Q.R) :
    ‖(Q.cu x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ∧ ‖(Q.cv x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  rw [Q.maximalIdeal_eq, ← pow_one (p : Q.R), Q.mem_span_pow_iff (Q.coord_spec x) 1, pow_one] at hx
  have h : ∀ z : ℤ_[p], (p : ℤ_[p]) ∣ z → ‖(z : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := fun z ⟨w, hw⟩ => by
    rw [hw, PadicInt.coe_mul, norm_mul, PadicInt.norm_coe, PadicInt.norm_p]
    calc (p : ℝ)⁻¹ * ‖(w : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (by positivity)
      _ = _ := mul_one _
  exact ⟨h _ hx.1, h _ hx.2⟩

lemma coord_lower_mem {W : Polynomial Q.R} (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    {n : ℕ} (hn : n ≠ 0) : W.reverse.coeff n ∈ IsLocalRing.maximalIdeal Q.R := by
  rw [coeff_reverse]
  by_cases h : n ≤ W.natDegree
  · rw [revAt_le h]; exact hW.mem (by omega)
  · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Ideal.zero_mem _

/-- **T2 applied at a conjugate pair**: `B ≡ 0 (mod p^μ)` ⇒ `L₀ ≡ −2B (mod p^{μ+1})`. -/
theorem conj_ell_congr (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {W : Polynomial Q.R}
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (hB : Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (coordB W)) :
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (ell0 W + 2 * coordB W) := by
  have ha : ‖(Q.a : ℚ_[p])‖ = 1 := by rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.1 Q.ha
  refine log_congr_conj hp2 hμ ha (coordA_zero hW.monic) (coordB_zero hW.monic) (fun n => ?_) hB ?_
    (conj_ell_eq hW.monic)
  · rw [map_sub, PowerSeries.coeff_one, coordA, PowerSeries.coeff_mk]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [if_pos rfl, coeff_zero_reverse, hW.monic.leadingCoeff,
        (cu_cv_of (x := (1 : Q.R)) (u := 1) (v := 0) (by simp)).1]; simp
    · rw [if_neg hn, sub_zero]; exact (norm_coord_le_of_mem_max (coord_lower_mem hW hn)).1
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ell0, PowerSeries.coeff_mk, if_pos rfl]

open Risch.JacK.Cp (OCp ι)

/-- **`λ` of a conjugate-pair disc** (zeros `W^N` from `𝒪₂`, poles `t^e`, `F(0) = 0`):
`λ = N Σₙ Fₙ Sₙ(W)`. -/
theorem lam_conj {δ : Cp.Disc p} (h : δ.Hyp) (hF0 : PowerSeries.constantCoeff δ.F = 0)
    {W : Polynomial Q.R} (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {N e : ℕ}
    (hZ : δ.Z = (W.map Q.κ₂) ^ N) (hD : δ.D = X ^ e) :
    Summable (fun n => PowerSeries.coeff n δ.F * ι (Q.κ₂ (psR W n))) ∧
    δ.lam = N * ∑' n, PowerSeries.coeff n δ.F * ι (Q.κ₂ (psR W n)) := by
  have hF := h.F_growth
  have hZd := h.Z_dist
  have hDd := h.D_dist
  rw [hZ] at hZd
  rw [hD] at hDd
  have hι : Function.Injective (ι (p := p)) := Subtype.val_injective
  obtain ⟨-, hr⟩ := Cp.res_mul_ps hZd hF (derivative ((W.map Q.κ₂) ^ N))
  obtain ⟨-, hr0⟩ := Cp.res_mul_ps hDd hF (derivative ((X : Polynomial (OCp p)) ^ e))
  have hps : ∀ n, ι (Risch.Jac.Padic.resP ((W.map Q.κ₂) ^ N) (X ^ n * derivative ((W.map Q.κ₂) ^ N))) =
      N * ι (Q.κ₂ (psR W n)) := by
    intro n
    rw [← psR, psR_pow_of_inj ι hι (hW.monic.map _), ← psR_map Q.κ₂ hW.monic, map_mul, map_natCast]
  have hps0 : ∀ n, PowerSeries.coeff n δ.F *
      ι (Risch.Jac.Padic.resP ((X : Polynomial (OCp p)) ^ e) (X ^ n * derivative (X ^ e))) = 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, zero_mul]
    · have : psR ((X : Polynomial (OCp p)) ^ e) n = 0 := by
        apply hι
        rw [map_zero, psR_map ι (monic_X_pow e), Polynomial.map_pow, map_X,
          ← rootPS_eq_psR (monic_X_pow e), rootPS, roots_X_pow, Multiset.map_nsmul,
          Multiset.map_singleton, zero_pow hn, Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero]
      rw [← psR, this, map_zero, mul_zero]
  simp only [hps] at hr
  simp only [hps0, tsum_zero] at hr0
  have hs' : Summable (fun n => PowerSeries.coeff n δ.F * ι (Q.κ₂ (psR W n))) := by
    have := (Cp.res_mul_ps (Q.dist_map hW) hF (derivative (W.map Q.κ₂))).1
    refine this.congr fun n => ?_
    rw [← psR, ← psR_map Q.κ₂ hW.monic]
  refine ⟨hs', ?_⟩
  rw [Cp.Disc.lam, hZ, hD, hr, hr0, sub_zero, ← tsum_mul_left]
  exact tsum_congr fun n => by ring

end Risch.JacK.O2
