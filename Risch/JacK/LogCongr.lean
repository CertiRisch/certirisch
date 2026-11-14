import Risch.JacK.Defs
import Risch.Jac.Disc.TinyAbel

/-!
# ADR 0027 T1: the log congruence (Lemma L; stage K1)

T1 (signed off 2026-11-14 with K0–K5; ADR 0027 Appendix A, verbatim statement): for odd `p`,
`P ≡ Q ≡ 1 (mod p)` with `P − Q ≡ 0 (mod p^μ)`, the power series `L` with `L(0) = 0` and
`P Q L′ = −(P′ Q − P Q′)` (that is, `L = −log(P/Q)`) satisfies `L ≡ −(P − Q) (mod p^{μ+1})`
coefficientwise. Ported from the spike (`spike/torsion-complete` `lean/LogCongr.lean`, reviewed with
THEOREM-K): no logarithm is defined; `L` is compared with the truncated series
`Σ_{j<J} (−1)^j h^{j+1}/(j+1)`, `h = P/Q − 1`, through derivatives, and the `j ≥ 2` terms are bounded
by `‖1/(j+1)‖ ≤ p^{j−1}` (odd `p`). The `Bdd` calculus is the library's (`Risch/Jac/Disc/TinyAbel.lean`).
-/

open PowerSeries Risch.Jac.Padic

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PSQ" => PowerSeries ℚ_[p]
local notation "∂" => PowerSeries.derivative

lemma bdd_mono {r s : ℝ} {A : PSQ} (hA : Bdd r A) (h : r ≤ s) : Bdd s A := fun n => (hA n).trans h

/-- The inverse of `Q ≡ 1 (mod p)` is `≡ 1 (mod p)`. -/
lemma bdd_inv {Q : PSQ} (hQ0 : constantCoeff Q = 1) (hQ : Bdd (p : ℝ)⁻¹ (Q - 1)) :
    ∀ n, ‖coeff n Q⁻¹‖ ≤ (if n = 0 then 1 else (p : ℝ)⁻¹) := by
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · rw [hQ0]; simp
    · rw [hQ0, inv_one, neg_one_mul, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp0 (fun x hx => ?_)
      split_ifs with hlt
      · have hx1 : x.1 ≠ 0 := by
          intro h0; have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega
        have h1 : ‖coeff x.1 Q‖ ≤ (p : ℝ)⁻¹ := by
          have := hQ x.1; rwa [map_sub, coeff_one, if_neg hx1, sub_zero] at this
        have h2 : ‖coeff x.2 Q⁻¹‖ ≤ 1 := (ih x.2 hlt).trans (by split_ifs <;> simp [hp1])
        rw [norm_mul]
        calc ‖coeff x.1 Q‖ * ‖coeff x.2 Q⁻¹‖ ≤ (p : ℝ)⁻¹ * 1 :=
              mul_le_mul h1 h2 (norm_nonneg _) hp0
          _ = _ := mul_one _
      · simp [hp0]

lemma bdd_inv_one {Q : PSQ} (hQ0 : constantCoeff Q = 1) (hQ : Bdd (p : ℝ)⁻¹ (Q - 1)) :
    Risch.Jac.Padic.Bdd 1 Q⁻¹ := fun n => (bdd_inv hQ0 hQ n).trans (by
  split_ifs
  · rfl
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))

lemma bdd_inv_sub_one {Q : PSQ} (hQ0 : constantCoeff Q = 1) (hQ : Bdd (p : ℝ)⁻¹ (Q - 1)) :
    Bdd (p : ℝ)⁻¹ (Q⁻¹ - 1) := fun n => by
  have := bdd_inv hQ0 hQ n
  rw [map_sub, coeff_one]
  split_ifs at this ⊢ with hn
  · subst hn; rw [coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv, hQ0]; simp
  · rwa [sub_zero]

/-- `k < 3^(k-1)` for `k ≥ 2`. -/
lemma lt_three_pow (k : ℕ) (hk : 2 ≤ k) : k < 3 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; omega

/-- For odd `p` and `k ≥ 2`, `‖(k : ℚ_p)⁻¹‖ ≤ p^(k-2)`. -/
lemma norm_inv_natCast_le (hp2 : p ≠ 2) (k : ℕ) (hk : 2 ≤ k) :
    ‖((k : ℚ_[p]))⁻¹‖ ≤ (p : ℝ) ^ ((k : ℤ) - 2) := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨v, c, hc, hkc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 p hp.out.one_lt.ne'
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hv : v + 2 ≤ k := by
    have h1 : p ^ v ≤ k := Nat.le_of_dvd (by omega) ⟨c, hkc⟩
    have h2 : 3 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp3 v
    have h3 := lt_three_pow k hk
    by_contra hcon
    have : 3 ^ (k - 1) ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcn : ‖(c : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hc)
  have hkn : ‖(k : ℚ_[p])‖ = (p : ℝ) ^ (-(v : ℤ)) := by
    rw [hkc]; push_cast; rw [norm_mul, hcn, mul_one, Padic.norm_p_pow]
  rw [norm_inv, hkn, ← zpow_neg, neg_neg]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

/-- **T1 (Lemma L; proved in scratch, `lean/LogCongr.lean`).** `L = −log(P/Q) ≡ −(P − Q)
(mod p^{μ+1})` for `P ≡ Q ≡ 1 (mod p)`, `P − Q ≡ 0 (mod p^μ)`, `p` odd. -/
theorem log_congr (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {P Q L : PSQ}
    (hP0 : PowerSeries.constantCoeff P = 1) (hQ0 : PowerSeries.constantCoeff Q = 1)
    (hQ : Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (Q - 1))
    (hδ : Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (P - Q))
    (hL0 : PowerSeries.constantCoeff L = 0) (hL : P * Q * ∂ L = -(∂ P * Q - P * ∂ Q)) :
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (L + (P - Q)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set δ := P - Q with hδdef
  set I := Q⁻¹ with hIdef
  have hQI : Q * I = 1 := PowerSeries.mul_inv_cancel Q (by rw [hQ0]; exact one_ne_zero)
  set h := δ * I with hhdef
  have hPI : P * I = 1 + h := by rw [hhdef, hδdef, sub_mul, hQI]; ring
  have hI1 := bdd_inv_one hQ0 hQ
  have hIs := bdd_inv_sub_one hQ0 hQ
  have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-(μ : ℤ)) := zpow_nonneg hp0.le _
  have hh : Bdd ((p : ℝ) ^ (-(μ : ℤ))) h := by
    have := hδ.mul hI1 hr; rwa [mul_one] at this
  -- `h - δ = δ (I - 1)` is one power of `p` smaller
  have hhδ : Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (h - δ) := by
    have e : h - δ = δ * (I - 1) := by rw [hhdef]; ring
    rw [e]
    have := hδ.mul hIs hr
    refine bdd_mono this (le_of_eq ?_)
    rw [zpow_neg, zpow_neg, zpow_add₀ hp0.ne', zpow_one, mul_inv]
  have hh0 : constantCoeff h = 0 := by
    rw [hhdef, map_mul, hδdef, map_sub, hP0, hQ0, sub_self, zero_mul]
  -- the derivative identity `(1 + h) L' = -h'`
  have hdI : ∂ I = -(I ^ 2 * ∂ Q) := by
    have e := congrArg ∂ hQI
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
    linear_combination I * e - (∂ I) * hQI
  have hdh : ∂ h = I ^ 2 * (∂ P * Q - P * ∂ Q) := by
    have : h = P * I - 1 := by rw [hPI]; ring
    rw [this, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdI]
    linear_combination (-(∂ P) * I) * hQI
  have key : (1 + h) * ∂ L = -∂ h := by
    rw [← hPI, hdh]
    linear_combination (I ^ 2) * hL + (-(∂ L) * P * I) * hQI
  -- the truncated logarithm `G J = ∑_{j<J} (-1)^j h^(j+1) / (j+1)`
  let c : ℕ → ℚ_[p] := fun j => (-1) ^ j * ((j : ℚ_[p]) + 1)⁻¹
  let G : ℕ → PSQ := fun J => ∑ j ∈ Finset.range J, PowerSeries.C (c j) * h ^ (j + 1)
  have hdG : ∀ J, ∂ (G J) = (∑ j ∈ Finset.range J, (-h) ^ j) * ∂ h := by
    intro J
    simp only [G, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_C, smul_zero,
      add_zero, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    have hj : ((j : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have : (PowerSeries.C (c j) : PSQ) * (((j + 1 : ℕ) : PSQ)) = PowerSeries.C ((-1) ^ j) := by
      rw [show (((j + 1 : ℕ) : PSQ)) = PowerSeries.C ((j : ℚ_[p]) + 1) by simp, ← map_mul]
      congr 1; simp only [c]; field_simp
    rw [neg_pow]
    calc PowerSeries.C (c j) * (((j + 1 : ℕ) : PSQ) * (h ^ j * ∂ h))
        = (PowerSeries.C (c j) * (((j + 1 : ℕ) : PSQ))) * h ^ j * ∂ h := by ring
      _ = _ := by rw [this]; simp [map_pow]
  have hG0 : ∀ J, constantCoeff (G J) = 0 := by
    intro J; simp only [G, map_sum, map_mul, map_pow, hh0]; simp
  -- `L + G J` vanishes to order `J + 1`
  have hvan : ∀ J n, n ≤ J → coeff n (L + G J) = 0 := by
    intro J n hn
    have e1 : (1 + h) * ∂ (L + G J) = -(∂ h * (-h) ^ J) := by
      rw [map_add, mul_add, key, hdG]
      have g := mul_neg_geom_sum (-h) J
      rw [sub_neg_eq_add] at g
      linear_combination (∂ h) * g
    have hu : (1 + h) * (1 + h)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [map_add, map_one, hh0]; simp)
    have e2 : ∂ (L + G J) = -((1 + h)⁻¹ * (∂ h * (-h) ^ J)) := by
      linear_combination (1 + h)⁻¹ * e1 - (∂ (L + G J)) * hu
    have hX : PowerSeries.X ^ J ∣ ∂ (L + G J) := by
      rw [e2]
      have : PowerSeries.X ∣ -h := (dvd_neg).2 (PowerSeries.X_dvd_iff.2 hh0)
      exact (dvd_neg).2 (Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd this J) _) _)
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff, map_add, hL0, hG0]; simp
    · have := (PowerSeries.X_pow_dvd_iff.1 hX) n (by omega)
      rw [PowerSeries.coeff_derivative] at this
      have hn1 : ((n : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact (mul_eq_zero.1 this).resolve_right hn1
  -- the estimate
  intro n
  have hLn : coeff n L = -coeff n (G n) := by
    have := hvan n n le_rfl; rw [map_add] at this; linear_combination this
  rw [map_add, hLn]
  have hsplit : -coeff n (G n) + coeff n δ =
      -(coeff n (h - δ)) - ∑ j ∈ (Finset.range n).filter (fun j => j ≠ 0),
        c j * coeff n (h ^ (j + 1)) := by
    simp only [G, map_sum, coeff_C_mul, map_sub]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Finset.range_zero, Finset.sum_empty, Finset.filter_empty,
        coeff_zero_eq_constantCoeff, hh0]
      ring
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun j => j ≠ 0)]
      have h0 : (Finset.range n).filter (fun j => ¬ j ≠ 0) = {0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, not_not]
        constructor
        · intro hj; exact hj.2
        · intro hj; exact ⟨by omega, hj⟩
      rw [h0, Finset.sum_singleton]
      simp [c]; ring
  rw [hsplit]
  have hbound : (0 : ℝ) ≤ ((p : ℝ) ^ (-((μ : ℤ) + 1))) := zpow_nonneg hp0.le _
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_neg]; exact hhδ n
  · rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbound (fun j hj => ?_)
    have hj0 : j ≠ 0 := (Finset.mem_filter.1 hj).2
    have hc : ‖c j‖ ≤ (p : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 2) := by
      simp only [c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := norm_inv_natCast_le hp2 (j + 1) (by omega)
      push_cast at this ⊢; exact this
    have hpow := hh.pow hr (j + 1) n
    rw [norm_mul]
    calc ‖c j‖ * ‖coeff n (h ^ (j + 1))‖
        ≤ (p : ℝ) ^ (((j + 1 : ℕ) : ℤ) - 2) * ((p : ℝ) ^ (-(μ : ℤ))) ^ (j + 1) :=
          mul_le_mul hc hpow (norm_nonneg _) (zpow_nonneg hp0.le _)
      _ = (p : ℝ) ^ ((((j + 1 : ℕ) : ℤ) - 2) + (-(μ : ℤ)) * ((j + 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp0.ne']
      _ ≤ (p : ℝ) ^ (-((μ : ℤ) + 1)) := by
          refine zpow_le_zpow_right₀ hp1 ?_
          have : (1 : ℤ) ≤ j := by omega
          have : (1 : ℤ) ≤ μ := by exact_mod_cast hμ
          push_cast; nlinarith


/-- **T2 (Lemma L, conjugate pairs; review M-2).** With `P = A + √a B`, `Q = A − √a B` (`a` a unit,
a non-square): `L₀ = −log(P/Q)/√a ≡ −2B (mod p^{μ+1})`, stated over `ℚ_p` only. -/
theorem log_congr_conj (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {a : ℚ_[p]} (ha : ‖a‖ = 1)
    {A B L : PSQ} (hA0 : PowerSeries.constantCoeff A = 1) (hB0 : PowerSeries.constantCoeff B = 0)
    (hA : Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (A - 1))
    (hB : Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) B)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : (A ^ 2 - PowerSeries.C a * B ^ 2) * ∂ L = -2 * (A * ∂ B - B * ∂ A)) :
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (L + 2 * B) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set I := A⁻¹ with hIdef
  have hAI : A * I = 1 := PowerSeries.mul_inv_cancel A (by rw [hA0]; exact one_ne_zero)
  set h := B * I with hhdef
  have hI1 := bdd_inv_one hA0 hA
  have hIs := bdd_inv_sub_one hA0 hA
  have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-(μ : ℤ)) := zpow_nonneg hp0.le _
  have hh : Bdd ((p : ℝ) ^ (-(μ : ℤ))) h := by
    have := hB.mul hI1 hr; rwa [mul_one] at this
  -- `h − B = B (I − 1)` is one power of `p` smaller
  have hhB : Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (h - B) := by
    have e : h - B = B * (I - 1) := by rw [hhdef]; ring
    rw [e]
    refine bdd_mono (hB.mul hIs hr) (le_of_eq ?_)
    rw [zpow_neg, zpow_neg, zpow_add₀ hp0.ne', zpow_one, mul_inv]
  have hh0 : PowerSeries.constantCoeff h = 0 := by
    rw [hhdef, map_mul, hB0, zero_mul]
  -- the derivative identity `(1 − a h²) L′ = −2 h′`
  have hdI : ∂ I = -(I ^ 2 * ∂ A) := by
    have e := congrArg ∂ hAI
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
    linear_combination I * e - (∂ I) * hAI
  have hdh : ∂ h = I ^ 2 * (∂ B * A - B * ∂ A) := by
    rw [hhdef, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdI]
    linear_combination (-(∂ B) * I) * hAI
  have key : (1 - PowerSeries.C a * h ^ 2) * ∂ L = -2 * ∂ h := by
    rw [hdh]
    have e1 : (1 - PowerSeries.C a * h ^ 2) = I ^ 2 * (A ^ 2 - PowerSeries.C a * B ^ 2) := by
      rw [hhdef]; linear_combination (-(A * I) - 1) * hAI
    rw [e1]
    linear_combination (I ^ 2) * hL
  -- the truncated `artanh`: `G J = Σ_{j<J} a^j h^(2j+1)/(2j+1)`
  let c : ℕ → ℚ_[p] := fun j => a ^ j * ((2 * j + 1 : ℕ) : ℚ_[p])⁻¹
  let G : ℕ → PSQ := fun J => ∑ j ∈ Finset.range J, PowerSeries.C (c j) * h ^ (2 * j + 1)
  have hdG : ∀ J, ∂ (G J) = (∑ j ∈ Finset.range J, (PowerSeries.C a * h ^ 2) ^ j) * ∂ h := by
    intro J
    simp only [G, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_C, smul_zero,
      add_zero, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    have hj : ((2 * j + 1 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * j)
    have : (PowerSeries.C (c j) : PSQ) * (((2 * j + 1 : ℕ) : PSQ)) = PowerSeries.C (a ^ j) := by
      rw [show (((2 * j + 1 : ℕ) : PSQ)) = PowerSeries.C (((2 * j + 1 : ℕ) : ℚ_[p])) from
        (map_natCast (PowerSeries.C (R := ℚ_[p])) (2 * j + 1)).symm, ← map_mul]
      congr 1; simp only [c]; rw [mul_assoc, inv_mul_cancel₀ hj, mul_one]
    calc PowerSeries.C (c j) * (((2 * j + 1 : ℕ) : PSQ) * (h ^ (2 * j) * ∂ h))
        = (PowerSeries.C (c j) * (((2 * j + 1 : ℕ) : PSQ))) * h ^ (2 * j) * ∂ h := by ring
      _ = _ := by rw [this, map_pow]; ring
  have hG0 : ∀ J, PowerSeries.constantCoeff (G J) = 0 := by
    intro J; simp only [G, map_sum, map_mul, map_pow, hh0]; simp
  -- `L + 2 G J` vanishes to order `2J + 1`
  have hvan : ∀ J n, n ≤ J → PowerSeries.coeff n (L + 2 * G J) = 0 := by
    intro J n hn
    have e1 : (1 - PowerSeries.C a * h ^ 2) * ∂ (L + 2 * G J) =
        -(2 * ∂ h * (PowerSeries.C a * h ^ 2) ^ J) := by
      have h2 : ∂ (2 : PSQ) = 0 := by
        rw [show (2 : PSQ) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
      rw [map_add, Derivation.leibniz, h2, smul_zero, add_zero, smul_eq_mul, mul_add, key, hdG]
      have g := mul_neg_geom_sum (PowerSeries.C a * h ^ 2) J
      linear_combination (2 * ∂ h) * g
    have hu : (1 - PowerSeries.C a * h ^ 2) * (1 - PowerSeries.C a * h ^ 2)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [map_sub, map_one, map_mul, map_pow, hh0]; simp)
    have e2 : ∂ (L + 2 * G J) =
        -((1 - PowerSeries.C a * h ^ 2)⁻¹ * (2 * ∂ h * (PowerSeries.C a * h ^ 2) ^ J)) := by
      linear_combination (1 - PowerSeries.C a * h ^ 2)⁻¹ * e1 - (∂ (L + 2 * G J)) * hu
    have hX : PowerSeries.X ^ J ∣ ∂ (L + 2 * G J) := by
      rw [e2]
      have hXh : PowerSeries.X ∣ PowerSeries.C a * h ^ 2 :=
        Dvd.dvd.mul_left (dvd_pow (PowerSeries.X_dvd_iff.2 hh0) two_ne_zero) _
      exact (dvd_neg).2 (Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hXh J) _) _)
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff, map_add, hL0, map_mul, hG0]; simp
    · have := (PowerSeries.X_pow_dvd_iff.1 hX) n (by omega)
      rw [PowerSeries.coeff_derivative] at this
      have hn1 : ((n : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact (mul_eq_zero.1 this).resolve_right hn1
  -- the estimate
  intro n
  have hLn : coeff n L = -(2 * coeff n (G n)) := by
    have := hvan n n le_rfl
    rw [map_add, (map_ofNat (PowerSeries.C (R := ℚ_[p])) 2).symm, coeff_C_mul] at this
    linear_combination this
  have hsplit : coeff n (L + 2 * B) =
      -(2 * coeff n (h - B)) - 2 * ∑ j ∈ (Finset.range n).filter (fun j => j ≠ 0),
        c j * coeff n (h ^ (2 * j + 1)) := by
    rw [map_add, hLn, (map_ofNat (PowerSeries.C (R := ℚ_[p])) 2).symm, coeff_C_mul]
    simp only [G, map_sum, coeff_C_mul, map_sub]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Finset.range_zero, Finset.sum_empty, Finset.filter_empty,
        coeff_zero_eq_constantCoeff, hh0, hB0]
      ring
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun j => j ≠ 0)]
      have h0 : (Finset.range n).filter (fun j => ¬ j ≠ 0) = {0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, not_not]
        constructor
        · intro hj; exact hj.2
        · intro hj; exact ⟨by omega, hj⟩
      rw [h0, Finset.sum_singleton]
      simp [c]; ring
  rw [hsplit]
  have hbound : (0 : ℝ) ≤ ((p : ℝ) ^ (-((μ : ℤ) + 1))) := zpow_nonneg hp0.le _
  have h2n : ‖(2 : ℚ_[p])‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_natCast_le_one ℚ_[p] 2)
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_neg, norm_mul]
    calc ‖(2 : ℚ_[p])‖ * ‖coeff n (h - B)‖ ≤ 1 * (p : ℝ) ^ (-((μ : ℤ) + 1)) :=
          mul_le_mul h2n (hhB n) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [norm_neg, norm_mul]
    refine (mul_le_mul h2n (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbound
      (fun j hj => ?_)) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have hj0 : j ≠ 0 := (Finset.mem_filter.1 hj).2
    have hc : ‖c j‖ ≤ (p : ℝ) ^ (((2 * j + 1 : ℕ) : ℤ) - 2) := by
      simp only [c, norm_mul, norm_pow, ha, one_pow, one_mul]
      exact norm_inv_natCast_le hp2 (2 * j + 1) (by omega)
    have hpow := hh.pow hr (2 * j + 1) n
    rw [norm_mul]
    calc ‖c j‖ * ‖coeff n (h ^ (2 * j + 1))‖
        ≤ (p : ℝ) ^ (((2 * j + 1 : ℕ) : ℤ) - 2) * ((p : ℝ) ^ (-(μ : ℤ))) ^ (2 * j + 1) :=
          mul_le_mul hc hpow (norm_nonneg _) (zpow_nonneg hp0.le _)
      _ = (p : ℝ) ^ ((((2 * j + 1 : ℕ) : ℤ) - 2) + (-(μ : ℤ)) * ((2 * j + 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp0.ne']
      _ ≤ (p : ℝ) ^ (-((μ : ℤ) + 1)) := by
          refine zpow_le_zpow_right₀ hp1 ?_
          have : (1 : ℤ) ≤ j := by omega
          have : (1 : ℤ) ≤ μ := by exact_mod_cast hμ
          push_cast; nlinarith

end Risch.JacK
