import Risch.JacK.Pattern

/-!
# ADR 0027 K6 (F9): readings at a precise enough embedding

At an embedding `e` that agrees with `σ` to `p^{−k}`, for `k` large enough (depending on `z`):
`vEmb e z` resolves to `σ z`'s valuation (`vEmb_eq_some`) and `redEmb e z` succeeds for integral
`σ z` (`redEmb_isSome`). `eventually_prec` gives the threshold.
-/

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac

section Fixed

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma pInt_of_vq_nonneg {q : ℚ} (h : 0 ≤ vq p q) : pInt p q = true := by
  rw [pInt_iff]
  intro hd
  rw [vq_eq, padicValRat_def] at h
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro hn
    have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.1 hn
    exact Nat.not_coprime_of_dvd_of_dvd hp.out.one_lt h1 hd q.reduced
  rw [padicValInt.eq_zero_of_not_dvd hnum] at h
  have := one_le_padicValNat_of_dvd (p := p) q.den_nz hd
  omega

lemma pInt_of_norm_le {q : ℚ} (h : ‖((q : ℚ) : 𝕂)‖ ≤ 1) : pInt p q = true := by
  by_cases hq : q = 0
  · rw [hq, pInt_iff]; simp [hp.out.one_lt.ne']
  · rw [norm_rat_K hq] at h
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    refine pInt_of_vq_nonneg ?_
    by_contra hlt
    push Not at hlt
    have : (1 : ℝ) < (p : ℝ) ^ (-vq p q) := one_lt_zpow₀ hp1 (by omega)
    linarith

variable {d : ℚ} [Fact (¬ IsSquare d)]

/-- **The threshold**: for `k` large enough, `z` is read precisely. -/
lemma eventually_prec (σ : QF d →+* 𝕂) (z : QF d) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    z.im = 0 ∨ (1 ≤ vq p z.im + k ∧ (z ≠ 0 → ‖((z.im : ℚ) : 𝕂)‖ * (p : ℝ) ^ (-(k : ℤ)) < ‖σ z‖)) := by
  by_cases him : z.im = 0
  · exact ⟨0, fun _ _ => Or.inl him⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_cases hz : z = 0
  · refine ⟨(1 - vq p z.im).toNat, fun k hk => Or.inr ⟨by omega, fun h => absurd hz h⟩⟩
  have hσ : 0 < ‖σ z‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hz)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖((z.im : ℚ) : 𝕂)‖ / ‖σ z‖) hp1
  refine ⟨max n (1 - vq p z.im).toNat, fun k hk => Or.inr ⟨by omega, fun _ => ?_⟩⟩
  have hpk : (p : ℝ) ^ (-(k : ℤ)) ≤ ((p : ℝ) ^ n)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1.le (by omega))
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  calc ‖((z.im : ℚ) : 𝕂)‖ * (p : ℝ) ^ (-(k : ℤ)) ≤ ‖((z.im : ℚ) : 𝕂)‖ * ((p : ℝ) ^ n)⁻¹ :=
        mul_le_mul_of_nonneg_left hpk (norm_nonneg _)
    _ < ‖σ z‖ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
        rw [div_lt_iff₀ hσ] at hn
        linarith [mul_comm (‖σ z‖) ((p : ℝ) ^ n)]

end Fixed

section AtE

variable {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [he : Fact (Nat.Prime e.p)]

/-- **`vEmb` resolves** at a precise enough embedding. -/
lemma vEmb_eq_some (σ : QF d →+* PadicAlgCl e.p) {z : QF d} (hz : z ≠ 0) (hag : AgreesAt σ e z)
    (hk : z.im = 0 ∨ ‖((z.im : ℚ) : PadicAlgCl e.p)‖ * (e.p : ℝ) ^ (-(e.k : ℤ)) < ‖σ z‖) :
    ∃ v, vEmb e z = some v ∧ ‖σ z‖ = (e.p : ℝ) ^ (-v) := by
  have hp1 : (1 : ℝ) < e.p := by exact_mod_cast he.out.one_lt
  have hres : resolved e z = true := by
    rcases hk with him | hlt
    · simp [resolved, him]
    · by_cases him : z.im = 0
      · simp [resolved, him]
      have herr := sigma_sub_embQ σ (hag.resolve_left him) z
      have hq : ‖((embQ e z : ℚ) : PadicAlgCl e.p)‖ = ‖σ z‖ := by
        refine norm_eq_of_sub_lt ?_
        rw [norm_sub_rev]; exact lt_of_le_of_lt herr hlt
      have hσ0 : σ z ≠ 0 := (map_ne_zero σ).2 hz
      have hq0 : embQ e z ≠ 0 := by
        intro h0
        rw [h0, Rat.cast_zero, norm_zero] at hq
        exact hσ0 (norm_eq_zero.1 hq.symm)
      simp only [resolved, Bool.or_eq_true, beq_iff_eq, him, false_or, Bool.and_eq_true,
        bne_iff_ne, ne_eq, hq0, not_false_eq_true, decide_eq_true_eq, true_and]
      rw [norm_im_mul_le him, ← hq, norm_rat_K hq0] at hlt
      have := (zpow_lt_zpow_iff_right₀ hp1).1 hlt
      omega
  refine ⟨vq e.p (embQ e z), ?_, resolved_norm σ hag hres hz⟩
  simp [vEmb, hz, hres]

/-- **`redEmb` succeeds** on an integral value at a precise enough embedding. -/
lemma redEmb_isSome (σ : QF d →+* PadicAlgCl e.p) {z : QF d} (hag : AgreesAt σ e z)
    (hz1 : ‖σ z‖ ≤ 1) (hk : z.im = 0 ∨ 1 ≤ vq e.p z.im + e.k) : ∃ r, redEmb e z = some r := by
  have hp1 : (1 : ℝ) < e.p := by exact_mod_cast he.out.one_lt
  have hpi : pInt e.p (embQ e z) = true := by
    refine pInt_of_norm_le ?_
    by_cases him : z.im = 0
    · rw [embQ_ofRat him, ← sigma_of_im_zero σ him]; exact hz1
    · have herr := sigma_sub_embQ σ (hag.resolve_left him) z
      rw [norm_im_mul_le him] at herr
      have hsm : (e.p : ℝ) ^ (-(vq e.p z.im + e.k)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ hp1.le (by have := hk.resolve_left him; omega)
      have := IsUltrametricDist.norm_add_le_max (σ z) (((embQ e z : ℚ) : PadicAlgCl e.p) - σ z)
      rw [add_sub_cancel] at this
      rw [norm_sub_rev] at herr
      exact this.trans (max_le hz1 (herr.trans hsm))
  refine ⟨modP e.p (embQ e z), ?_⟩
  simp only [redEmb, hpi, Bool.true_and]
  rw [if_pos]
  rcases hk with h | h
  · simp [h]
  · simp [h]

end AtE

end Risch.JacK
