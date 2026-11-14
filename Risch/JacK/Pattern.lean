import Risch.JacK.Defs
import Risch.JacK.Residue
import Risch.Jac.V8Model

/-!
# ADR 0027 T7: the kernel criterion is sound (Prop. 5.1; stage K4)

Part 1: the checker's arithmetic read in `𝕂 = ℚ̄_p`. `vnat`/`vq` are `padicValNat`/`padicValRat`;
rationals have norm `p^{−vq}` and `p`-integral ones reduce to `modP`; for `z ∈ ℚ(√d)` and an
embedding `σ` agreeing with `e`, the checker's reading `embQ e z = a + b·sk` is within
`‖b‖·p^{−k}` of `σ z`, so a resolved valuation is `σ z`'s and a reduction is `σ z`'s.
-/

open Polynomial Valued

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-! ## Valuations -/

lemma vnat_eq : ∀ (fuel n : ℕ), n ≤ fuel → vnat p fuel n = padicValNat p n := by
  intro fuel
  induction fuel with
  | zero => intro n hn; rw [Nat.le_zero.1 hn]; simp [vnat]
  | succ fuel ih =>
    intro n hn
    have hp2 : 2 ≤ p := hp.out.two_le
    simp only [vnat]
    split_ifs with h
    · obtain ⟨hn0, -, hmod⟩ := h
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨m, rfl⟩ := hdvd
      have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
      rw [Nat.mul_div_cancel_left m hp.out.pos, ih m (by
        have : m < p * m := by nlinarith [Nat.pos_of_ne_zero hm0]
        omega),
        padicValNat.mul hp.out.ne_zero hm0, padicValNat.self hp.out.one_lt]
    · push Not at h
      by_cases hn0 : n = 0
      · rw [hn0]; simp
      · have : ¬ p ∣ n := fun hd => h hn0 hp2 (Nat.mod_eq_zero_of_dvd hd)
        rw [padicValNat.eq_zero_of_not_dvd this]

lemma vq_eq (q : ℚ) : vq p q = padicValRat p q := by
  rw [vq, vnat_eq _ _ le_rfl, vnat_eq _ _ le_rfl, padicValRat_def]
  rfl

lemma norm_rat_K {q : ℚ} (hq : q ≠ 0) : ‖((q : ℚ) : 𝕂)‖ = (p : ℝ) ^ (-vq p q) := by
  rw [show ((q : ℚ) : 𝕂) = algebraMap ℚ_[p] 𝕂 (q : ℚ_[p]) by simp, norm_algebraMap',
    Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq, vq_eq]
  push_cast; rfl

/-- A `p`-integral rational, in `𝒪[𝕂]`, with residue `modP p q`. -/
lemma rat_integral {q : ℚ} (hq : pInt p q = true) :
    ∃ x : 𝒪[𝕂], (x : 𝕂) = (q : 𝕂) ∧ resK x = zmodK (modP p q) := by
  obtain ⟨z, hz, hzr⟩ := exists_ratInt' hq
  refine ⟨zpToO z, ?_, ?_⟩
  · rw [zpToO_coe, hz]; simp
  · rw [resK_zpToO, hzr]

/-! ## The embedding of `ℚ(√d)` -/

variable {d : ℚ} [Fact (¬ IsSquare d)]

lemma qf_decomp (z : QF d) : z = (z.re : QF d) + (z.im : QF d) * QF.ω d := by
  ext <;> simp [QF.ω]

lemma sigma_apply (σ : QF d →+* 𝕂) (z : QF d) :
    σ z = (z.re : 𝕂) + (z.im : 𝕂) * σ (QF.ω d) := by
  have h1 : σ (z.re : QF d) = (z.re : 𝕂) := map_ratCast σ z.re
  have h2 : σ (z.im : QF d) = (z.im : 𝕂) := map_ratCast σ z.im
  conv_lhs => rw [qf_decomp z]
  rw [map_add, map_mul, h1, h2]

lemma embQ_ofRat {e : PEmb} {z : QF d} (hz : z.im = 0) : embQ e z = z.re := by
  simp [embQ, hz]

/-- The reading error: `‖σ z − embQ e z‖ ≤ ‖b‖·p^{−k}`. -/
lemma sigma_sub_embQ (σ : QF d →+* 𝕂) {e : PEmb}
    (hσ : ‖σ (QF.ω d) - ((e.sk : ℚ) : 𝕂)‖ ≤ (p : ℝ) ^ (-(e.k : ℤ))) (z : QF d) :
    ‖σ z - ((embQ e z : ℚ) : 𝕂)‖ ≤ ‖((z.im : ℚ) : 𝕂)‖ * (p : ℝ) ^ (-(e.k : ℤ)) := by
  rw [sigma_apply, embQ]
  push_cast
  rw [show (z.re : 𝕂) + (z.im : 𝕂) * σ (QF.ω d) - ((z.re : 𝕂) + (z.im : 𝕂) * (e.sk : 𝕂)) =
    (z.im : 𝕂) * (σ (QF.ω d) - ((e.sk : ℚ) : 𝕂)) by push_cast; ring, norm_mul]
  exact mul_le_mul_of_nonneg_left hσ (norm_nonneg _)

/-- Ultrametric: `‖x − y‖ < ‖y‖ ⇒ ‖x‖ = ‖y‖`. -/
lemma norm_eq_of_sub_lt {x y : 𝕂} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  have h2 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  rw [norm_sub_rev] at h2
  rcases le_total ‖x - y‖ ‖y‖ with h3 | h3
  · rw [max_eq_right h3] at h1
    by_contra hne
    have : ‖x‖ < ‖y‖ := lt_of_le_of_ne h1 hne
    have := lt_of_le_of_lt h2 (max_lt h this)
    exact lt_irrefl _ this
  · exact absurd h (not_lt.2 h3)

/-- `σ` agrees with `e` at `z`: `z` is rational, or the embedding is precise to `p^{−k}`. -/
def AgreesAt (σ : QF d →+* 𝕂) (e : PEmb) (z : QF d) : Prop :=
  z.im = 0 ∨ ‖σ (QF.ω d) - ((e.sk : ℚ) : 𝕂)‖ ≤ (p : ℝ) ^ (-(e.k : ℤ))

lemma sigma_of_im_zero (σ : QF d →+* 𝕂) {z : QF d} (hz : z.im = 0) : σ z = ((z.re : ℚ) : 𝕂) := by
  rw [sigma_apply, hz]; simp

lemma norm_im_mul_le {z : QF d} (hz : z.im ≠ 0) (k : ℕ) :
    ‖((z.im : ℚ) : 𝕂)‖ * (p : ℝ) ^ (-(k : ℤ)) = (p : ℝ) ^ (-(vq p z.im + k)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [norm_rat_K hz, ← zpow_add₀ hp0.ne']; ring_nf

end Risch.JacK

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac

section AtE

variable {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [he : Fact (Nat.Prime e.p)]

/-- **A resolved reading is `σ z`'s norm.** -/
lemma resolved_norm (σ : QF d →+* PadicAlgCl e.p) {z : QF d} (hag : AgreesAt σ e z)
    (hres : resolved e z = true) (hz : z ≠ 0) :
    ‖σ z‖ = (e.p : ℝ) ^ (-vq e.p (embQ e z)) := by
  have hp1 : (1 : ℝ) < e.p := by exact_mod_cast he.out.one_lt
  by_cases him : z.im = 0
  · rw [sigma_of_im_zero σ him, embQ_ofRat him]
    have hre : z.re ≠ 0 := by
      intro h0; exact hz (QuadraticAlgebra.ext h0 him)
    exact norm_rat_K hre
  · simp only [resolved, Bool.or_eq_true, beq_iff_eq, him, false_or, Bool.and_eq_true,
      bne_iff_ne, ne_eq, decide_eq_true_eq] at hres
    obtain ⟨hne, hlt⟩ := hres
    have hprec := hag.resolve_left him
    have herr := sigma_sub_embQ σ hprec z
    rw [norm_im_mul_le him] at herr
    rw [← norm_rat_K hne]
    refine norm_eq_of_sub_lt (lt_of_le_of_lt herr ?_)
    rw [norm_rat_K hne]
    exact zpow_lt_zpow_right₀ hp1 (by omega)

/-- **A successful reduction is `σ z`'s residue.** -/
lemma redEmb_spec (σ : QF d →+* PadicAlgCl e.p) {z : QF d} (hag : AgreesAt σ e z)
    {r : ZMod e.p} (h : redEmb e z = some r) :
    ∃ x : 𝒪[PadicAlgCl e.p], (x : PadicAlgCl e.p) = σ z ∧ resK x = zmodK r := by
  simp only [redEmb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  split_ifs at h with hc
  cases h
  obtain ⟨hpi, hprec⟩ := hc
  obtain ⟨x0, hx0, hr0⟩ := rat_integral hpi
  by_cases him : z.im = 0
  · refine ⟨x0, ?_, hr0⟩
    rw [hx0, sigma_of_im_zero σ him, embQ_ofRat him]
  · have hk := hprec.resolve_left him
    have herr := sigma_sub_embQ σ (hag.resolve_left him) z
    rw [norm_im_mul_le him] at herr
    have hp1 : (1 : ℝ) < e.p := by exact_mod_cast he.out.one_lt
    have hsmall : ‖σ z - (x0 : PadicAlgCl e.p)‖ < 1 := by
      rw [hx0]
      refine lt_of_le_of_lt herr ?_
      exact zpow_lt_one_of_neg₀ hp1 (by omega)
    have hmem : σ z ∈ 𝒪[PadicAlgCl e.p] := by
      rw [mem_integer_iff']
      have h1 := (mem_integer_iff' _).1 x0.2
      have := IsUltrametricDist.norm_add_le_max (σ z - x0) (x0 : PadicAlgCl e.p)
      rw [sub_add_cancel] at this
      exact this.trans (max_le hsmall.le h1)
    refine ⟨⟨σ z, hmem⟩, rfl, ?_⟩
    rw [← hr0, resK_eq_iff]
    exact hsmall

end AtE

end Risch.JacK
