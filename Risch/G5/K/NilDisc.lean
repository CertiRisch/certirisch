import Risch.G5.K.RedDefs
import Risch.G5.Base.EvQ
import Risch.JacK.DistRoots

/-!
# K0-3: ADR 0038 P3c part 2 (P8) over `K`: `nilPK` puts every conjugate in the open unit disc

`main`'s `G5.NilDisc` with `algebraMap ℚ 𝕂` replaced by `embσ σ₀` for an embedding `σ₀ : K →+* ℚ_[p]`
(amendment D, D-5's kind 1; class σ (kind 1)), and `aeval θ` by `eval₂ (embσ σ₀) θ` (D-3). The readings
`pIntK R`, `pZeroK R`, `polyIntK R`, `nilPK R` are the service's, so the statements that read them say
which embedding by `R.Realizes σ₀`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma norm_embσ (σ₀ : K →+* ℚ_[p]) (a : K) : ‖embσ σ₀ a‖ = ‖σ₀ a‖ := by
  rw [embσ, RingHom.comp_apply, norm_algebraMap']

end Padic

section Service

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}

local notation "𝕂" => PadicAlgCl R.p

lemma norm_le_one_of_pIntσ (hR : R.Realizes σ₀) (q : K) (h : pIntK R q = true) :
    ‖embσ σ₀ q‖ ≤ 1 := by
  rw [norm_embσ]; exact (hR.isInt_iff q).1 h

lemma norm_lt_one_of_pZeroσ (hR : R.Realizes σ₀) (q : K) (h : pZeroK R q = true) :
    ‖embσ σ₀ q‖ < 1 := by
  simp only [pZeroK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hi, hz⟩ := h
  have h1 := (hR.isInt_iff q).1 hi
  have hres := hR.res_eq q h1
  rw [hz] at hres
  set z : ℤ_[R.p] := ⟨σ₀ q, h1⟩ with hzdef
  have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[R.p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hres
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hm
  rw [norm_embσ]; exact hm

/-- A polynomial with `p`-integral coefficients is `≤ 1` on the closed unit disc. -/
lemma norm_eval₂_le_oneσ (hR : R.Realizes σ₀) (a : Poly K) (ha : polyIntK R a = true) (θ : 𝕂)
    (hθ : ‖θ‖ ≤ 1) : ‖(CPolynomial.toPoly a).eval₂ (embσ σ₀) θ‖ ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => ?_
  rw [norm_mul, norm_pow]
  have hc : pIntK R (a.coeff i) = true := by
    simp only [polyIntK, List.all_eq_true, List.mem_range] at ha
    exact ha i (by rw [CPolynomial.natDegree_toPoly]; exact Finset.mem_range.1 hi)
  rw [← CPolynomial.coeff_toPoly]
  calc ‖embσ σ₀ (a.coeff i)‖ * ‖θ‖ ^ i ≤ 1 * 1 :=
        mul_le_mul (norm_le_one_of_pIntσ R hR _ hc) (pow_le_one₀ (norm_nonneg _) hθ)
          (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- A polynomial with coefficients in `p·O` is `< 1` on the closed unit disc. -/
lemma norm_eval₂_lt_oneσ (hR : R.Realizes σ₀) (a : Poly K) (ha : polyZeroK R a = true) (θ : 𝕂)
    (hθ : ‖θ‖ ≤ 1) : ‖(CPolynomial.toPoly a).eval₂ (embσ σ₀) θ‖ < 1 := by
  rw [eval₂_eq_sum_range]
  rcases (Finset.range ((CPolynomial.toPoly a).natDegree + 1)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, norm_zero]; exact zero_lt_one
  obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun i => embσ σ₀ ((CPolynomial.toPoly a).coeff i) * θ ^ i)
  refine lt_of_le_of_lt hmax ?_
  rw [norm_mul, norm_pow]
  have hc : pZeroK R (a.coeff i) = true := by
    simp only [polyZeroK, List.all_eq_true, List.mem_range] at ha
    exact ha i (by rw [CPolynomial.natDegree_toPoly]; exact Finset.mem_range.1 hi)
  rw [← CPolynomial.coeff_toPoly]
  calc ‖embσ σ₀ (a.coeff i)‖ * ‖θ‖ ^ i ≤ ‖embσ σ₀ (a.coeff i)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hθ) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact norm_lt_one_of_pZeroσ R hR _ hc

/-- A root of a monic `p`-integral polynomial is integral. -/
lemma norm_le_one_of_rootσ (hR : R.Realizes σ₀) (μ : Poly K) (hm : (CPolynomial.toPoly μ).Monic)
    (hμ : polyIntK R μ = true) (θ : 𝕂) (hθ : (CPolynomial.toPoly μ).eval₂ (embσ σ₀) θ = 0) :
    ‖θ‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set M := CPolynomial.toPoly μ with hMdef
  set d := M.natDegree with hddef
  have hev : M.eval₂ (embσ σ₀) θ = θ ^ d + ∑ i ∈ Finset.range d, embσ σ₀ (M.coeff i) * θ ^ i := by
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range d, embσ σ₀ (M.coeff i) * θ ^ i‖ < ‖θ ^ d‖ := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · rw [hd, Finset.sum_range_zero, norm_zero, pow_zero, norm_one]; exact zero_lt_one
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range d) ⟨0, Finset.mem_range.2 hd⟩ (fun i => embσ σ₀ (M.coeff i) * θ ^ i)
    refine lt_of_le_of_lt hmax ?_
    rw [norm_mul, norm_pow, norm_pow]
    have hc : pIntK R (μ.coeff i) = true := by
      simp only [polyIntK, List.all_eq_true, List.mem_range] at hμ
      have hi' := Finset.mem_range.1 hi
      have : μ.natDegree = d := by rw [hddef, hMdef, CPolynomial.natDegree_toPoly]
      exact hμ i (by omega)
    have h1 : ‖embσ σ₀ (M.coeff i)‖ ≤ 1 := by
      rw [hMdef, ← CPolynomial.coeff_toPoly]; exact norm_le_one_of_pIntσ R hR _ hc
    calc ‖embσ σ₀ (M.coeff i)‖ * ‖θ‖ ^ i ≤ 1 * ‖θ‖ ^ i :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ < ‖θ‖ ^ d := by
          rw [one_mul]; exact pow_lt_pow_right₀ hgt (Finset.mem_range.1 hi)
  have heq : ‖M.eval₂ (embσ σ₀) θ‖ = ‖θ ^ d‖ :=
    Risch.JacK.norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hθ, norm_zero, norm_pow] at heq
  exact absurd heq.symm (pow_ne_zero _ (by linarith))

end Service

section Eval

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma eval₂_nredσ (σ₀ : K →+* ℚ_[p]) (μ a : Poly K) (hm : (CPolynomial.toPoly μ).Monic) (θ : 𝕂)
    (hθ : (CPolynomial.toPoly μ).eval₂ (embσ σ₀) θ = 0) :
    (CPolynomial.toPoly (nred μ a)).eval₂ (embσ σ₀) θ = (CPolynomial.toPoly a).eval₂ (embσ σ₀) θ := by
  rw [nred, toPoly_mod_monic hm, ← modByMonic_eq_mod _ hm, eval₂_modByMonic_eq_self_of_root hθ]

lemma eval₂_powModσ (σ₀ : K →+* ℚ_[p]) (μ a : Poly K) (hm : (CPolynomial.toPoly μ).Monic) (θ : 𝕂)
    (hθ : (CPolynomial.toPoly μ).eval₂ (embσ σ₀) θ = 0) :
    ∀ k, (CPolynomial.toPoly (powModK μ a k)).eval₂ (embσ σ₀) θ =
      (CPolynomial.toPoly a).eval₂ (embσ σ₀) θ ^ k
  | 0 => by rw [powModK, eval₂_nredσ σ₀ μ 1 hm θ hθ, CPolynomial.toPoly_one, eval₂_one, pow_zero]
  | k + 1 => by
    rw [powModK, eval₂_nredσ σ₀ _ _ hm θ hθ, CPolynomial.toPoly_mul, eval₂_mul,
      eval₂_powModσ σ₀ μ a hm θ hθ k, pow_succ]

end Eval

/-- **`nilPK` puts every conjugate in the open disc** (`main`'s `norm_lt_one_of_nilP`). -/
theorem norm_lt_one_of_nilPσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (μ a : Poly K) (h : nilPK R μ a = true) (θ : PadicAlgCl R.p)
    (hθ : (CPolynomial.toPoly μ).eval₂ (embσ σ₀) θ = 0) :
    ‖(CPolynomial.toPoly a).eval₂ (embσ σ₀) θ‖ < 1 := by
  simp only [nilPK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hlc, hμ⟩, ha⟩, hz⟩ := h
  have hm : (CPolynomial.toPoly μ).Monic := by
    rw [Monic, leadingCoeff, ← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hθ1 := norm_le_one_of_rootσ R hR μ hm hμ θ hθ
  have hpow := norm_eval₂_lt_oneσ R hR _ hz θ hθ1
  rw [eval₂_powModσ σ₀ μ _ hm θ hθ, eval₂_nredσ σ₀ μ a hm θ hθ, norm_pow] at hpow
  by_contra hge
  push Not at hge
  exact absurd hpow (not_lt.2 (one_le_pow₀ hge))

end Risch.G5.K
