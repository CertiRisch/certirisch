import Risch.G5.K.DiscRoots
import Risch.G5.K.GoodPrime
import Risch.G5.K.Internal
import Risch.G5.Base.SheetInt

/-!
# K0-3: ADR 0038 P3c part 8 over `K`: the sheet expansion is integral

`main`'s `G5.SheetInt` with `algebraMap ℚ ℚ_[p]` replaced by an embedding `σ₀ : K →+* ℚ_[p]`
(class σ (kind 1)); the readings `pIntK R`, `polyIntK R`, `goodRed5K R` are the service's, read
through `R.Realizes σ₀`. The lemmas over `ℚ_[p]` (`intPS_coe`, `IntP` and its closure lemmas,
`intP_shift`) are `main`'s, reused (`Risch.G5`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}

lemma norm_rat_le_one_of_pIntσ (hR : R.Realizes σ₀) (q : K) (h : pIntK R q = true) :
    ‖σ₀ q‖ ≤ 1 :=
  (hR.isInt_iff q).1 h

lemma norm_coeff_map_leσ (hR : R.Realizes σ₀) (a : Poly K) (ha : polyIntK R a = true) (i : ℕ) :
    ‖((CPolynomial.toPoly a).map σ₀).coeff i‖ ≤ 1 := by
  rw [coeff_map]
  by_cases hi : i ≤ a.natDegree
  · have hc : pIntK R (a.coeff i) = true := by
      simp only [polyIntK, List.all_eq_true, List.mem_range] at ha
      exact ha i (by omega)
    rw [← CPolynomial.coeff_toPoly]
    exact norm_rat_le_one_of_pIntσ R hR _ hc
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    simp

/-- **`x_A` is integral** on a branch with a unit `y_A` under good reduction (`main`'s
`norm_xA_le_one`). -/
theorem norm_xA_le_oneσ (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hp : goodRed5K R C.n f gw = true) (xA yA : K) (hyA : ‖σ₀ yA‖ = 1)
    (hfy : (CPolynomial.toPoly f).eval xA = yA ^ C.n) : ‖σ₀ xA‖ ≤ 1 := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  simp only [goodRed5K, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hfi⟩, -⟩, -⟩, hlc⟩, -⟩ := hp
  set F := CPolynomial.toPoly f
  set d := F.natDegree with hd
  -- `deg f ≥ 1`: otherwise `Yⁿ − f` has the root `y_A`
  have hd1 : 1 ≤ d := by
    by_contra h0
    have h0' : F.natDegree = 0 := by omega
    have hc : F.coeff 0 = yA ^ C.n := by
      rw [← hfy]; conv_rhs => rw [eq_C_of_natDegree_eq_zero h0']
      rw [eval_C]
    have hF : F = Polynomial.C (yA ^ C.n) := by rw [eq_C_of_natDegree_eq_zero h0', hc]
    have hirr : Irreducible C.toPolyK := Fact.out
    have hK : C.toPolyK = X ^ C.n - Polynomial.C (algebraMap K[X] (RatFunc K) F) := by
      rw [Curve.toPolyK, toPoly_of_superFK C hf, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
    have hroot : C.toPolyK.IsRoot (RatFunc.C yA) := by
      rw [hK, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hF, ← map_pow]
      rw [show algebraMap K[X] (RatFunc K) (Polynomial.C (yA ^ C.n)) = RatFunc.C (yA ^ C.n) from
        RatFunc.algebraMap_C _]
      rw [map_pow, sub_self]
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
    rw [hK, degree_X_pow_sub_C (by omega)] at h1
    exact absurd (by exact_mod_cast h1 : C.n = 1) (by omega)
  -- if `‖x_A‖ > 1`, the leading term dominates
  by_contra hgt
  push Not at hgt
  set x : ℚ_[R.p] := σ₀ xA
  have hFx : ‖(F.map σ₀).eval x‖ = 1 := by
    rw [eval_map, eval₂_hom, hfy, map_pow, norm_pow, hyA, one_pow]
  set Fp := F.map σ₀
  have hdp : Fp.natDegree = d := natDegree_map_eq_of_injective σ₀.injective _
  have hlc1 : ‖Fp.coeff d‖ = 1 := by
    rw [coeff_map, ← norm_embσ, hd, ← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]
    exact norm_eq_one_of_pUnitσ R hR _ hlc
  have hev : Fp.eval x = Fp.coeff d * x ^ d + ∑ i ∈ Finset.range d, Fp.coeff i * x ^ i := by
    rw [eval_eq_sum_range, hdp, Finset.sum_range_succ, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range d, Fp.coeff i * x ^ i‖ < ‖Fp.coeff d * x ^ d‖ := by
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range d) ⟨0, Finset.mem_range.2 hd1⟩ (fun i => Fp.coeff i * x ^ i)
    refine lt_of_le_of_lt hmax ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hlc1, one_mul]
    have hci : ‖Fp.coeff i‖ ≤ 1 := norm_coeff_map_leσ R hR f hfi i
    calc ‖Fp.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right hci (by positivity)
      _ < ‖x‖ ^ d := by rw [one_mul]; exact pow_lt_pow_right₀ hgt (Finset.mem_range.1 hi)
  have hne : ‖Fp.coeff d * x ^ d‖ ≠ ‖∑ i ∈ Finset.range d, Fp.coeff i * x ^ i‖ := ne_of_gt hsmall
  have heq := Padic.add_eq_max_of_ne hne
  rw [← hev, hFx, max_eq_left hsmall.le, norm_mul, norm_pow, hlc1, one_mul] at heq
  have : 1 < ‖x‖ ^ d := one_lt_pow₀ hgt (by omega)
  linarith

/-- **The branch and the sheet expansion are integral** (`main`'s `intPS_sheetExp`). -/
theorem intPS_sheetExpσ (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hp : goodRed5K R C.n f gw = true) (xA yA : K) (hyA : pUnitK R yA = true)
    (Y₀ : PowerSeries ℚ_[R.p]) (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = σ₀ yA)
    (b : Fin C.n → Polynomial K) (hb : ∀ j i, pIntK R ((b j).coeff i) = true) :
    ‖σ₀ xA‖ ≤ 1 ∧ IntPS Y₀ ∧ IntPS (sheetExpσ σ₀ xA Y₀ b) := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hp' := hp
  simp only [goodRed5K, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨hp2, hmod⟩, hfi⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  have hpr : R.p.Prime := Fact.out
  have hyA1 : ‖σ₀ yA‖ = 1 := by
    rw [← norm_embσ]; exact norm_eq_one_of_pUnitσ R hR _ hyA
  -- `f(x_A) = y_Aⁿ`
  have hfy : (CPolynomial.toPoly f).eval xA = yA ^ C.n := by
    have h := congrArg PowerSeries.constantCoeff hY
    rw [map_pow, hY0, shiftQpσ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
      qpPolyσ, eval_map, eval₂_hom, ← map_pow] at h
    exact (σ₀.injective h).symm
  have hx := norm_xA_le_oneσ R hR C f hf gw hp xA yA hyA1 hfy
  have hF : IntPS (shiftQpσ σ₀ f xA) :=
    intPS_coe _ (intP_shift _ (norm_coeff_map_leσ R hR f hfi) _ hx)
  have hpn : ¬ R.p ∣ C.n := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge R.p C.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
    · have : R.p = C.n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
  have hY₀ : IntPS Y₀ := intPS_branch C.n (by omega) hpn _ Y₀ hF hY (by rw [hY0]; exact hyA1)
  refine ⟨hx, hY₀, ?_⟩
  unfold sheetExpσ
  refine intPS_sum _ _ fun k _ => (intPS_coe _ (intP_shift _ (fun i => ?_) _ hx)).mul (hY₀.pow _)
  rw [coeff_map]
  exact norm_rat_le_one_of_pIntσ R hR _ (hb k i)

end Risch.G5.K
