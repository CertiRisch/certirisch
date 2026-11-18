import Risch.G5.DistProd

/-!
# ADR 0038 P3c, part 8: the sheet expansion is integral

Under good reduction (G5-D3) and a `p`-unit `y_A` on the branch (`Y₀ⁿ = f(x_A + s)`, `Y₀(0) = y_A`):
`x_A` is `p`-integral (`norm_xA_le_one`: `f(x_A) = y_Aⁿ` is a unit, `lc f` is a unit; `deg f = 0`
would make `Yⁿ − f` reducible), the shifts `a(x_A + s)` of `p`-integral polynomials are integral,
`Y₀` is integral (`intPS_branch`), and so is the sheet expansion of `Σ b_k(x) yᵏ` with
`p`-integral `b_k` (`intPS_sheetExp`).
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [hp : Fact p.Prime]

/-- A polynomial over `ℚ_p` with integral coefficients is an integral series. -/
lemma intPS_coe (P : ℚ_[p][X]) (h : ∀ i, ‖P.coeff i‖ ≤ 1) : IntPS (P : PowerSeries ℚ_[p]) :=
  fun n => by rw [Polynomial.coeff_coe]; exact h n

lemma norm_coeff_map_le (a : PQ) (ha : polyInt p a = true) (i : ℕ) :
    ‖((CPolynomial.toPoly a).map (algebraMap ℚ ℚ_[p])).coeff i‖ ≤ 1 := by
  rw [coeff_map, eq_ratCast]
  by_cases hi : i ≤ a.natDegree
  · have hc : pInt p (a.coeff i) = true := by
      simp only [polyInt, List.all_eq_true, List.mem_range] at ha
      exact ha i (by omega)
    rw [← CPolynomial.coeff_toPoly]
    refine Padic.norm_rat_le_one fun hd => ?_
    simp only [pInt, bne_iff_ne, ne_eq] at hc
    exact hc (Nat.mod_eq_zero_of_dvd hd)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    simp

/-- Integral polynomials over `ℚ_p`. -/
abbrev IntP (Q : ℚ_[p][X]) : Prop := ∀ i, ‖Q.coeff i‖ ≤ 1

lemma IntP.add {P Q : ℚ_[p][X]} (hP : IntP P) (hQ : IntP Q) : IntP (P + Q) := fun i => by
  rw [coeff_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP i) (hQ i))

lemma IntP.mul {P Q : ℚ_[p][X]} (hP : IntP P) (hQ : IntP Q) : IntP (P * Q) := fun i => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ => ?_
  rw [norm_mul]
  calc ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ ≤ 1 * 1 := mul_le_mul (hP _) (hQ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma intP_C (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) : IntP (Polynomial.C a) := fun i => by
  rw [coeff_C]; split_ifs <;> simp [ha]

lemma intP_one : IntP (1 : ℚ_[p][X]) := by rw [← C_1]; exact intP_C 1 (by simp)

lemma IntP.pow {P : ℚ_[p][X]} (hP : IntP P) : ∀ k : ℕ, IntP (P ^ k)
  | 0 => by rw [pow_zero]; exact intP_one
  | k + 1 => by rw [pow_succ]; exact (IntP.pow hP k).mul hP

lemma intP_X_add_C (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : IntP (X + Polynomial.C x) := fun i => by
  rw [coeff_add, coeff_X, coeff_C]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hx]

lemma intP_sum {ι' : Type*} (s : Finset ι') (F : ι' → ℚ_[p][X]) (h : ∀ i ∈ s, IntP (F i)) :
    IntP (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The shift `a(x + s)` of an integral polynomial by an integral `x` is integral. -/
lemma intP_shift (P : ℚ_[p][X]) (hP : IntP P) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    IntP (P.comp (X + Polynomial.C x)) := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  exact intP_sum _ _ fun j _ => (intP_C _ (hP j)).mul ((intP_X_add_C x hx).pow j)

/-- **`x_A` is integral** on a branch with a unit `y_A` under good reduction. -/
theorem norm_xA_le_one (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (xA yA : ℚ) (hyA : ‖((yA : ℚ) : ℚ_[p])‖ = 1)
    (hfy : (CPolynomial.toPoly f).eval xA = yA ^ C.n) : ‖((xA : ℚ) : ℚ_[p])‖ ≤ 1 := by
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hfi⟩, -⟩, -⟩, hlc⟩, -⟩ := hp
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
    have hK : C.toPolyK = X ^ C.n - Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) F) := by
      rw [Curve.toPolyK, toPoly_of_superF C hf, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
    have hroot : C.toPolyK.IsRoot (RatFunc.C yA) := by
      rw [hK, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hF, ← map_pow]
      rw [show algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (yA ^ C.n)) = RatFunc.C (yA ^ C.n) from
        RatFunc.algebraMap_C _]
      rw [map_pow, sub_self]
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
    rw [hK, degree_X_pow_sub_C (by omega)] at h1
    exact absurd (by exact_mod_cast h1 : C.n = 1) (by omega)
  -- if `‖x_A‖ > 1`, the leading term dominates
  by_contra hgt
  push Not at hgt
  set x : ℚ_[p] := (xA : ℚ_[p])
  have hFx : ‖(F.map (algebraMap ℚ ℚ_[p])).eval x‖ = 1 := by
    rw [eval_map, show x = algebraMap ℚ ℚ_[p] xA from (eq_ratCast _ _).symm, eval₂_hom, hfy,
      map_pow, norm_pow, eq_ratCast, hyA, one_pow]
  set Fp := F.map (algebraMap ℚ ℚ_[p])
  have hdp : Fp.natDegree = d := natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective _
  have hlc1 : ‖Fp.coeff d‖ = 1 := by
    rw [coeff_map, eq_ratCast, ← norm_algebraMap_rat (p := p), hd, ← CPolynomial.natDegree_toPoly,
      ← CPolynomial.coeff_toPoly]
    exact norm_eq_one_of_pUnit _ hlc
  have hev : Fp.eval x = Fp.coeff d * x ^ d + ∑ i ∈ Finset.range d, Fp.coeff i * x ^ i := by
    rw [eval_eq_sum_range, hdp, Finset.sum_range_succ, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range d, Fp.coeff i * x ^ i‖ < ‖Fp.coeff d * x ^ d‖ := by
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range d) ⟨0, Finset.mem_range.2 hd1⟩ (fun i => Fp.coeff i * x ^ i)
    refine lt_of_le_of_lt hmax ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hlc1, one_mul]
    have hci : ‖Fp.coeff i‖ ≤ 1 := by
      have := norm_coeff_map_le f hfi i
      exact this
    calc ‖Fp.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right hci (by positivity)
      _ < ‖x‖ ^ d := by rw [one_mul]; exact pow_lt_pow_right₀ hgt (Finset.mem_range.1 hi)
  have hne : ‖Fp.coeff d * x ^ d‖ ≠ ‖∑ i ∈ Finset.range d, Fp.coeff i * x ^ i‖ := ne_of_gt hsmall
  have heq := Padic.add_eq_max_of_ne hne
  rw [← hev, hFx, max_eq_left hsmall.le, norm_mul, norm_pow, hlc1, one_mul] at heq
  have : 1 < ‖x‖ ^ d := one_lt_pow₀ hgt (by omega)
  linarith

lemma norm_rat_le_one_of_pInt (q : ℚ) (h : pInt p q = true) : ‖((q : ℚ) : ℚ_[p])‖ ≤ 1 := by
  refine Padic.norm_rat_le_one fun hd => ?_
  simp only [pInt, bne_iff_ne, ne_eq] at h
  exact h (Nat.mod_eq_zero_of_dvd hd)

/-- **The branch and the sheet expansion are integral.** -/
theorem intPS_sheetExp (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true) :
    ‖((xA : ℚ) : ℚ_[p])‖ ≤ 1 ∧ IntPS Y₀ ∧ IntPS (sheetExp xA Y₀ b) := by
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hp' := hp
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hp2⟩, hmod⟩, hfi⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  have hyA1 : ‖((yA : ℚ) : ℚ_[p])‖ = 1 := by
    rw [← norm_algebraMap_rat (p := p)]; exact norm_eq_one_of_pUnit _ hyA
  -- `f(x_A) = y_Aⁿ`
  have hfy : (CPolynomial.toPoly f).eval xA = yA ^ C.n := by
    have h := congrArg PowerSeries.constantCoeff hY
    rw [map_pow, hY0, shiftQp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
      qpPoly, eval_map, show ((xA : ℚ) : ℚ_[p]) = algebraMap ℚ ℚ_[p] xA from (eq_ratCast _ _).symm,
      eval₂_hom, eq_ratCast, ← Rat.cast_pow] at h
    exact (Rat.cast_injective h).symm
  have hx := norm_xA_le_one C f hf gw hp xA yA hyA1 hfy
  have hF : IntPS (shiftQp p f xA) :=
    intPS_coe _ (intP_shift _ (norm_coeff_map_le f hfi) _ hx)
  have hpn : ¬ p ∣ C.n := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge p C.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
    · have : p = C.n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
  have hY₀ : IntPS Y₀ := intPS_branch C.n (by omega) hpn _ Y₀ hF hY (by rw [hY0]; exact hyA1)
  refine ⟨hx, hY₀, ?_⟩
  unfold sheetExp
  refine intPS_sum _ _ fun k _ => (intPS_coe _ (intP_shift _ (fun i => ?_) _ hx)).mul (hY₀.pow _)
  rw [coeff_map, eq_ratCast]
  exact norm_rat_le_one_of_pInt _ (hb k i)

end Risch.G5
