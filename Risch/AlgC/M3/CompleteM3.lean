import Risch.AlgC.M3.PathRBFinal3
import Risch.AlgC.M3.UpperRat3
import Risch.AlgC.M3.Real
import Risch.AlgC.M3.Norm
import Risch.AlgC.M2.RB.Run2Total

/-!
# ADR 0060 S6b: M3-S1, `completeOn_M3`

* the R-B branch inside `integrateK1`: BodyV3 takes it when neither `upZero3` nor `upRational3` holds; then the joined
  list's product is no monomial (`hR`, `isMonoZ_of_mul`) and has a factor of degree `≥ 2` (`hnl`, by an irrational root
  and `factorQ_linear_iff`), so `rbBranch3_integral`, `rbBranch3_notElem` and `rbBranch3_ne_refused` apply;
* `integrateK1_holds`, `integrateK1_ne_refused`: the three paths together (S6a's zero and rational paths);
* `integrateM3_sound`, `integrateM3_ne_refused`: `superM1` inputs go to milestone 2 (`completeOn_M2`), K1 inputs are
  normalized (`mapAns_holds`, `normIn_real`);
* **M3-S1** `completeOn_M3 : CompleteOn2 S3 integrateM3` and **M3-S2** `integrateM3_eq_M2`, verbatim.
-/

namespace Risch.AlgC.M3

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Risch.AlgC.M2 Polynomial

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

/-- A factor of a monomial is a monomial. -/
lemma isMonoZ_of_mul {a b : PQ} (h : isMonoZ (a * b) = true) : isMonoZ a = true := by
  rw [isMonoZ_iff] at h ⊢
  have hab : tp (a * b) = tp a * tp b := CPolynomial.toPoly_mul a b
  obtain ⟨h0, h1⟩ := h
  have he := IsMono.eq ⟨h0, h1⟩
  set n := (tp (a * b)).natDegree with hn
  set c := (tp (a * b)).leadingCoeff with hcdef
  have hc : c ≠ 0 := leadingCoeff_ne_zero.2 h0
  rw [hab] at he h0
  have ha0 : tp a ≠ 0 := fun h' => h0 (by rw [h', zero_mul])
  have hdvd : tp a ∣ X ^ n := ⟨Polynomial.C c⁻¹ * tp b, by
    calc X ^ n = Polynomial.C c⁻¹ * (Polynomial.C c * X ^ n) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul]
      _ = Polynomial.C c⁻¹ * (tp a * tp b) := by rw [← he]
      _ = tp a * (Polynomial.C c⁻¹ * tp b) := by ring⟩
  obtain ⟨i, -, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X _).1 hdvd
  obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.1 (u⁻¹).isUnit
  have hr0 : r ≠ 0 := hr.ne_zero
  have ha : tp a = Polynomial.C r * X ^ i := by
    have : tp a = X ^ i * ((u⁻¹ : Units ℚ[X]) : ℚ[X]) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this, ← hCr, mul_comm]
  refine ⟨ha0, fun j hj => ?_⟩
  rw [ha, natDegree_C_mul_X_pow _ _ hr0] at hj
  rw [ha, coeff_C_mul_X_pow, if_neg (by omega)]

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-- **Off the residue-free path, the joined list's product is no monomial.** -/
lemma resPoly3_not_mono {J : AlgInput} (hz : upZero3 J = false) : isMonoZ (resPoly3 J) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have h1 := isMonoZ_of_mul h
  have h2 := isMonoZ_of_mul (show isMonoZ (rInf (upper (red J)) * resPoly (upper (red J))) = true by
    rw [mul_comm]; exact h)
  simp [upZero3, h1, h2] at hz

/-- **Off the rational path, the joined list has a factor of degree `≥ 2`.** -/
lemma resFactors3_nonlinear {J : AlgInput} (hk : kumSqf J.C = true) (hd : J.den ≠ 0)
    (hrat : upRational3 J = false) (hR : isMonoZ (resPoly3 J) = false) :
    ∃ R ∈ resFactors3 J, 2 ≤ R.natDegree := by
  classical
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := M2.kumSqf_shape hk hT
  have hg1 : 1 ≤ Nat.gcd J.C.n T.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
  let Ck := AlgebraicClosure ℚ
  haveI : NeZero ((Nat.gcd J.C.n T.natDegree : ℕ) : Ck) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck (Nat.gcd J.C.n T.natDegree)
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Ck T.leadingCoeff) hg1
  have hr0 : resPoly (upper (red J)) ≠ 0 := resPoly_upper_ne_zero3 (Ck := Ck) (J := red J) hk hd hT
  obtain ⟨hi0, -⟩ := rInf_roots (Ck := Ck) hT hg1 hζ u₀ hu₀
  have hmul : tp (resPoly3 J) = tp (resPoly (upper (red J))) * tp (rInf (upper (red J))) :=
    CPolynomial.toPoly_mul _ _
  have htp0 : ∀ P : PQ, P ≠ 0 → tp P ≠ 0 := fun P hP h0 =>
    hP (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have hP0 : resPoly3 J ≠ 0 := fun h0 => mul_ne_zero (htp0 _ hr0) (htp0 _ hi0)
    (by rw [← hmul, h0, CPolynomial.toPoly_zero])
  -- an irrational root of `resPoly(upper)` or `R∞` is one of the product
  have hroot : ¬ ∀ z ∈ (Polynomial.map (algebraMap ℚ Ck) (tp (resPoly3 J))).roots,
      z ∈ Set.range (algebraMap ℚ Ck) := by
    intro hall
    have hsub : ∀ P : PQ, P ≠ 0 → tp P ∣ tp (resPoly3 J) →
        (factorQ P).all (fun fe => fe.1.natDegree == 1) = true := by
      intro P hP hdv
      refine (factorQ_linear_iff (Ck := Ck) P hP).2 fun z hz => hall z ?_
      have htp : tp (resPoly3 J) ≠ 0 := fun h0 =>
        hP0 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
      exact Multiset.mem_of_le (Polynomial.roots.le_of_dvd (Polynomial.map_ne_zero htp)
        (Polynomial.map_dvd _ hdv)) hz
    have e1 := hsub _ hr0 (by rw [hmul]; exact dvd_mul_right _ _)
    have e2 := hsub _ hi0 (by rw [hmul]; exact dvd_mul_left _ _)
    simp [upRational3, e1, e2] at hrat
  rw [← factorQ_linear_iff (Ck := Ck) _ hP0] at hroot
  simp only [List.all_eq_true, beq_iff_eq, not_forall] at hroot
  obtain ⟨fe, hfe, hne⟩ := hroot
  have hmem : CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1 ∈ resFactors3 J :=
    List.mem_map.2 ⟨fe, hfe, rfl⟩
  obtain ⟨-, hspec⟩ := resFactors_spec3 J hk hd hR
  have h1 := (hspec _ hmem).2.2.1
  refine ⟨_, hmem, ?_⟩
  have hfe0 : fe.1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, natDegree_zero] at h1
    omega
  have hlc : (fe.1.leadingCoeff)⁻¹ ≠ 0 := inv_ne_zero (CPolynomial.leadingCoeff_ne_zero hfe0)
  have hdeg : (CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1).natDegree = fe.1.natDegree := by
    rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
      natDegree_C_mul hlc, ← CPolynomial.natDegree_toPoly]
  rw [hdeg] at h1 ⊢
  omega

/-- **The R-B path is sound** (neither `upZero3` nor `upRational3`: `integrateK1` answers by `rbBranch3`). -/
theorem integrateK1_rb_holds (J : AlgInput) (hk : kumSqf J.C = true) (hd : J.den ≠ 0)
    (hz : upZero3 (red J) = false) (hrat : upRational3 (red J) = false) (R : AlgReal J Ck L) :
    (integrateK1 J).Holds R := by
  have hkJ : kumSqf (red J).C = true := hk
  have hdJ : (red J).den ≠ 0 := hd
  have hR := resPoly3_not_mono hz
  rw [integrateK1_eq_V2]
  unfold integrateK1V2
  rw [dif_pos hk, if_neg hd, if_neg (by simp [hz]), if_neg (by simp [hrat])]
  rcases h : rbBranch3 J (red J) with a | _ | w
  · exact rbBranch3_integral J ⟨hk, hd⟩ hR a h R
  · exact rbBranch3_notElem J ⟨hk, hd⟩ hR (resFactors3_nonlinear hkJ hdJ hrat hR) h R
  · trivial

/-- **The R-B path is total.** -/
theorem integrateK1_rb_total (J : AlgInput) (hk : kumSqf J.C = true) (hd : J.den ≠ 0)
    (hz : upZero3 (red J) = false) (hrat : upRational3 (red J) = false) (why : AlgRefuse) :
    integrateK1 J ≠ .refused why := by
  have hkJ : kumSqf (red J).C = true := hk
  have hdJ : (red J).den ≠ 0 := hd
  rw [integrateK1_eq_V2]
  unfold integrateK1V2
  rw [dif_pos hk, if_neg hd, if_neg (by simp [hz]), if_neg (by simp [hrat])]
  exact rbBranch3_ne_refused (J := red J) ⟨hkJ, hdJ⟩ (length_red J) (resPoly3_not_mono hz) why

/-- **`integrateK1`'s answers hold.** -/
theorem integrateK1_holds (J : AlgInput) (R : AlgReal J Ck L) : (integrateK1 J).Holds R := by
  by_cases hk : kumSqf J.C = true
  · by_cases hd : J.den = 0
    · rw [integrateK1_eq_V2]; unfold integrateK1V2; rw [dif_pos hk, if_pos hd]; trivial
    · cases hz : upZero3 (red J)
      · cases hrat : upRational3 (red J)
        · exact integrateK1_rb_holds J hk hd hz hrat R
        · exact integrateK1_rat_holds J hk hd hz hrat R
      · exact integrateK1_zero_holds J hk hd hz R
  · rw [integrateK1_eq_V2]; unfold integrateK1V2; rw [dif_neg hk]; trivial

/-- **`integrateK1` never refuses a K1 input with nonzero denominator.** -/
theorem integrateK1_ne_refused (J : AlgInput) (hk : kumSqf J.C = true) (hd : J.den ≠ 0) (why : AlgRefuse) :
    integrateK1 J ≠ .refused why := by
  cases hz : upZero3 (red J)
  · cases hrat : upRational3 (red J)
    · exact integrateK1_rb_total J hk hd hz hrat why
    · exact integrateK1_rat_total J hk hd hz hrat why
  · exact integrateK1_zero_total J hk hd hz why

/-- `normIn inp` is K1 with `inp`'s denominator. -/
lemma normIn_facts {inp : AlgInput} (hk : kumIn inp.C = true) :
    ∃ C' Q, normC inp.C = some (C', Q) ∧ kumSqf (normIn inp).C = true ∧ (normIn inp).den = inp.den := by
  unfold kumIn at hk
  cases hn : normC inp.C with
  | none => rw [hn] at hk; cases hk
  | some cq =>
    obtain ⟨C', Q⟩ := cq
    rw [hn] at hk
    refine ⟨C', Q, rfl, ?_, ?_⟩
    · rw [normIn_eq hn]; exact hk
    · rw [normIn_eq hn]

/-- **M3-S2. Conservativity:** on `superM1` inputs (so on `S₂`), milestone 3's run is milestone 2's. -/
theorem integrateM3_eq_M2 (inp : AlgInput) (h : superM1 inp.C = true) :
    integrateM3 inp = integrateM2 inp := by
  simp [integrateM3, h]

/-- **M3-S1, `sound`.** -/
theorem integrateM3_sound (inp : AlgInput) (R : AlgReal inp Ck L) : (integrateM3 inp).Holds R := by
  unfold integrateM3
  split_ifs with hS hk hd
  · exact completeOn_M2.sound inp Ck L R
  · trivial
  · split
    · rename_i C' Q hn
      exact mapAns_holds hn (integrateK1 (normIn inp)) (fun Ck L _ _ _ _ _ _ _ R' => integrateK1_holds _ R') R
    · trivial
  · trivial

/-- **M3-S1, `total`.** -/
theorem integrateM3_ne_refused (inp : AlgInput) (hv : inp.Valid) (hS : S3 inp) (why : AlgRefuse) :
    integrateM3 inp ≠ .refused why := by
  obtain ⟨hk, hd⟩ := hS
  unfold integrateM3
  split_ifs with hsup
  · exact completeOn_M2.total inp hv ⟨hsup, hd⟩ why
  · obtain ⟨C', Q, hn, hkN, hdN⟩ := normIn_facts hk
    rw [hn]
    have := integrateK1_ne_refused (normIn inp) hkN (by rw [hdN]; exact hd) why
    revert this
    generalize integrateK1 (normIn inp) = r
    cases r <;> simp [mapAns]

/-- **M3-S1. Milestone 3's headline.** -/
theorem completeOn_M3 : CompleteOn2 S3 integrateM3 where
  sound inp Ck L _ _ _ _ _ _ _ R := integrateM3_sound inp R
  total inp hv hS why := integrateM3_ne_refused inp hv hS why
  refused_of_invalid inp hv := by
    by_cases hsup : superM1 inp.C = true
    · obtain ⟨why, h⟩ := completeOn_M2.refused_of_invalid inp hv
      exact ⟨why, by unfold integrateM3; rw [if_pos hsup]; exact h⟩
    by_cases hk : kumIn inp.C = true
    · have hd : inp.den = 0 := by
        by_contra hd
        obtain ⟨C', Q, hn, hkN, hdN⟩ := normIn_facts hk
        exact hv ((valid_normIn inp hk).2 (valid_of_superM13 _ hkN (by rw [hdN]; exact hd)))
      exact ⟨.zeroDenominator, by unfold integrateM3; rw [if_neg hsup, if_pos hk, if_pos hd]⟩
    · exact ⟨.outOfScope, by unfold integrateM3; rw [if_neg hsup, if_neg hk]⟩
  refused_meaning inp why h := by
    by_cases hsup : superM1 inp.C = true
    · have h' : integrateM2 inp = .refused why := by unfold integrateM3 at h; rwa [if_pos hsup] at h
      by_cases hd : inp.den = 0
      · unfold integrateM2 at h'
        rw [dif_pos hsup, if_pos hd] at h'
        cases h'; exact hd
      · exact absurd h' (integrateM2_ne_refused inp ⟨hsup, hd⟩ why)
    by_cases hk : kumIn inp.C = true
    · by_cases hd : inp.den = 0
      · unfold integrateM3 at h
        rw [if_neg hsup, if_pos hk, if_pos hd] at h
        cases h; exact hd
      · obtain ⟨C', Q, hn, hkN, hdN⟩ := normIn_facts hk
        have hne := integrateK1_ne_refused (normIn inp) hkN (by rw [hdN]; exact hd)
        unfold integrateM3 at h
        rw [if_neg hsup, if_pos hk, if_neg hd, hn] at h
        revert h
        generalize hr : integrateK1 (normIn inp) = r
        cases r with
        | refused w => exact absurd hr (hne w)
        | _ => simp [mapAns]
    · unfold integrateM3 at h
      rw [if_neg hsup, if_neg hk] at h
      cases h
      exact fun hS => hk hS.1

end Risch.AlgC.M3
