import Risch.Run.LeafSpec

/-!
# Core 4: the producer's root sums pass `rootOkG` (ADR 0005 P10c status 7, Appendix I v2 §4)
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]

/-- The fuel of the squarefree Bézout witness suffices. -/
theorem xgcd_deriv_fuel (R : Poly ℚ) :
    (CompPoly.CPolynomial.derivative R).toPoly.degree < (R.val.size + R.val.size + 1 : ℕ) := by
  have hR : R.toPoly.degree < R.val.size := by
    rw [← CompPoly.CPolynomial.degree_toPoly]
    exact CompPoly.CPolynomial.mem_degreeLT.mp
      (CompPoly.CPolynomial.mem_degreeLT_iff_size_le.mpr le_rfl)
  rw [CompPoly.CPolynomial.derivative_toPoly]
  refine lt_of_le_of_lt (Polynomial.degree_derivative_le) (lt_of_lt_of_le hR ?_)
  exact WithBot.coe_le_coe.2 (show R.val.size ≤ R.val.size + R.val.size + 1 by omega)

/-- A nonzero constant representative is `C` of its constant coefficient. -/
theorem eq_C_of_natDegree_zero' {F : Type*} [Field F] [DecidableEq F] (x : Poly F)
    (h : x.natDegree = 0) : x = CompPoly.CPolynomial.C (x.coeff 0) := by
  apply CompPoly.CPolynomial.toPoly_injective
  rw [CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.coeff_toPoly]
  exact Polynomial.eq_C_of_natDegree_eq_zero (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact h)

/-- **One root sum passes `rootOkG`** (core 4): the two Bézout identities and the division. -/
theorem rootSumOfS_rootOk (η₀ : K) (R : Poly ℚ) (S : List (Poly K)) (r : RootSumG (Frac K))
    (h : rootSumOfS η₀ R S = some r) (hR : R ≠ 0) (h1 : 1 ≤ R.natDegree) (h0 : R.eval 0 ≠ 0) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    rootOkG r = true := by
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  unfold rootSumOfS at h
  simp only at h
  split_ifs at h with hx
  cases h
  simp only [not_or, not_not] at hx
  obtain ⟨hx0, hxd, hy0, hyd⟩ := hx
  set SF := tToZ S R.natDegree
  set RF := toK (Frac K) R
  set x := xgcdUFuel (SF.val.size + RF.val.size + 1) SF RF 1 0 0 1 with hxdef
  set y := xgcdUFuel (R.val.size + R.val.size + 1) R (CompPoly.CPolynomial.derivative R) 1 0 0 1
    with hydef
  obtain ⟨hxb, -⟩ := xgcdUFuel_spec SF RF _ SF RF 1 0 0 1 (by ring) (by ring) (gcdWit_fuel SF RF)
  obtain ⟨hyb, -⟩ := xgcdUFuel_spec R (CompPoly.CPolynomial.derivative R) _ R
    (CompPoly.CPolynomial.derivative R) 1 0 0 1 (by ring) (by ring) (xgcd_deriv_fuel R)
  rw [← hxdef] at hxb
  rw [← hydef] at hyb
  have hxC := eq_C_of_natDegree_zero' x.1 hxd
  have hyC := eq_C_of_natDegree_zero' y.1 hyd
  have hC0 : ∀ {F : Type} [Field F] [DecidableEq F], (CompPoly.CPolynomial.C (0 : F) : Poly F) = 0 :=
    fun {F} _ _ => CompPoly.CPolynomial.toPoly_injective (by
      rw [CompPoly.CPolynomial.C_toPoly, map_zero, CompPoly.CPolynomial.toPoly_zero])
  have hx00 : x.1.coeff 0 ≠ 0 := by
    intro h'; apply hx0; rw [hxC, h']; exact hC0
  have hy00 : y.1.coeff 0 ≠ 0 := by
    intro h'; apply hy0; rw [hyC, h']; exact hC0
  have hRF0 : RF ≠ 0 := fun h' => hR (by
    apply CompPoly.CPolynomial.toPoly_injective
    have := congrArg CompPoly.CPolynomial.toPoly h'
    rw [toPoly_toK, CompPoly.CPolynomial.toPoly_zero, Polynomial.map_eq_zero_iff
      (Rat.castHom (Frac K)).injective] at this
    rw [this, CompPoly.CPolynomial.toPoly_zero])
  have hRFdeg : RF.natDegree = R.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_toK,
      Polynomial.natDegree_map_eq_of_injective (Rat.castHom (Frac K)).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  unfold rootOkG
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hR, h1⟩, h0⟩, ?_⟩, hx00⟩, one_ne_zero⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the squarefree Bézout witness
    apply CompPoly.CPolynomial.toPoly_injective
    have hyP := congrArg CompPoly.CPolynomial.toPoly hyb
    have hyCP := congrArg CompPoly.CPolynomial.toPoly hyC
    simp only [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.C_toPoly] at hyP hyCP ⊢
    rw [CompPoly.CPolynomial.toPoly_one]
    have hCC : Polynomial.C (y.1.coeff 0)⁻¹ * Polynomial.C (y.1.coeff 0) = (1 : ℚ[X]) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hy00, Polynomial.C_1]
    linear_combination (Polynomial.C (y.1.coeff 0)⁻¹) * hyP + (Polynomial.C (y.1.coeff 0)⁻¹) * hyCP
      + hCC
  · -- the remainder `g` has degree below `R`
    by_cases hg : CompPoly.CPolynomial.modU (CompPoly.CPolynomial.X * dz SF * x.2.1) RF = 0
    · exact Or.inl hg
    · right
      have hgP : (CompPoly.CPolynomial.modU (CompPoly.CPolynomial.X * dz SF * x.2.1) RF).toPoly ≠ 0 :=
        (CompPoly.CPolynomial.toPoly_eq_zero_iff _).not.mpr hg
      rw [← hRFdeg, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly RF]
      rw [CompPoly.CPolynomial.modU_toPoly _ _ hRF0] at hgP ⊢
      exact Polynomial.natDegree_mod_lt _ (by
        rw [← CompPoly.CPolynomial.natDegree_toPoly, hRFdeg]; omega)
  · -- `S·A − C B = R·Q`
    linear_combination hxb + hxC
  · -- `e·X·DS·A = g + R·H`
    set P := CompPoly.CPolynomial.X * dz SF * x.2.1
    have hdiv : P = CompPoly.CPolynomial.modU P RF + RF * CompPoly.CPolynomial.divR P RF := by
      apply CompPoly.CPolynomial.toPoly_injective
      rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul RF,
        CompPoly.CPolynomial.modU_toPoly _ _ hRF0, toPoly_divR]
      exact (EuclideanDomain.mod_add_div _ _).symm
    have hL : CompPoly.CPolynomial.C (((1 : ℚ) : ℚ) : Frac K) * CompPoly.CPolynomial.X * dz SF *
        x.2.1 = P := by
      apply CompPoly.CPolynomial.toPoly_injective
      simp only [P, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, Rat.cast_one,
        map_one, one_mul]
    exact hL.trans hdiv

/-- The leaves are nonconstant divisors of `R`. -/
theorem rootSumsB_leaf_dvd (η₀ : K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly ℚ),
    R.leadingCoeff = 1 → 1 ≤ R.natDegree → ∀ (rs : List (RootSumG (Frac K))),
      rootSumsB η₀ a B d fuel R = some rs → ∀ r ∈ rs, 1 ≤ r.R.natDegree ∧ r.R ∣ R
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, R, hR, h1, rs, h => by
    unfold rootSumsB at h
    split at h
    · rename_i S _
      cases hr : rootSumOfS η₀ R S with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        intro r' hr'
        rw [List.mem_singleton.mp hr', (rootSumOfS_spec η₀ R S r hr).1]
        exact ⟨h1, dvd_rfl⟩
    · rename_i G H hsplit
      obtain ⟨hG, hG0, hGR, hGH⟩ := dynGcd_split R _ _ _ G H hsplit
      have hH := leadingCoeff_cofactor hR hG hGH
      have hHdeg : 1 ≤ H.natDegree := by
        have hRP : R.toPoly = G.toPoly * H.toPoly := by rw [← CompPoly.CPolynomial.toPoly_mul, hGH]
        have hGm : G.toPoly.Monic := by
          rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hG
        have hHm : H.toPoly.Monic := by
          rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hH
        have := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hGm.ne_zero hHm.ne_zero, ← CompPoly.CPolynomial.natDegree_toPoly,
          ← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.natDegree_toPoly] at this
        omega
      split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨a1, a2⟩ := rootSumsB_leaf_dvd η₀ a B d fuel G hG hG0 l₁ h₁ r hr
          exact ⟨a1, a2.trans ⟨H, hGH.symm⟩⟩
        · obtain ⟨a1, a2⟩ := rootSumsB_leaf_dvd η₀ a B d fuel H hH hHdeg l₂ h₂ r hr
          exact ⟨a1, a2.trans ⟨G, by rw [← hGH, mul_comm]⟩⟩
      · cases h
    · cases h

/-- **The output passes `rootOkG`** (core 4; Appendix I v2 §4, signed off). -/
theorem rootSumsB_rootOk (η₀ : K) (a B d : Poly K) (hd : d.leadingCoeff = 1)
    (hd1 : 1 ≤ d.natDegree) (fuel : ℕ) (R : Poly ℚ) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (h0 : R.eval 0 ≠ 0) (hsq : Squarefree (CompPoly.CPolynomial.toPoly R))
    (rs : List (RootSumG (Frac K))) (h : rootSumsB η₀ a B d fuel R = some rs) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    ∀ r ∈ rs, rootOkG r = true := by
  intro r hr
  obtain ⟨S, -, hrs⟩ := rootSumsB_leaf η₀ a B d fuel R rs h r hr
  obtain ⟨hr1, ⟨c, hc⟩⟩ := rootSumsB_leaf_dvd η₀ a B d fuel R hR h1 rs h r hr
  have hR0 : r.R ≠ 0 := fun h' => by
    rw [h', CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hr1; omega
  have hr0 : r.R.eval 0 ≠ 0 := fun h' => h0 (by
    rw [CompPoly.CPolynomial.eval_toPoly] at h' ⊢
    rw [hc, CompPoly.CPolynomial.toPoly_mul, Polynomial.eval_mul, h', zero_mul])
  exact rootSumOfS_rootOk η₀ r.R S r hrs hR0 hr1 hr0

end Risch.Run
