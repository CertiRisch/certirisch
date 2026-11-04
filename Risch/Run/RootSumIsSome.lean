import Risch.Run.RootOkSpec
import Risch.Run.DynGcdTotal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The root sums succeed on `Lvl n` (ADR 0005 P10c, Appendix I v2 §4, revised in status 9)

`rootSumOfS` succeeds after a successful `dynGcd`: the squarefree `R` is coprime to `R′`, and the
root sum's `S` is coprime to `R` over `K(t)`, because in `RatFunc k̄` (`k̄` an algebraic closure)
`R` splits and `S` is the nonzero monic gcd at each root (core 3).
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

/-- A polynomial nonzero at every root of a split `P` is coprime to it. -/
theorem isCoprime_of_splits {F : Type*} [Field F] (A P : F[X]) (hP : P.Splits) (hP0 : P ≠ 0)
    (hA : ∀ β, P.IsRoot β → A.eval β ≠ 0) : IsCoprime A P := by
  refine isCoprime_of_irreducible_dvd (fun h => hP0 h.2) fun π hπ hπA hπP => ?_
  have hπs : π.Splits := hP.of_dvd hP0 hπP
  have hdeg := hπs.natDegree_eq_one_of_irreducible hπ
  obtain ⟨β, hβ⟩ := Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hπ.ne_zero, hdeg]; rfl)
  exact hA β (Polynomial.IsRoot.dvd hβ hπP) (Polynomial.IsRoot.dvd hβ hπA)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]

/-- A unit gcd witness: nonzero of degree `0`. -/
theorem ne_zero_natDegree_zero_of_assoc_unit {F : Type*} [Field F] [DecidableEq F] (x : Poly F)
    {g : F[X]} (hx : Associated x.toPoly g) (hg : IsUnit g) : x ≠ 0 ∧ x.natDegree = 0 := by
  have hu : IsUnit x.toPoly := hx.isUnit_iff.mpr hg
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, CompPoly.CPolynomial.toPoly_zero] at hu; exact not_isUnit_zero hu
  · rw [CompPoly.CPolynomial.natDegree_toPoly]; exact Polynomial.natDegree_eq_zero_of_isUnit hu

/-- **One root sum succeeds** after a successful `dynGcd` on a monic squarefree `R`. -/
theorem rootSumOfS_isSome (η₀ : K) (a B d : Poly K) (hd : d ≠ 0) (R : Poly ℚ)
    (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (S : List (Poly K))
    (hS : dynGcd R (d.natDegree + 2) (tConst d) (tRT (toK K R) a B) = .gcd S) :
    (rootSumOfS η₀ R S).isSome := by
  have hR0' : R.toPoly ≠ 0 := hsq.ne_zero
  have hKdeg : (toK K R).natDegree = R.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_toK,
      Polynomial.natDegree_map_eq_of_injective (Rat.castHom K).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  have hRK : toK K R ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hKdeg; omega
  have hSdeg : ∀ x ∈ S, x.natDegree < R.natDegree := fun x hx => by
    rw [← hKdeg]
    exact natDegree_lt_of_isRed (dynGcd_gcd_red R hRK _ _ _ S hS x hx) (by omega)
  unfold rootSumOfS
  simp only
  rw [if_neg]
  · rfl
  simp only [not_or, not_not]
  set SF := tToZ S R.natDegree
  set RF := toK (Frac K) R
  obtain ⟨-, hxa⟩ := xgcdUFuel_spec SF RF _ SF RF 1 0 0 1 (by ring) (by ring) (gcdWit_fuel SF RF)
  obtain ⟨-, hya⟩ := xgcdUFuel_spec R (CompPoly.CPolynomial.derivative R) _ R
    (CompPoly.CPolynomial.derivative R) 1 0 0 1 (by ring) (by ring) (xgcd_deriv_fuel R)
  -- `R` is coprime to `R′`
  have hy := ne_zero_natDegree_zero_of_assoc_unit _ hya (by
    have hsep := PerfectField.separable_iff_squarefree.mpr hsq
    rw [CompPoly.CPolynomial.derivative_toPoly]
    exact hsep.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _))
  -- `S` is coprime to `R` over `K(t)`, through `RatFunc k̄`
  have hcop : IsCoprime SF.toPoly RF.toPoly := by
    let kb := AlgebraicClosure K
    let φ : K →+* kb := algebraMap K kb
    rw [← Polynomial.isCoprime_map (psiF φ)]
    have hP : RF.toPoly.map (psiF φ) =
        (R.toPoly.map (Rat.castHom kb)).map (algebraMap kb (RatFunc kb)) := by
      rw [toPoly_toK, Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    have hR0k : R.toPoly.map (Rat.castHom kb) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (Rat.castHom kb).injective).mpr hR0'
    refine isCoprime_of_splits _ _ (by rw [hP]; exact IsAlgClosed.splits_domain _)
      (by rw [hP]; exact (Polynomial.map_ne_zero_iff
        (algebraMap kb (RatFunc kb)).injective).mpr hR0k) fun β hβ => ?_
    rw [hP] at hβ
    obtain ⟨α, rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hR0k hβ
    have hα : (R.toPoly.map (Rat.castHom kb)).IsRoot α :=
      Polynomial.IsRoot.of_map hβ (algebraMap kb (RatFunc kb)).injective
    rw [tToZ_eval φ S _ hSdeg α]
    obtain ⟨hm, -⟩ := dynGcd_spec R _ _ _ S hS φ α hα
    exact RatFunc.algebraMap_ne_zero hm.ne_zero
  have hx := ne_zero_natDegree_zero_of_assoc_unit _ hxa
    (hcop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- **Totality of the root sums on `K`** (Appendix I v2 §4, revised in P10c status 9:
`deg a < deg d`, `deg B < deg d`): for **every** monic squarefree nonconstant `R`. -/
theorem rootSumsB_isSome_gen
    (hrat : ∀ R : Poly ℚ, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ toK K R →
      ∃ Gq : Poly ℚ, G = toK K Gq)
    (hreadQ : ∀ Gq : Poly ℚ, (readMonic (toK K Gq)).isSome)
    (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (η₀ : K) (a B d : Poly K)
    (hd : d.leadingCoeff = 1) (hd1 : 1 ≤ d.natDegree) (ha : a.natDegree < d.natDegree)
    (hB : B.natDegree < d.natDegree) (R : Poly ℚ) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (fuel : ℕ)
    (hfuel : R.natDegree ≤ fuel) :
    (rootSumsB η₀ a B d fuel R).isSome := by
  have hd0 : d ≠ 0 := fun h => by
    rw [h, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hd1; omega
  induction fuel generalizing R with
  | zero => omega
  | succ fuel ih =>
    unfold rootSumsB
    have hne := dynGcd_ne_fail_gen hrat hreadQ hread R hR h1 a B d hd hd1 ha hB (d.natDegree + 2) le_rfl
    cases hg : dynGcd R (d.natDegree + 2) (tConst d) (tRT (toK (K) R) a B) with
    | fail => exact absurd hg hne
    | gcd S =>
      simp only
      have := rootSumOfS_isSome η₀ a B d hd0 R hR h1 hsq S hg
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp this
      rw [hr]; rfl
    | split G H =>
      simp only
      obtain ⟨hG, hG0, hGR, hGH⟩ := dynGcd_split R _ _ _ G H hg
      have hH := leadingCoeff_cofactor hR hG hGH
      have hRP : R.toPoly = G.toPoly * H.toPoly := by rw [← CompPoly.CPolynomial.toPoly_mul, hGH]
      have hGm : G.toPoly.Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hG
      have hHm : H.toPoly.Monic := by
        rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hH
      have hdeg : R.natDegree = G.natDegree + H.natDegree := by
        have := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hGm.ne_zero hHm.ne_zero] at this
        simpa only [← CompPoly.CPolynomial.natDegree_toPoly] using this
      have hGsq : Squarefree G.toPoly := hsq.squarefree_of_dvd ⟨H.toPoly, hRP⟩
      have hHsq : Squarefree H.toPoly := hsq.squarefree_of_dvd ⟨G.toPoly, by rw [hRP, mul_comm]⟩
      obtain ⟨l₁, h₁⟩ := Option.isSome_iff_exists.mp (ih G hG hG0 hGsq (by omega))
      obtain ⟨l₂, h₂⟩ := Option.isSome_iff_exists.mp (ih H hH (by omega) hHsq (by omega))
      rw [h₁, h₂]; rfl

/-- **Totality of the root sums on `Lvl n`** (Appendix I v2 §4, revised in P10c status 9:
`deg a < deg d`, `deg B < deg d`): for **every** monic squarefree nonconstant `R`. -/
theorem rootSumsB_isSome {n : ℕ} (T : Tower n) (η₀ : Lvl n) (a B d : Poly (Lvl n))
    (hd : d.leadingCoeff = 1) (hd1 : 1 ≤ d.natDegree) (ha : a.natDegree < d.natDegree)
    (hB : B.natDegree < d.natDegree) (R : Poly ℚ) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (fuel : ℕ)
    (hfuel : R.natDegree ≤ fuel) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    (rootSumsB η₀ a B d fuel R).isSome :=
  letI : Differential (Lvl n) := ⟨T.D⟩
  rootSumsB_isSome_gen (monic_dvd_toK_rat n) (readMonic_toK_isSome n) (fun a q h => lvlToRat_sound n a q h) η₀ a B d hd hd1 ha hB R hR h1
    hsq fuel hfuel

end Risch.Run
