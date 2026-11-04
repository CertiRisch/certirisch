import Risch.Run.SplitWitSpec

/-!
# The normal-denominator witness passes its check (ADR 0005 P10c, row 1)

`ndWit_checkLI`: in the primitive case with a model without new constants, `ndWit η g` passes
`ParamNormalDenomEvX.checkLI` for every `g`. From `lcmX_spec` (the common denominator),
`gcdWit_one` (a gcd with `1` is `1`), `splitWit_check` and `gcdWit_check`.
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K]

/-- **`lcmX` is a common multiple**, nonzero for nonzero inputs. -/
theorem lcmX_spec (a b : Poly K) :
    a.toPoly ∣ (lcmX a b).toPoly ∧ b.toPoly ∣ (lcmX a b).toPoly ∧
      (a ≠ 0 → b ≠ 0 → lcmX a b ≠ 0) := by
  have hP : (lcmX a b).toPoly = a.toPoly * b.toPoly /
      normalize (EuclideanDomain.gcd a.toPoly b.toPoly) := by
    rw [lcmX, toPoly_divR, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.gcdU_eq,
      CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]
  set g := normalize (EuclideanDomain.gcd a.toPoly b.toPoly)
  have hga : Associated g (EuclideanDomain.gcd a.toPoly b.toPoly) := normalize_associated _
  by_cases hab : a.toPoly = 0 ∨ b.toPoly = 0
  · have h0 : a.toPoly * b.toPoly = 0 := by rcases hab with h | h <;> simp [h]
    refine ⟨by rw [hP, h0, EuclideanDomain.zero_div]; exact dvd_zero _,
      by rw [hP, h0, EuclideanDomain.zero_div]; exact dvd_zero _, fun ha hb => ?_⟩
    rcases hab with h | h
    · exact absurd ((CompPoly.CPolynomial.toPoly_eq_zero_iff a).mp h) ha
    · exact absurd ((CompPoly.CPolynomial.toPoly_eq_zero_iff b).mp h) hb
  · simp only [not_or] at hab
    have hg0 : g ≠ 0 := fun h => hab.1 (EuclideanDomain.gcd_eq_zero_iff.mp
      ((associated_zero_iff_eq_zero _).mp (h ▸ hga).symm)).1
    have hgb : g ∣ b.toPoly := hga.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hga' : g ∣ a.toPoly := hga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have e1 : a.toPoly * b.toPoly / g = a.toPoly * (b.toPoly / g) :=
      EuclideanDomain.mul_div_assoc _ hgb
    have e2 : a.toPoly * b.toPoly / g = a.toPoly / g * b.toPoly := by
      rw [mul_comm, EuclideanDomain.mul_div_assoc _ hga', mul_comm]
    refine ⟨by rw [hP, e1]; exact dvd_mul_right _ _, by rw [hP, e2]; exact dvd_mul_left _ _,
      fun _ _ h => ?_⟩
    have := congrArg CompPoly.CPolynomial.toPoly h
    rw [hP, e1, CompPoly.CPolynomial.toPoly_zero] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hab.1 h1
    · obtain ⟨c, hc⟩ := hgb
      rw [hc, mul_div_cancel_left₀ _ hg0] at h1
      exact hab.2 (by rw [hc, h1, mul_zero])

/-- **A gcd with `1` is `1`.** -/
theorem gcdWit_one (x : Poly K) : (gcdWit 1 x).g = 1 := by
  obtain ⟨-, ha⟩ := gcdWit_check 1 x
  have hu : IsUnit (gcdWit 1 x).g.toPoly := ha.isUnit_iff.mpr
    (isUnit_of_dvd_one (by
      rw [← CompPoly.CPolynomial.toPoly_one]; exact EuclideanDomain.gcd_dvd_left _ _))
  have hm : (gcdWit 1 x).g.toPoly.Monic := by
    rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]
    exact gcdWit_monic 1 x (Or.inl one_ne_zero)
  exact CompPoly.CPolynomial.toPoly_injective (by
    rw [hm.isUnit_iff.mp hu, CompPoly.CPolynomial.toPoly_one])

/-- The common denominator of `ndWit` is a nonzero common multiple. -/
theorem foldr_lcmX_spec {m : ℕ} (g : Fin m → RatFn K) (l : List (Fin m)) :
    l.foldr (fun i acc => lcmX (g i).den acc) 1 ≠ 0 ∧
      ∀ i ∈ l, (g i).den.toPoly ∣ (l.foldr (fun i acc => lcmX (g i).den acc) 1).toPoly := by
  induction l with
  | nil => exact ⟨one_ne_zero, fun i hi => absurd hi List.not_mem_nil⟩
  | cons j l ih =>
    obtain ⟨h1, h2, h3⟩ := lcmX_spec (g j).den (l.foldr (fun i acc => lcmX (g i).den acc) 1)
    refine ⟨h3 (g j).den_ne_zero ih.1, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h1
    · exact (ih.2 i hi).trans h2

/-- The constant splitting of `1` passes its check. -/
theorem splitOne_check [Differential K] (η : Poly K) :
    (⟨1, 1, 1, 1, 0, 1, 1, 0, 0⟩ : SplitEvX K).check η 1 = true := by
  simp only [SplitEvX.check, Bool.and_eq_true, polyDM_one]
  refine ⟨⟨⟨⟨⟨decide_eq_true (one_mul 1).symm, decide_eq_true (one_mul 1).symm⟩,
    decide_eq_true (by rw [pow_zero, one_mul])⟩, decide_eq_true (by rw [one_mul, MulZeroClass.zero_mul,
      add_zero])⟩, decide_eq_true (MulZeroClass.mul_zero 1).symm⟩, decide_eq_true one_ne_zero⟩

/-- **The normal-denominator witness passes its check** (primitive case, model without new
constants; row 1). -/
theorem ndWit_checkLI [CharZero K] [Differential K] {k : Type*} [Field k] [CharZero k]
    [Differential k] (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (C (φ η₀))) {m : ℕ} (g : Fin m → RatFn K) :
    (ndWit (CompPoly.CPolynomial.C η₀) g).checkLI (CompPoly.CPolynomial.C η₀) g = true := by
  set η : Poly K := CompPoly.CPolynomial.C η₀
  set e := (List.finRange m).foldr (fun i acc => lcmX (g i).den acc) 1
  obtain ⟨he, hdvd⟩ := foldr_lcmX_spec g (List.finRange m)
  have hse := splitWit_check φ hD η₀ hnc e he
  set se := splitWit η e
  have hdn : se.dn = e := rfl
  have hc₀ : (gcdWit 1 se.dn).g = 1 := gcdWit_one _
  have hc₂ : (gcdWit (gcdWit 1 se.dn).g (Poly.polyDM η (gcdWit 1 se.dn).g)).g = 1 := by
    rw [hc₀]; exact gcdWit_one _
  set c₁ := gcdWit se.dn (Poly.polyDM η se.dn)
  have hc1div : CompPoly.CPolynomial.divR c₁.g 1 = c₁.g := by
    have := eq_mul_divR_of_dvd (a := 1) (b := c₁.g)
      (by rw [CompPoly.CPolynomial.toPoly_one]; exact one_dvd _)
    rw [one_mul] at this; exact this.symm
  have hmon : c₁.g.leadingCoeff = 1 := gcdWit_monic _ _ (Or.inl (hdn ▸ he))
  simp only [ndWit, ParamNormalDenomEvX.checkLI, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨decide_eq_true he, splitOne_check η⟩, fun i => decide_eq_true
    (eq_mul_divR_of_dvd (hdvd i (List.mem_finRange i)))⟩, hse⟩,
    (gcdWit_check _ _).1⟩, (gcdWit_check _ _).1⟩, (gcdWit_check _ _).1⟩, decide_eq_true ?_⟩,
    decide_eq_true ?_⟩
  · rw [hc₂, mul_one, hc1div]
  · rw [hc₂, hc1div]; exact hmon

end Risch.Run
