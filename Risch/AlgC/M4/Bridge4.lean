import Risch.AlgC.M4.BranchA
import Risch.AlgC.M4.ParAt

/-!
# ADR 0062: B4 (the checker's Taylor coefficients over `K`, read in `ℂ_p`)

A's branch over `K` (`branchA`), mapped coefficientwise through `σ`, is a branch of `F^σ` through `σ(A)` over `ℂ_p`;
by Hensel uniqueness (`F_y(A)` a unit) it is the given one, and the Taylor coefficients follow.
-/

open Polynomial Risch.GC

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem toZp_coe (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ((toZp x : ℤ_[p]) : ℚ_[p]) = x := by
  simp [toZp, hx]

theorem coeff_sum_monomial {R : Type*} [Semiring R] (s : Finset ℕ) (g : ℕ → R) (n : ℕ) :
    (∑ i ∈ s, monomial i (g i)).coeff n = if n ∈ s then g n else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_monomial]; rw [Finset.sum_ite_eq']

theorem jz_toZp (σ : K →+* ℚ_[p]) (c : K) (hc : ‖σ c‖ ≤ 1) : jz (toZp (σ c)) = embC σ c := by
  show algebraMap ℚ_[p] ℂ_[p] ((toZp (σ c) : ℤ_[p]) : ℚ_[p]) = _
  rw [toZp_coe _ hc]; rfl

theorem coeff_bivσ (σ : K →+* ℚ_[p]) (a : K[X][X]) (i j : ℕ) :
    ((bivσ σ a).coeff i).coeff j = toZp (σ ((a.coeff i).coeff j)) := by
  classical
  have h0 : toZp (σ 0) = (0 : ℤ_[p]) := by
    apply PadicInt.ext
    rw [map_zero, toZp_coe 0 (by simp), PadicInt.coe_zero]
  rw [bivσ, coeff_sum_monomial]
  split_ifs with hi
  · rw [coeff_sum_monomial]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.mp hj, h0]
  · rw [notMem_support_iff.mp hi, Polynomial.coeff_zero, Polynomial.coeff_zero, h0]

theorem bivσ_map (σ : K →+* ℚ_[p]) (a : K[X][X]) (ha : ∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) :
    (bivσ σ a).map (mapRingHom jz) = a.map (mapRingHom (embC σ)) := by
  ext i j
  simp only [coeff_map, coe_mapRingHom, coeff_bivσ]
  exact jz_toZp σ _ (ha i j)

variable {L L' : Type} [Field L] [Field L']

theorem evalSer_eq_evalSerL (b : Biv p) (Xs Ys : PowerSeries ℂ_[p]) :
    evalSer b Xs Ys = evalSerL (b.map (mapRingHom jz)) Xs Ys := by
  rw [evalSer, evalSerL, Polynomial.map_map]
  congr 2
  exact Polynomial.ringHom_ext (fun r => by simp) (by simp)

theorem map_evalSerL (φ : L →+* L') (a : L[X][X]) (Xs Ys : PowerSeries L) :
    PowerSeries.map φ (evalSerL a Xs Ys) =
      evalSerL (a.map (mapRingHom φ)) (PowerSeries.map φ Xs) (PowerSeries.map φ Ys) := by
  rw [evalSerL_eq, evalSerL_eq, ← RingHom.comp_apply]
  show _ = ((evalHomL (PowerSeries.map φ Xs) (PowerSeries.map φ Ys)).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom φ))) a
  congr 1
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_ <;>
    (ext; simp [evalHomL])

theorem map_inv_of_cc (φ : L →+* L') (f : PowerSeries L) (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.map φ f⁻¹ = (PowerSeries.map φ f)⁻¹ := by
  have h1 : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf
  have h2 := congrArg (PowerSeries.map φ) h1
  rw [map_mul, map_one] at h2
  have hf' : PowerSeries.constantCoeff (PowerSeries.map φ f) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero φ).2 hf
  rw [PowerSeries.eq_inv_iff_mul_eq_one hf', mul_comm, h2]

theorem evalPt_eq_evalAt (b : Biv p) (x y : ℂ_[p]) : evalPt b x y = evalAt (b.map (mapRingHom jz)) x y := by
  simp only [evalPt, evalAt, Polynomial.map_map]
  congr 2
  exact Polynomial.ringHom_ext (fun r => by simp) (by simp)

theorem evalAt_map (φ : L →+* L') (a : L[X][X]) (x y : L) :
    evalAt (a.map (mapRingHom φ)) (φ x) (φ y) = φ (evalAt a x y) := by
  simp only [evalAt, Polynomial.map_map, eval_map]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact Polynomial.ringHom_ext (fun r => by simp) (by simp)

theorem int_derivative (σ : K →+* ℚ_[p]) (a : K[X][X]) (ha : ∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) :
    ∀ i j, ‖σ (((derivative a).coeff i).coeff j)‖ ≤ 1 := by
  intro i j
  rw [coeff_derivative, show ((i : K[X]) + 1) = Polynomial.C ((i : K) + 1) by simp, coeff_mul_C]
  simp only [map_mul, map_add, map_natCast, map_one, norm_mul]
  refine (mul_le_mul_of_nonneg_right (ha _ _) (norm_nonneg _)).trans ((one_mul _).le.trans ?_)
  exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℚ_[p] (i + 1)

theorem int_monomial (σ : K →+* ℚ_[p]) (i j : ℕ) :
    ∀ i' j', ‖σ (((monomial j (monomial i (1 : K))).coeff i').coeff j')‖ ≤ 1 := by
  intro i' j'
  rw [Polynomial.coeff_monomial]
  split_ifs
  · rw [Polynomial.coeff_monomial]; split_ifs <;> simp
  · simp

/-- **B4.** -/
theorem taylorEntry_embC' (σ : K →+* ℚ_[p]) [DecidableEq K] (C : Curve K)
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hchart : ‖σ (evalAt (derivative C.toPoly) xA yA)‖ = 1)
    (Ys : PowerSeries ℂ_[p]) (hY0 : PowerSeries.constantCoeff Ys = embC σ yA)
    (hY : evalSer (bivσ σ C.toPoly) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys = 0) (i j k : ℕ) :
    embC σ (taylorEntry C xA yA i j k) =
      PowerSeries.coeff k
        (evalSer (bivσ σ (monomial j (monomial i 1))) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys *
          (evalSer (bivσ σ (derivative C.toPoly)) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys)⁻¹) := by
  have hfy : evalAt (derivative C.toPoly) xA yA ≠ 0 := fun h => by
    rw [h, map_zero, norm_zero] at hchart; exact zero_ne_one hchart
  have hfy' : embC σ (evalAt (derivative C.toPoly) xA yA) ≠ 0 := (_root_.map_ne_zero _).2 hfy
  obtain ⟨hB, hB0⟩ := branchA_spec C xA yA hA hfy
  set Yb := PowerSeries.map (embC σ) (branchA C xA yA)
  have hXm : PowerSeries.map (embC σ) (PowerSeries.C xA + PowerSeries.X) = PowerSeries.C (embC σ xA) + PowerSeries.X := by
    simp
  have hmapK : ∀ a : K[X][X], (∀ i j, ‖σ ((a.coeff i).coeff j)‖ ≤ 1) →
      PowerSeries.map (embC σ) (evalSerL a (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA)) =
        evalSer (bivσ σ a) (PowerSeries.C (embC σ xA) + PowerSeries.X) Yb := fun a ha => by
    rw [map_evalSerL, evalSer_eq_evalSerL, bivσ_map σ a ha, hXm]
  have hYb : evalSer (bivσ σ C.toPoly) (PowerSeries.C (embC σ xA) + PowerSeries.X) Yb = 0 := by
    rw [← hmapK _ hint, hB, map_zero]
  have hYb0 : PowerSeries.constantCoeff Yb = embC σ yA := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hB0]
  -- `F_y` along the branches
  have hFyD : ∀ Y : PowerSeries ℂ_[p], PowerSeries.constantCoeff Y = embC σ yA →
      PowerSeries.constantCoeff (evalSer (bivσ σ (derivative C.toPoly)) (PowerSeries.C (embC σ xA) + PowerSeries.X) Y) =
        embC σ (evalAt (derivative C.toPoly) xA yA) := fun Y hY' => by
    rw [constantCoeff_evalSer, evalPt_eq_evalAt, bivσ_map σ _ (int_derivative σ _ hint)]
    simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero, hY']
    exact evalAt_map _ _ _ _
  have hder : derivative (bivσ σ C.toPoly) = bivσ σ (derivative C.toPoly) := by
    apply Polynomial.map_injective (mapRingHom jz) (Polynomial.map_injective _ jz_injective')
    rw [← derivative_map, bivσ_map σ _ hint, bivσ_map σ _ (int_derivative σ _ hint), derivative_map]
  -- uniqueness: `Ys = Yb`
  have heq : Ys = Yb := by
    set G := (bivσ σ C.toPoly).map (eval₂RingHom (PowerSeries.C.comp jz) (PowerSeries.C (embC σ xA) + PowerSeries.X))
      with hG
    refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := G) hY hYb ?_ ?_
    · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, hY0, hYb0, sub_self]; exact not_isUnit_zero
    · rw [hG, derivative_map, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, hder]
      have := hFyD Ys hY0
      exact this ▸ hfy'
  rw [heq, taylorEntry, ← PowerSeries.coeff_map, map_mul, map_inv_of_cc, hmapK _ (int_monomial σ i j),
    hmapK _ (int_derivative σ _ hint)]
  rw [constantCoeff_evalSerL, hB0]
  simpa using hfy

end Risch.AlgC.M4
