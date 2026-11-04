import Risch.Run.TToZ
import Risch.Run.DynGcdTotal

/-!
# Core 3, leaf form: `rootSumsB_root_gcd` (ADR 0005 P10c status 7, Appendix I v2 §4)
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {k : Type*} [Field k] [CharZero k]
  (φ : K →+* k) (α : k)

/-- `tConst d` evaluates to `d`. -/
theorem evalAt_tConst (d : Poly K) : evalAt φ (tConst d) α = pm φ d := by
  rw [evalAt_def]
  unfold tConst
  rw [List.length_map, List.length_range]
  conv_rhs => rw [Polynomial.as_sum_range' (pm φ d) (d.natDegree + 1)
    (by rw [natDegree_pm]; omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    evZ_apply, pm_C, Polynomial.eval_C, coeff_pm, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- `tRT` evaluates to `a − α·B` at a root of `R`. -/
theorem evalAt_tRT (R : Poly ℚ) (hα : ((CompPoly.CPolynomial.toPoly R).map (Rat.castHom k)).IsRoot α)
    (a B : Poly K) :
    evalAt φ (tRT (toK K R) a B) α = pm φ a - Polynomial.C α * pm φ B := by
  rw [evalAt_def]
  unfold tRT
  rw [List.length_map, List.length_range]
  set N := max a.natDegree B.natDegree + 1
  have hA := Polynomial.as_sum_range' (pm φ a) N (by rw [natDegree_pm]; omega)
  have hB := Polynomial.as_sum_range' (pm φ B) N (by rw [natDegree_pm]; omega)
  rw [hA, hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    evZ_eRed R hα, map_sub, map_mul, evZ_apply, evZ_apply, evZ_apply, pm_C, pm_C, pm_X,
    Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, coeff_pm, coeff_pm,
    ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_sub, map_mul]
  ring

variable {φ α}

/-- A gcd from `dynGcd` has reduced entries. -/
theorem dynGcd_gcd_red [ToRat K] (R : Poly ℚ) (hR : toK K R ≠ 0) :
    ∀ (fuel : ℕ) (p q S : List (Poly K)), dynGcd R fuel p q = .gcd S →
      ∀ x ∈ S, IsRed (toK K R) x
  | 0, _, _, _, h => by cases h
  | fuel + 1, p, q, S, h => by
    unfold dynGcd at h
    simp only at h
    split_ifs at h
    · split at h
      · cases h
      · split at h
        · cases h
          intro x hx
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
          exact isRed_eRed _ _ hR
        · cases h
        · cases h
    · split at h
      · exact dynGcd_gcd_red R hR fuel _ _ S h
      · cases h
      · cases h

/-- A reduced entry has degree below the modulus. -/
theorem natDegree_lt_of_isRed {RK x : Poly K} (h : IsRed RK x) (h1 : 1 ≤ RK.natDegree) :
    x.natDegree < RK.natDegree := by
  have hRK' : RK.toPoly ≠ 0 := fun h0 => by
    rw [CompPoly.CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at h1; omega
  have hRK : RK ≠ 0 := fun h0 => hRK' (by rw [h0, CompPoly.CPolynomial.toPoly_zero])
  by_cases hx : x.toPoly = 0
  · rw [CompPoly.CPolynomial.natDegree_toPoly, hx, Polynomial.natDegree_zero]; omega
  have := congrArg CompPoly.CPolynomial.toPoly h
  rw [toPoly_eRed _ _ hRK] at this
  rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly RK, ← this]
  exact Polynomial.natDegree_mod_lt _ (by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; omega)

variable [ToRat K] [Differential K]

/-- What a leaf records. -/
theorem rootSumOfS_spec (η₀ : K) (R : Poly ℚ) (S : List (Poly K)) (r : RootSumG (Frac K))
    (h : rootSumOfS η₀ R S = some r) : r.R = R ∧ r.S = tToZ S R.natDegree := by
  unfold rootSumOfS at h
  simp only at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩

/-- A root sum needs a nonzero modulus. -/
theorem rootSumOfS_R_ne_zero (η₀ : K) (S : List (Poly K)) (r : RootSumG (Frac K))
    (h : rootSumOfS η₀ 0 S = some r) : False := by
  unfold rootSumOfS at h
  simp only at h
  split_ifs at h with hx
  apply hx
  left
  have h0 : tToZ S (0 : Poly ℚ).natDegree = 0 := by
    rw [show (0 : Poly ℚ).natDegree = 0 by
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
        Polynomial.natDegree_zero]]
    apply CompPoly.CPolynomial.toPoly_injective
    ext m
    rw [← CompPoly.CPolynomial.coeff_toPoly, tToZ, CompPoly.CPolynomial.coeff_ofArray,
      CompPoly.CPolynomial.toPoly_zero, Polynomial.coeff_zero]
    simp
  have h0' : toK (Frac K) (0 : Poly ℚ) = 0 := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [toPoly_toK, CompPoly.CPolynomial.toPoly_zero, Polynomial.map_zero,
      CompPoly.CPolynomial.toPoly_zero]
  rw [h0, h0']
  rw [xgcdUFuel]
  simp

/-- **The leaves** of a successful `rootSumsB`. -/
theorem rootSumsB_leaf (η₀ : K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly ℚ)
    (rs : List (RootSumG (Frac K))), rootSumsB η₀ a B d fuel R = some rs → ∀ r ∈ rs,
      ∃ S, dynGcd r.R (d.natDegree + 2) (tConst d) (tRT (toK K r.R) a B) = .gcd S ∧
        rootSumOfS η₀ r.R S = some r
  | 0, _, _, h => by cases h
  | fuel + 1, R, rs, h => by
    unfold rootSumsB at h
    split at h
    · rename_i S hS
      cases hr : rootSumOfS η₀ R S with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        intro r' hr'
        rw [List.mem_singleton.mp hr']
        have hR := (rootSumOfS_spec η₀ R S r hr).1
        exact ⟨S, by rw [hR]; exact hS, by rw [hR]; exact hr⟩
    · split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact rootSumsB_leaf η₀ a B d fuel _ l₁ h₁ r hr
        · exact rootSumsB_leaf η₀ a B d fuel _ l₂ h₂ r hr
      · cases h
    · cases h

/-- A root sum's modulus with a root has degree at least `1`. -/
theorem one_le_natDegree_of_root (R : Poly ℚ) (hR : R ≠ 0) {α : k}
    (hα : ((CompPoly.CPolynomial.toPoly R).map (Rat.castHom k)).IsRoot α) : 1 ≤ R.natDegree := by
  by_contra h0
  have h0' : (CompPoly.CPolynomial.toPoly R).natDegree = 0 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0', Polynomial.map_C, Polynomial.IsRoot,
    Polynomial.eval_C, map_eq_zero_iff _ (Rat.castHom k).injective] at hα
  apply hR
  apply CompPoly.CPolynomial.toPoly_injective
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0', hα, map_zero, CompPoly.CPolynomial.toPoly_zero]

/-- **Core 3, leaf form** (Appendix I v2 §4, signed off): at every root `α` of a leaf's `R`, its `S`
evaluates to the monic gcd `gcd(d, a − α·B)`. -/
theorem rootSumsB_root_gcd {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (η₀ : K)
    (a B d : Poly K) (fuel : ℕ) (R : Poly ℚ) (rs : List (RootSumG (Frac K)))
    (h : rootSumsB η₀ a B d fuel R = some rs) (r : RootSumG (Frac K)) (hr : r ∈ rs) (α : k)
    (hα : ((CompPoly.CPolynomial.toPoly r.R).map (Rat.castHom k)).IsRoot α) :
    ∃ G : k[X], G.Monic ∧ G ∣ pm φ d ∧ G ∣ pm φ a - Polynomial.C α * pm φ B ∧
      (∀ w : k[X], w ∣ pm φ d → w ∣ pm φ a - Polynomial.C α * pm φ B → w ∣ G) ∧
      ((CompPoly.CPolynomial.toPoly r.S).map (psiF φ)).eval (algebraMap k (RatFunc k) α) =
        algebraMap k[X] (RatFunc k) G := by
  obtain ⟨S, hS, hrs⟩ := rootSumsB_leaf η₀ a B d fuel R rs h r hr
  have hSr := (rootSumOfS_spec η₀ r.R S r hrs).2
  have hR0 : r.R ≠ 0 := fun h0 => rootSumOfS_R_ne_zero η₀ S r (h0 ▸ hrs)
  have h1 := one_le_natDegree_of_root r.R hR0 hα
  have hKdeg : (toK K r.R).natDegree = r.R.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_toK,
      Polynomial.natDegree_map_eq_of_injective (Rat.castHom K).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]
  have hRK : toK K r.R ≠ 0 := fun h0 => by
    rw [h0, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at hKdeg; omega
  have hSdeg : ∀ x ∈ S, x.natDegree < r.R.natDegree := fun x hx => by
    rw [← hKdeg]
    exact natDegree_lt_of_isRed (dynGcd_gcd_red r.R hRK _ _ _ S hS x hx) (by omega)
  obtain ⟨hm, hp, hq, hg⟩ := dynGcd_spec r.R _ _ _ S hS φ α hα
  simp only [evalAt_tConst, evalAt_tRT φ α r.R hα] at hp hq hg
  exact ⟨evalAt φ S α, hm, hp, hq, hg, by rw [hSr]; exact tToZ_eval φ S _ hSdeg α⟩

end Risch.Run
