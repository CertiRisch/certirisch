import Risch.Run.DynGcdSpec
import Risch.Run.PipelineSpec

/-!
# The root sum's `S` at a root (ADR 0005 P10c, core 3 leaf form)

`tToZ S r` is the list `S` (a polynomial in `t` over `K[z]/(R)`) as a polynomial in `z` over
`K(t)`. Mapped by `psiF φ` and evaluated at `z = α`, it is `evalAt φ S α` (a polynomial in `t`),
when every entry has degree below `r`.
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] {k : Type*} [Field k]

/-- `rm` of a polynomial representative. -/
theorem rm_ofPoly (φ : K →+* k) (p : Poly K) :
    rm φ (RatFn.ofPoly p) = algebraMap k[X] (RatFunc k) (pm φ p) := by
  rw [rm_eq]
  simp [RatFn.ofPoly, pm_one]

/-- **`tToZ` at a root.** -/
theorem tToZ_eval (φ : K →+* k) (S : List (Poly K)) (r : ℕ) (hS : ∀ x ∈ S, x.natDegree < r)
    (α : k) :
    ((CompPoly.CPolynomial.toPoly (tToZ S r)).map (psiF φ)).eval (algebraMap k (RatFunc k) α) =
      algebraMap k[X] (RatFunc k) (evalAt φ S α) := by
  set T : ℕ → Poly K := fun j => CompPoly.CPolynomial.ofArray (S.map fun x => x.coeff j).toArray
  -- step 1: `tToZ` as a sum
  have h1 : CompPoly.CPolynomial.toPoly (tToZ S r) =
      ∑ j ∈ Finset.range r, Polynomial.C (Frac.mk (RatFn.ofPoly (T j))) * X ^ j := by
    ext m
    rw [← CompPoly.CPolynomial.coeff_toPoly, tToZ, CompPoly.CPolynomial.coeff_ofArray,
      Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range r)]
    by_cases hm : m < r
    · rw [if_pos (Finset.mem_range.mpr hm), Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_map, List.getElem?_range hm]
      rfl
    · rw [if_neg (by simpa using hm), Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_none (by simp; omega)]
      rfl
  -- step 2–3: push `psiF` and the evaluation through
  have hα : algebraMap k (RatFunc k) α = algebraMap k[X] (RatFunc k) (Polynomial.C α) :=
    (RatFunc.algebraMap_C α).symm
  rw [h1, Polynomial.map_sum, Polynomial.eval_finset_sum, hα]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, psiF_mk,
    rm_ofPoly, ← map_pow, ← map_mul, ← map_sum]
  congr 1
  -- step 4: coefficientwise in `t`
  ext i
  rw [Polynomial.finset_sum_coeff, evalAt]
  simp only [← Polynomial.C_pow, Polynomial.coeff_mul_C, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range S.length)]
  have hz : ∀ j, (0 : Poly K).coeff j = 0 := fun j => by
    rw [CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.toPoly_zero, Polynomial.coeff_zero]
  have hTi : ∀ j, (pm φ (T j)).coeff i = φ ((S.getD i 0).coeff j) := fun j => by
    rw [coeff_pm, CompPoly.CPolynomial.coeff_ofArray, Array.getD_eq_getD_getElem?,
      List.getElem?_toArray, List.getElem?_map]
    by_cases hi : i < S.length
    · rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getD_eq_default _ _ (by omega), hz]; simp
  simp only [hTi]
  by_cases hi : i < S.length
  · rw [if_pos (Finset.mem_range.mpr hi)]
    have hdeg : (pm φ (S.getD i 0)).natDegree < r := by
      rw [natDegree_pm, List.getD_eq_getElem _ _ hi]; exact hS _ (List.getElem_mem hi)
    rw [Polynomial.eval_eq_sum_range' hdeg]
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_pm]
  · rw [if_neg (by simpa using hi)]
    simp only [List.getD_eq_default _ _ (by omega : S.length ≤ i), hz, map_zero, zero_mul,
      Finset.sum_const_zero]

end Risch.Run
