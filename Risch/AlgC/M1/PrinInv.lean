import Risch.AlgC.M1.PrinBwd

/-!
# ADR 0054 stage M1e: `invOf` succeeds (M1-S11 completeness, part 3)

If some `u′₀` within the degree bounds for `−D(∞)` has `vecL u · vecL u′₀ = δδ′`, then `invOf`
returns `u′` whose product with `u` has the coordinates of `δδ′·1` (`invOf_some`): the system's
rows are the coefficients of the product (`tp_prodCoords_combU`, linear in `u′`), the system is
solvable, so `solve` answers a solution (`solve_spec`), and every coefficient is a row (the degree
bound `D2`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial Matrix

local notation "tp" => CPolynomial.toPoly

section
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma tp_symm (p : ℚ[X]) : tp (CPolynomial.ringEquiv.symm p) = p :=
  CPolynomial.ringEquiv.apply_symm_apply p

lemma tp_injective {p q : PQ} (h : tp p = tp q) : p = q := CPolynomial.ringEquiv.injective h

/-- **Coordinates are unique** (as functions). -/
lemma coords_unique (hS : superM1 C = true) (p q : ℕ → ℚ[X])
    (h : ∑ k ∈ Finset.range C.n, ιA (p k) * yF C ^ k = ∑ k ∈ Finset.range C.n, ιA (q k) * yF C ^ k) :
    ∀ k < C.n, p k = q k := by
  let L : (ℕ → ℚ[X]) → List PQ := fun f => (List.range C.n).map fun k => CPolynomial.ringEquiv.symm (f k)
  have hL : ∀ f k, k < C.n → tp (lget (L f) k) = f k := fun f k hk => by
    simp only [L, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, tp_symm]
  have hv : ∀ f, vecL (powB C.n) C (L f) = ∑ k ∈ Finset.range C.n, ιA (f k) * yF C ^ k := fun f => by
    rw [vecL_powB]
    exact Finset.sum_congr rfl fun k hk => by rw [hL f k (Finset.mem_range.1 hk)]
  intro k hk
  have := lget_eq_of_vecL_eq (u := L p) (v := L q) (checkC01_basis (checkC01_mcPow C hS)) (by rw [hv p, hv q]; exact h) k hk
  rw [← hL p k hk, ← hL q k hk, this]

/-- **The product is linear in `u′`.** -/
lemma tp_prodCoords_combU (hS : superM1 C = true) (u : List PQ) (us : List (ℕ × ℕ)) (x : ℕ → ℚ)
    (i : ℕ) (hi : i < C.n) :
    tp (lget (prodCoords C.n (mcPow C) u (combU C.n us x)) i) = ∑ c ∈ Finset.range us.length,
      Polynomial.C (x c) * tp (lget (prodCoords C.n (mcPow C) u
        (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) i) := by
  have hmax := checkC01_basis (checkC01_mcPow C hS)
  refine coords_unique hS (fun k => tp (lget (prodCoords C.n (mcPow C) u (combU C.n us x)) k)) (fun k => ∑ c ∈ Finset.range us.length, Polynomial.C (x c) *
    tp (lget (prodCoords C.n (mcPow C) u (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) k)) ?_ i hi
  rw [← vecL_powB, show prodCoords C.n (mcPow C) u (combU C.n us x) = cmul (mcPow C) C.n u (combU C.n us x)
    from rfl, vecL_cmul hmax, vecL_combU, Finset.mul_sum]
  have hP : ∀ c, vecL (powB C.n) C u * vecL (powB C.n) C (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) =
      ∑ k ∈ Finset.range C.n, ιA (tp (lget (prodCoords C.n (mcPow C) u
        (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) k)) * yF C ^ k := fun c => by
    rw [← vecL_powB, show prodCoords C.n (mcPow C) u _ = cmul (mcPow C) C.n u _ from rfl, vecL_cmul hmax]
  simp_rw [mul_left_comm (vecL (powB C.n) C u), hP, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul]; ring

lemma natDegree_lget_le_maxDeg (P : List PQ) (i : ℕ) : (lget P i).natDegree ≤ maxDeg P := by
  unfold maxDeg
  rw [List.foldl_map]
  by_cases hi : i < P.length
  · have := (le_foldl_max' P (fun p : PQ => p.natDegree) 0).2 _ (List.getElem_mem hi)
    rwa [show lget P i = P[i] by
      simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]]
  · rw [lget_eq_zero (by omega)]
    rw [show (0 : PQ).natDegree = 0 by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, natDegree_zero]]
    exact Nat.zero_le _

end

end Risch.AlgC.M1
