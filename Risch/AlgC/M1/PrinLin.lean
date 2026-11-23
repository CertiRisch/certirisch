import Risch.AlgC.M1.PrinSpec

/-!
# ADR 0054 stage M1e: the linearity of `prinOf`'s conditions (for M1-S11's completeness)

`prinOf`'s matrix applied to `v` is `condAll` of `combU v` (`mulVec_condAll`): each condition is a
`θ`-coordinate of a coefficient of the true series of `vecL u` below the precision, a linear
function of `u` (as in `band_rows_zero`), and `vecL (combU v) = Σ v_c · vecL (monoU c)`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial

local notation "tp" => CPolynomial.toPoly

/-! ## `combU` -/

lemma lget_foldl_ladd (f : ℕ → List PQ) (init : List PQ) (N i : ℕ) :
    lget ((List.range N).foldl (fun acc c => ladd acc (f c)) init) i =
      lget init i + ∑ c ∈ Finset.range N, lget (f c) i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lget_ladd, ih,
      Finset.sum_range_succ, add_assoc]

lemma length_foldl_ladd' (f : ℕ → List PQ) (init : List PQ) (n N : ℕ) (hi : init.length = n)
    (hf : ∀ c, (f c).length = n) : ((List.range N).foldl (fun acc c => ladd acc (f c)) init).length = n := by
  induction N with
  | zero => simpa using hi
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ladd, List.length_map,
      List.length_range, ih, hf, max_self]

lemma length_monoU (n i j : ℕ) : (monoU n i j).length = n := by simp [monoU]

lemma length_combU (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → ℚ) : (combU n us v).length = n :=
  length_foldl_ladd' _ _ n _ (by simp) fun c => by simp [lscale, length_monoU]

lemma lget_combU (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → ℚ) (i : ℕ) :
    lget (combU n us v) i = ∑ c ∈ Finset.range us.length,
      pC (v c) * lget (monoU n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) i := by
  unfold combU
  rw [lget_foldl_ladd]
  have h0 : lget ((List.range n).map fun _ => (0 : PQ)) i = 0 := by
    by_cases hi : i < n
    · simp [lget, List.getD_eq_getElem?_getD, hi]
    · exact lget_eq_zero (by simp; omega)
  rw [h0, zero_add]
  exact Finset.sum_congr rfl fun c _ => lget_lscale _ _ _

section VecL
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma vecL_combU (us : List (ℕ × ℕ)) (v : ℕ → ℚ) :
    vecL (powB C.n) C (combU C.n us v) = ∑ c ∈ Finset.range us.length,
      ιA (Polynomial.C (v c)) * vecL (powB C.n) C (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) := by
  simp only [vecL_powB, lget_combU, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htp : ∀ (f : ℕ → PQ) (S : Finset ℕ), tp (∑ c ∈ S, f c) = ∑ c ∈ S, tp (f c) := fun f S =>
    map_sum (CPolynomial.ringEquiv (R := ℚ)) f S
  rw [htp, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [CPolynomial.toPoly_mul, Risch.NumField.toPoly_pC, map_mul, mul_assoc]
end VecL

end Risch.AlgC.M1
