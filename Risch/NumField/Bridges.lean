import Risch.NumField.Defs
import Risch.GC.Irreducible

/-!
# ADR 0033 N1: `toPolyZ` (Appendix A) and the CompPoly/`symRep` bridges

The integer polynomial of a list, and its relation to `polyZ`, `symRep` and `candidate`
(proof helpers for S1).
-/

open Polynomial CompPoly

namespace Risch.NumField

/-- The integer polynomial of an ascending list. -/
noncomputable def toPolyZ (cs : List ℤ) : ℤ[X] := ∑ i ∈ Finset.range cs.length, C (cs.getD i 0) * X ^ i



theorem coeff_toPolyZ (cs : List ℤ) (i : ℕ) : (toPolyZ cs).coeff i = cs.getD i 0 := by
  unfold toPolyZ
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem toPoly_polyZ (N : ℕ) [Fact (1 < N)] (cs : List ℤ) :
    CPolynomial.toPoly (polyZ N cs) = (toPolyZ cs).map (Int.castRingHom (ZMod N)) := by
  unfold polyZ toPolyZ
  rw [Risch.GC.toPoly_list_sum, List.map_map, Polynomial.map_sum]
  rw [← Risch.GC.list_sum_range]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.C_toPoly, CPolynomial.X_toPoly]

theorem symRep_intCast (N : ℕ) [Fact (1 < N)] (a : ℤ) (h : 2 * |a| < N) :
    symRep N (a : ZMod N) = a := by
  have hN : (0 : ℤ) < N := by have := (Fact.out : 1 < N); omega
  have hv := ZMod.val_intCast (n := N) a
  unfold symRep
  simp only
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha] at h
    rw [Int.emod_eq_of_lt ha (by omega)] at hv
    split_ifs with h2 <;> omega
  · rw [abs_of_neg ha] at h
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at hv
    split_ifs with h2 <;> omega

theorem symRep_cast (N : ℕ) [Fact (1 < N)] (x : ZMod N) : ((symRep N x : ℤ) : ZMod N) = x := by
  unfold symRep
  simp only
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      sub_zero]

theorem map_toPolyZ_candidate (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N))) (S : List ℕ) :
    (toPolyZ (candidate N ls S)).map (Int.castRingHom (ZMod N)) =
      CPolynomial.toPoly ((S.map fun j => ls.getD j 0).prod) := by
  set G := (S.map fun j => ls.getD j 0).prod with hG
  ext i
  rw [Polynomial.coeff_map, coeff_toPolyZ]
  unfold candidate
  rw [← hG]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < G.natDegree + 1
  · rw [List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, eq_intCast, symRep_cast,
      CPolynomial.coeff_toPoly]
  · rw [List.getElem?_eq_none (by simpa using hi)]
    simp only [Option.map_none, Option.getD_none, map_zero]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
    rw [← CPolynomial.natDegree_toPoly]; omega

theorem natDegree_toPolyZ_candidate_le (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N)))
    (S : List ℕ) :
    ∀ i, (candidate N ls S).length ≤ i → (toPolyZ (candidate N ls S)).coeff i = 0 := by
  intro i hi
  rw [coeff_toPolyZ, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

theorem candidate_getLast (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N))) (S : List ℕ)
    (h : ((S.map fun j => ls.getD j 0).prod).leadingCoeff = 1) :
    (candidate N ls S).getLast? = some 1 := by
  unfold candidate
  set G := (S.map fun j => ls.getD j 0).prod with hG
  simp only
  rw [List.range_succ, List.map_append, List.getLast?_append]
  simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.some_or]
  have hc : G.coeff G.natDegree = 1 := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly, ← Polynomial.leadingCoeff,
      ← CPolynomial.leadingCoeff_toPoly, h]
  rw [hc]
  unfold symRep
  have hN := (Fact.out : 1 < N)
  simp only [ZMod.val_one, Nat.cast_one]
  split_ifs with h2
  · rfl
  · omega

end Risch.NumField
