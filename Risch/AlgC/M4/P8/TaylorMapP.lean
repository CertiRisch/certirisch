import Risch.AlgC.M4.BranchA
import Risch.AlgC.M2.RB.BCK
import Risch.G5.K.Defs

/-!
# ADR 0062 P8 (P8-S3): the base-point data along a field embedding

For a field embedding `f : K →+* K'` and a point `A = (x, y)` of `C` with `F_y(A) ≠ 0`, the data the base-point rows
read move along `f`: `evalAt`, `F_y`, the fibre, the branch at `A` (`branchA`, by uniqueness), the Taylor matrix
`taylorP` and its determinant `detK`. Used to move a ℚ base point to `Kᵢ` (P8-D5 (A)) and the `NF(φ)` base point to
the compositum (P8-D5 (B)).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial Risch.GC Risch.AlgC.M2 Risch.AlgC.M4

variable {K K' : Type} [Field K] [Field K'] (f : K →+* K')

lemma evalAt_map (F : K[X][X]) (x y : K) :
    evalAt (F.map (mapRingHom f)) (f x) (f y) = f (evalAt F x y) := by
  unfold evalAt
  rw [eval_map, eval_map, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun q => ?_
  simp only [RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom]
  rw [eval_map, eval₂_at_apply]

lemma evalSerL_map (F : K[X][X]) (Xs Ys : PowerSeries K) :
    evalSerL (F.map (mapRingHom f)) (PowerSeries.map f Xs) (PowerSeries.map f Ys) =
      PowerSeries.map f (evalSerL F Xs Ys) := by
  unfold evalSerL
  rw [eval_map, eval_map, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun q => ?_
  simp only [RingHom.comp_apply, coe_mapRingHom, coe_eval₂RingHom]
  rw [eval₂_map, Polynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun c => ?_
  simp

lemma constantCoeff_map' (B : PowerSeries K) :
    PowerSeries.constantCoeff (PowerSeries.map f B) = f (PowerSeries.constantCoeff B) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma powerSeries_map_inv (B : PowerSeries K) : PowerSeries.map f B⁻¹ = (PowerSeries.map f B)⁻¹ := by
  by_cases h : PowerSeries.constantCoeff B = 0
  · have h' : PowerSeries.constantCoeff (PowerSeries.map f B) = 0 := by rw [constantCoeff_map', h, map_zero]
    rw [PowerSeries.inv_eq_zero.2 h, PowerSeries.inv_eq_zero.2 h', map_zero]
  · have h' : PowerSeries.constantCoeff (PowerSeries.map f B) ≠ 0 := by
      rw [constantCoeff_map']; exact (map_ne_zero f).2 h
    have hm : PowerSeries.map f B⁻¹ * PowerSeries.map f B = 1 := by
      rw [← map_mul, mul_comm, PowerSeries.mul_inv_cancel B h, map_one]
    exact (PowerSeries.eq_inv_iff_mul_eq_one h').2 hm

variable [DecidableEq K] [DecidableEq K'] [CharZero K] [CharZero K']

/-- **The branch at `A` moves along `f`** (`branchA_unique`). -/
lemma branchA_map (C : Curve K) (x y : K) (hA : evalAt C.toPoly x y = 0)
    (hfy : evalAt (derivative C.toPoly) x y ≠ 0) :
    branchA (curveMap f C) (f x) (f y) = PowerSeries.map f (branchA C x y) := by
  obtain ⟨hB, hB0⟩ := branchA_spec C x y hA hfy
  have hA' : evalAt (curveMap f C).toPoly (f x) (f y) = 0 := by
    rw [toPoly_curveMap, evalAt_map, hA, map_zero]
  have hfy' : evalAt (derivative (curveMap f C).toPoly) (f x) (f y) ≠ 0 := by
    rw [toPoly_curveMap, derivative_map, evalAt_map]; exact (map_ne_zero f).2 hfy
  have hX : PowerSeries.C (f x) + PowerSeries.X = PowerSeries.map f (PowerSeries.C x + PowerSeries.X) := by
    rw [map_add, PowerSeries.map_C, PowerSeries.map_X]
  refine (branchA_unique (curveMap f C) (f x) (f y) hA' hfy' _ ?_ ?_).symm
  · rw [toPoly_curveMap, hX, evalSerL_map, hB, map_zero]
  · rw [constantCoeff_map', hB0]

lemma taylorEntry_map (C : Curve K) (x y : K) (hA : evalAt C.toPoly x y = 0)
    (hfy : evalAt (derivative C.toPoly) x y ≠ 0) (i j k : ℕ) :
    taylorEntry (curveMap f C) (f x) (f y) i j k = f (taylorEntry C x y i j k) := by
  unfold taylorEntry
  have hX : PowerSeries.C (f x) + PowerSeries.X = PowerSeries.map f (PowerSeries.C x + PowerSeries.X) := by
    rw [map_add, PowerSeries.map_C, PowerSeries.map_X]
  have hmono : (monomial j (monomial i (1 : K'))) = (monomial j (monomial i (1 : K))).map (mapRingHom f) := by
    simp [Polynomial.map_monomial]
  rw [branchA_map f C x y hA hfy, hX, hmono, evalSerL_map, toPoly_curveMap, derivative_map, evalSerL_map,
    ← powerSeries_map_inv, ← map_mul, PowerSeries.coeff_map]

lemma taylorP_map (C : Curve K) (x y : K) (hA : evalAt C.toPoly x y = 0)
    (hfy : evalAt (derivative C.toPoly) x y ≠ 0) (d : ℕ) :
    taylorP (curveMap f C) (f x) (f y) d = (taylorP C x y d).map (List.map f) := by
  unfold taylorP
  rw [List.map_map]
  refine List.map_congr_left fun ij _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  rw [taylorEntry_map f C x y hA hfy]

lemma detK_map (M : List (List K)) : Risch.GC.K.detK (M.map (List.map f)) = f (Risch.GC.K.detK M) := by
  induction h : M.length using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    match M with
    | [] => simp [Risch.GC.K.detK]
    | r :: rs =>
      rw [List.map_cons, Risch.GC.K.detK, Risch.GC.K.detK, map_list_sum, List.length_map, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, map_mul]
      have hs : Risch.GC.K.sgetK (r.map f) j = f (Risch.GC.K.sgetK r j) := by
        unfold Risch.GC.K.sgetK
        rw [show (0 : K') = f 0 from (map_zero f).symm, List.getD_map]
      have hrs : (rs.map (List.map f)).map (fun row => row.eraseIdx j) =
          (rs.map fun row => row.eraseIdx j).map (List.map f) := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun row _ => ?_
        simp only [Function.comp_apply, List.eraseIdx_map]
      rw [hs, hrs, ih (rs.map fun row => row.eraseIdx j).length (by simp at h; simp; omega) _ rfl]
      split_ifs <;> simp

lemma fibre_map (C : Curve K) (x : K) : fibre (curveMap f C) (f x) = (fibre C x).map f := by
  unfold fibre
  rw [toPoly_curveMap, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun q => ?_
  simp only [RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom]
  rw [eval_map, eval₂_at_apply]

end Risch.AlgC.M4.P8
