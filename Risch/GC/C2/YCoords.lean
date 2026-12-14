import Risch.GC.C2.ThetaModel
import Risch.GC.K.PrinComplete

/-!
# ADR 0065 C2, transport item 3: `y`'s coordinates in the checked basis

`ycoordsB B n`: `cⱼ = denⱼ · det(N with column j := e₁) / det N`, where `N` is `B`'s numerator matrix in the
`y`-power basis (`numMat`, nonsingular by C1's `BasisFacts.det`). **`vecL_ycoordsB`**: these are `y`'s coordinates
(the divisions are exact because `y` is integral: `exists_coords`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

section Exec

variable {K : Type} [Field K] [DecidableEq K]

/-- `B`'s numerator matrix (row `i`: the `yⁱ` coefficient; column `j`: the basis element). -/
def numMatB (B : OrderBasis K) (n : ℕ) : Mat K :=
  (List.range n).map fun i => (List.range n).map fun j => lget (B.num.getD j []) i

/-- **`y`'s coordinates in `B`** (Cramer). -/
def ycoordsB (B : OrderBasis K) (n : ℕ) : List (Poly K) :=
  (List.range n).map fun j =>
    lget B.den j * mdet (colRepK (numMatB B n) n j (unitV n 1)) n / mdet (numMatB B n) n

end Exec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

omit [CharZero K] in
lemma lget_numPolyL_foldl (B : OrderBasis K) (n : ℕ) (u : List (Poly K)) (i : ℕ) :
    ∀ m, lget ((List.range m).foldl (fun acc j => ladd acc (lscale (lget u j * denExcept B n j)
      (B.num.getD j []))) []) i = ∑ j ∈ Finset.range m, lget u j * denExcept B n j * lget (B.num.getD j []) i := by
  intro m
  induction m with
  | zero => simp [lget]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lget_ladd, ih, lget_lscale,
      Finset.sum_range_succ]

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

omit [CharZero K] in
lemma mget_numMatB (n i j : ℕ) (hi : i < n) (hj : j < n) :
    mget (numMatB B n) i j = lget (B.num.getD j []) i := by
  simp [numMatB, mget, hi, hj]

/-- **`ycoordsB` gives `y`.** -/
theorem vecL_ycoordsB (hB : checkMax C B mc = true) (hmax : BasisFacts C B mc) :
    vecL B C (ycoordsB B C.n) = yF C := by
  classical
  have hv := hmax.order.valid
  obtain ⟨c', hlen, hc'⟩ := exists_coords hB (yF C) (Risch.GC.K.isIntegral_yF C)
  set n := C.n
  set L : K[X] := tp (denExcept B n n)
  set E : Fin n → K[X] := fun j => tp (denExcept B n j)
  set A : Matrix (Fin n) (Fin n) K[X] := Matrix.of fun i j => tp (lget (B.num.getD j []) i)
  set wv : Fin n → K[X] := fun j => tp (lget c' j) * E j
  have hL0 : L ≠ 0 := by
    intro h0
    have := hmax.order.den_ne
    rw [show L = tp (denExcept B n n) from rfl, toPoly_denAll] at h0
    obtain ⟨k, hk, hk0⟩ := List.prod_eq_zero_iff.1 h0 |> fun h => List.mem_map.1 h
    exact this k (List.mem_range.1 hk) (CPolynomial.toPoly_injective (by rw [hk0, CPolynomial.toPoly_zero]))
  -- `A·w = L·e₁` from `y·L = Σ c'ⱼ·Eⱼ·numⱼ`
  have hn1 : 1 < n := by omega
  have hAw : Matrix.mulVec A wv = L • Pi.single (⟨1, hn1⟩ : Fin n) 1 := by
    have h1 := vecL_mul_den hmax c'
    rw [hc', yval_eq_sum (C := C) _ n (length_numPolyL hmax c')] at h1
    -- coefficients
    have hco : ∀ i < n, tp (lget (numPolyL B n c') i) = if i = 1 then L else 0 := by
      have hsum : ∑ i ∈ Finset.range n, (algebraMap K[X] (RatFunc K) (tp (lget (numPolyL B n c') i) -
          if i = 1 then L else 0)) • yF C ^ i = 0 := by
        have hy : yF C * algebraMap K[X] (FF C) L = ∑ i ∈ Finset.range n,
            algebraMap K[X] (FF C) (if i = 1 then L else 0) * yF C ^ i := by
          rw [Finset.sum_eq_single 1 (fun b _ hb => by rw [if_neg hb, map_zero, zero_mul])
            (fun h => absurd (Finset.mem_range.2 hn1) h), if_pos rfl, pow_one, mul_comm]
        simp only [map_sub, sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        simp only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
        rw [← h1, hy]
      intro i hi
      have := powers_indep C hv.1 _ hsum i hi
      rw [map_sub, sub_eq_zero] at this
      exact (IsFractionRing.injective K[X] (RatFunc K)) this
    funext i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have h2 := hco i i.2
    rw [numPolyL, lget_numPolyL_foldl, CPolynomial.toPoly_sum, ← Fin.sum_univ_eq_sum_range
      (fun j => tp (lget c' j * denExcept B n j * lget (B.num.getD j []) i))] at h2
    rw [show L * (if i = (⟨1, hn1⟩ : Fin n) then (1 : K[X]) else 0) = if (i : ℕ) = 1 then L else 0 by
      split_ifs with h3 h4 h4 <;> simp_all [Fin.ext_iff], ← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, wv, E, Matrix.of_apply, CPolynomial.toPoly_mul]
    ring
  -- Cramer
  have hA0 : A.det ≠ 0 := by
    have h := hmax.det
    rw [← CPolynomial.toPoly_injective.ne_iff, toPoly_mdet, CPolynomial.toPoly_zero] at h
    convert h using 2
    ext i j
    rw [toMat, Matrix.of_apply, mget_numMat B n i j i.2 j.2]
    rfl
  have hcr : ∀ j : Fin n, L * (A.updateCol j (Pi.single (⟨1, hn1⟩ : Fin n) 1)).det = A.det * wv j := by
    intro j
    rw [← Matrix.det_updateCol_smul, ← hAw, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul]
  have hcol : ∀ j : Fin n, tp (mdet (colRepK (numMatB B n) n j (unitV n 1)) n) =
      (A.updateCol j (Pi.single (⟨1, hn1⟩ : Fin n) 1)).det := by
    intro j
    rw [toPoly_mdet]
    congr 1
    ext r c : 2
    rw [toMat, Matrix.of_apply, mget_colRepK _ _ _ _ r.2 c.2, Matrix.updateCol_apply]
    by_cases hc : c = j
    · rw [if_pos (congrArg Fin.val hc), if_pos hc]
      simp only [unitV, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2,
        Option.map_some, Option.getD_some, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> simp
    · rw [if_neg (fun h => hc (Fin.ext h)), if_neg hc, mget_numMatB _ _ _ r.2 c.2]
      rfl
  have hcoord : ∀ j : Fin n, tp (lget (ycoordsB B n) j) = tp (lget c' j) := by
    intro j
    have hlj : lget (ycoordsB B n) j =
        lget B.den j * mdet (colRepK (numMatB B n) n j (unitV n 1)) n / mdet (numMatB B n) n := by
      simp only [lget, ycoordsB, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2,
        Option.map_some, Option.getD_some]
    have hdA : tp (mdet (numMatB B n) n) = A.det := by
      rw [toPoly_mdet]
      congr 1
      ext i k
      rw [toMat, Matrix.of_apply, mget_numMatB _ _ _ i.2 k.2]
      rfl
    have hEd : E j * tp (lget B.den j) = L := toPoly_denExcept_mul B n j j.2
    have key : tp (lget B.den j) * (A.updateCol j (Pi.single (⟨1, hn1⟩ : Fin n) 1)).det = A.det * tp (lget c' j) := by
      apply mul_left_cancel₀ hL0
      have := hcr j
      simp only [wv] at this
      calc L * (tp (lget B.den j) * (A.updateCol j (Pi.single (⟨1, hn1⟩ : Fin n) 1)).det)
          = tp (lget B.den j) * (L * (A.updateCol j (Pi.single (⟨1, hn1⟩ : Fin n) 1)).det) := by ring
        _ = tp (lget B.den j) * (A.det * (tp (lget c' j) * E j)) := by rw [this]
        _ = L * (A.det * tp (lget c' j)) := by rw [← hEd]; ring
    rw [hlj, Risch.Poly.toPoly_div', CPolynomial.toPoly_mul, hcol, key, hdA, mul_div_cancel_left₀ _ hA0]
  rw [← hc']
  exact vecL_ext fun i hi => CPolynomial.toPoly_injective (hcoord ⟨i, hi⟩)

end Risch.GC.C2
