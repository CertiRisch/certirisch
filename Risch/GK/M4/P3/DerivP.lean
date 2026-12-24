import Risch.AlgC.M4.P3.DerivP
import Risch.GK.M1.HermExist
import Risch.GK.GCInt.Herm

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0062 P3: P3-D1 `derivP`, the derivative matrix for class P (signed off 2026-12-09)

Ported from `Risch/AlgC/M4/P3/DerivP.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class
C's class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same
bodies and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

`R = det(A)` for `A` the matrix of multiplication by `F_y` on `K(x)[y]/F` in the power basis (the norm of `F_y`);
`Q = Σ qₖ yᵏ` with `qₖ = det(A with column k := e₀)` (Cramer), so `F_y·Q ≡ R (mod F)`; `E = R / gcd(R, R′)`, the
squarefree part; `Mᵢⱼ = Wᵢⱼ·E/R` with `Wᵢ` the coordinates of `−i·yⁱ⁻¹·F_x·Q mod F` (`E·(yⁱ)′ = (E/R)·Wᵢ`; the division
is exact by H1).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P3

open Risch.AlgC.M4.P3 hiding colRepl cramer_row fyMat fy_mulVec fy_mul_qP fy_mul_ymon length_yreduce lget_qP lget_ymon mget_fyMat qP radP resP resP_ne toMat_colRepl toPoly_radP ymon yval_ymon


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch.GC.K Risch.GK.GCInt
open Risch.GC hiding hk lget_eq_zero powers_indep toMat toPoly_mdet yreduce_eq yval yval_eq_sum yval_lmul yval_yreduce

/-- `yʲ` as a coordinate list. -/
def ymon (j : ℕ) : List (Poly K) := (List.range (j + 1)).map fun k => if k = j then 1 else 0

/-- Multiplication by `F_y` modulo `F` on the power basis: column `j` holds the coordinates of `yʲ·F_y mod F`. -/
def fyMat (C : Curve K) : Mat K :=
  (List.range C.n).map fun i => (List.range C.n).map fun j =>
    lget (yreduce C.n C.low (lmul (ymon j) (ldy (fL C)))) i

/-- `R = det(A)`. -/
def resP (C : Curve K) : (Poly K) := mdet (fyMat C) C.n

/-- `A` with column `k` replaced by `e₀`. -/
def colRepl (A : Mat K) (n k : ℕ) : Mat K :=
  (List.range n).map fun i => (List.range n).map fun j =>
    if j = k then (if i = 0 then 1 else 0) else mget A i j

/-- Cramer's `Q`: `qₖ = det(A with column k := e₀)`, so `A·q = R·e₀`. -/
def qP (C : Curve K) : List (Poly K) := (List.range C.n).map fun k => mdet (colRepl (fyMat C) C.n k) C.n

/-- The squarefree part `R / gcd(R, R′)`. -/
def radP (R : (Poly K)) : (Poly K) := R / (CPolynomial.normXgcd R (CPolynomial.derivative R)).1

/-! ### The identities in `FF C` -/

section Proofs

open Polynomial Matrix

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "tp" => CPolynomial.toPoly

lemma lget_ymon (j k : ℕ) : lget (ymon (K := K) j) k = if k = j then 1 else 0 := by
  by_cases hk : k < j + 1
  · simp [ymon, lget, List.getD_eq_getElem?_getD, List.getElem?_range hk]
  · rw [lget_eq_zero (by simp [ymon]; omega), ite_eq_right (by omega)]

lemma yval_ymon (j : ℕ) : yval C (ymon j) = yF C ^ j := by
  rw [yval_eq_sum C _ (j + 1) (by simp [ymon]), Finset.sum_eq_single j]
  · rw [lget_ymon, ite_eq_left rfl, CPolynomial.toPoly_one, map_one, one_mul]
  · intro k _ hk; rw [lget_ymon, ite_eq_right hk, CPolynomial.toPoly_zero, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma length_yreduce (n : ℕ) (low u : List (Poly K)) : (yreduce n low u).length = n := by
  rw [yreduce_eq]; simp

lemma mget_fyMat {i j : ℕ} (hi : i < C.n) (hj : j < C.n) :
    mget (fyMat C) i j = lget (yreduce C.n C.low (lmul (ymon j) (ldy (fL C)))) i := by
  simp [mget, fyMat, List.getD_eq_getElem?_getD, List.getElem?_range hi, List.getElem?_range hj, lget]

variable (hv : C.low.length = C.n)
include hv

/-- Column `j` of `A`: `F_y·yʲ = Σᵢ Aᵢⱼ yⁱ`. -/
lemma fy_mul_ymon (j : ℕ) (hj : j < C.n) :
    yval C (ldy (fL C)) * yF C ^ j = ∑ i ∈ Finset.range C.n, ιA (tp (mget (fyMat C) i j)) * yF C ^ i := by
  rw [← yval_ymon (C := C) j, mul_comm, ← yval_lmul, ← yval_yreduce C hv,
    yval_eq_sum C _ C.n (length_yreduce _ _ _).le]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mget_fyMat (Finset.mem_range.1 hi) hj]

omit hv in
lemma toMat_colRepl (A : Mat K) (n : ℕ) (hn : 0 < n) (k : Fin n) :
    toMat (colRepl A n k) n = (toMat A n).updateCol k (Pi.single ⟨0, hn⟩ 1) := by
  ext i j
  simp only [toMat, Matrix.of_apply, Matrix.updateCol_apply, colRepl, mget, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some, Option.getD_some]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> simp [CPolynomial.toPoly_one, CPolynomial.toPoly_zero]
  · rw [ite_eq_right (fun h => hjk (Fin.ext h)), ite_eq_right hjk]

omit hv in
lemma lget_qP {k : ℕ} (hk : k < C.n) : lget (qP C) k = mdet (colRepl (fyMat C) C.n k) C.n := by
  simp [qP, lget, List.getD_eq_getElem?_getD, List.getElem?_range hk]

omit hv in
/-- Cramer: `Σₖ Aᵢₖ qₖ = R·δᵢ₀`. -/
lemma cramer_row (hn : 0 < C.n) (i : Fin C.n) :
    ∑ k : Fin C.n, tp (mget (fyMat C) i k) * tp (lget (qP C) k) = if (i : ℕ) = 0 then tp (resP C) else 0 := by
  have h := congrFun (Matrix.mulVec_cramer (toMat (fyMat C) C.n) (Pi.single ⟨0, hn⟩ 1)) i
  simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
  rw [resP, toPoly_mdet]
  convert h using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [lget_qP k.2, toPoly_mdet, toMat_colRepl _ _ hn k]; rfl
  · simp [Fin.ext_iff]

/-- `F_y·Q = R` in `FF C`. -/
lemma fy_mul_qP (hn : 0 < C.n) : yval C (ldy (fL C)) * yval C (qP C) = ιA (tp (resP C)) := by
  rw [yval_eq_sum C (qP C) C.n (by simp [qP]), Finset.mul_sum]
  have : ∀ k ∈ Finset.range C.n, yval C (ldy (fL C)) * (ιA (tp (lget (qP C) k)) * yF C ^ k) =
      ∑ i ∈ Finset.range C.n, ιA (tp (mget (fyMat C) i k) * tp (lget (qP C) k)) * yF C ^ i := fun k hk => by
    rw [mul_left_comm, fy_mul_ymon hv k (Finset.mem_range.1 hk), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum]
  rw [Finset.sum_eq_single 0]
  · have := cramer_row (C := C) hn ⟨0, hn⟩
    rw [Fin.sum_univ_eq_sum_range (fun k => tp (mget (fyMat C) 0 k) * tp (lget (qP C) k))] at this
    simp only at this
    rw [this, if_pos trivial, pow_zero, mul_one]
  · intro i hi hi0
    have := cramer_row (C := C) hn ⟨i, Finset.mem_range.1 hi⟩
    rw [Fin.sum_univ_eq_sum_range (fun k => tp (mget (fyMat C) i k) * tp (lget (qP C) k))] at this
    simp only at this
    rw [this, ite_eq_right hi0, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hn) h

/-- `F_y·Σ vₖ yᵏ = Σᵢ (A·v)ᵢ yⁱ`. -/
lemma fy_mulVec (v : Fin C.n → K[X]) :
    yval C (ldy (fL C)) * ∑ k : Fin C.n, ιA (v k) * yF C ^ (k : ℕ) =
      ∑ i : Fin C.n, ιA ((toMat (fyMat C) C.n *ᵥ v) i) * yF C ^ (i : ℕ) := by
  rw [Finset.mul_sum]
  have : ∀ k : Fin C.n, yval C (ldy (fL C)) * (ιA (v k) * yF C ^ (k : ℕ)) =
      ∑ i : Fin C.n, ιA (toMat (fyMat C) C.n i k * v k) * yF C ^ (i : ℕ) := fun k => by
    rw [mul_left_comm, fy_mul_ymon hv k k.2, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => ιA (v k) * (ιA (tp (mget (fyMat C) i k)) * yF C ^ i))]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; simp only [toMat, Matrix.of_apply]; ring
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← map_sum]; rfl

/-- `R ≠ 0`: `A` is invertible over `K(x)` because `F_y ≠ 0` in `FF C`. -/
lemma resP_ne (hn : 2 ≤ C.n) : tp (resP C) ≠ 0 := by
  intro h0
  rw [resP, toPoly_mdet] at h0
  obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hsum := fy_mulVec hv v
  rw [hAv] at hsum
  simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at hsum
  have hS := (mul_eq_zero.1 hsum).resolve_left (yval_fy_ne hv hn)
  let g : ℕ → RatFunc K := fun i => if h : i < C.n then algebraMap K[X] (RatFunc K) (v ⟨i, h⟩) else 0
  have hg : ∑ i ∈ Finset.range C.n, g i • yF C ^ i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g i • yF C ^ i), ← hS]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, i.2, ↓reduceDIte, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  apply hv0
  funext i
  have := powers_indep C hv g hg i i.2
  simp only [g, i.2, ↓reduceDIte] at this
  exact IsFractionRing.injective _ _ (by rw [this, Pi.zero_apply, map_zero])

omit hv in
lemma toPoly_radP (R : (Poly K)) : tp (radP R) = Risch.GK.M1.SqfPart.sq (tp R) := by
  rw [radP, Risch.Poly.toPoly_div', CPolynomial.normXgcd_fst_toPoly, CPolynomial.derivative_toPoly]; rfl

end Proofs

section Top

open Polynomial

local notation "tp" => CPolynomial.toPoly

end Top

end Risch.GK.M4.P3
