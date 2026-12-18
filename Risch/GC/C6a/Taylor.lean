import Risch.GC.C6.C5c5.NonWeierC
import Risch.AlgC.M4.P2.Bridge

/-!
# ADR 0065 C6a-2 (§26.2, §26.7–§26.9): the computable Taylor matrix `taylorCKc` (definitions)

Exact texts of the signed-off draft (`~/scratch/adr65/c6a/d12/frozen-v2/Draft.lean`, section `Taylor`):
* `madjK`: the adjugate's entries, by `detAux` on the index lists with one row and one column removed;
* **C6a-2-D1** `checkYA`: the run's check on the witness `y_A`;
* **C6a-2-D2** `genericA`: the run's genericity check at `A`;
* **C6a-2-D3** `taylorCKc`: C5b's `taylorCK`, computed with P2's series operations.

Also here: `toPoly_madjK` (`madjK` is Mathlib's `Matrix.adjugate`). The theorems are in `Risch.GC.C6a.TaylorEq`.
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6a

open CompPoly Risch Polynomial
local notation "tp" => CPolynomial.toPoly

section Taylor

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Risch.GC.C5b.OverK Risch.GC.C5c.OverK Risch.AlgC.M4.P2 Risch.GC.K
open Risch.GC.C5b (holoIdxC)

/-- The `(i, j)` cofactor of `A` (`n × n`), transposed: `adj(A)ᵢⱼ = (−1)^(i+j)·det(A without row j, column i)`. -/
def madjK (A : Mat K) (n i j : ℕ) : Poly K :=
  (if (i + j) % 2 = 0 then (1 : Poly K) else -1) * detAux (mget A) ((List.range n).erase j) ((List.range n).erase i)

/-- **C6a-2-D1. The run's check on `y_A`** (rule 9c: `y_A` is a witness): `F(x_A, y_A) = 0` and
`dᵢ(x_A)·aᵢ = Σᵣ nᵢᵣ(x_A)·y_Aʳ` for every basis element `wᵢ = (Σᵣ nᵢᵣ yʳ)/dᵢ`. -/
def checkYA (C : Curve K) (B : OrderBasis K) (xA : K) (a : List K) (yA : K) : Bool :=
  (Risch.AlgC.M4.P2.evalK (csC C) xA yA == 0) &&
  (List.range C.n).all fun i =>
    (lget B.den i).eval xA * a.getD i 0 ==
      ((List.range C.n).map fun r => (lget (B.num.getD i []) r).eval xA * yA ^ r).sum

/-- **C6a-2-D2. The run's genericity check at `A`** (the factors of L8-C's `R`): every basis denominator, `D` and
`F_y` nonzero at `A`. -/
def genericA (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (xA yA : K) : Bool :=
  (List.range C.n).all (fun j => (lget B.den j).eval xA != 0) && (discBK C.n mc).eval xA != 0 &&
    sgetK (sBivK 1 (csD (csC C)) (xsK xA) [yA]) 0 != 0

/-- **C6a-2-D3. `taylorCKc`**: `taylorCK` computed. `Y` by `branchK`, `Wⱼ = (Σᵣ nⱼᵣ(x_A+s)·Yʳ)·dⱼ(x_A+s)⁻¹`,
then row `(i, a)` is `(x_A+s)ᵃ·Σⱼ adj(T)ᵢⱼ(x_A+s)·Wⱼ·D(x_A+s)⁻¹`, to `d` terms. -/
def taylorCKc (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (xA yA : K) (δ : List ℤ) (d : ℕ) :
    List (List K) :=
  let n := C.n
  let xs := xsK xA
  let fy := sgetK (sBivK 1 (csD (csC C)) xs [yA]) 0
  let Y := branchK d (csC C) xA yA fy
  let W : ℕ → List K := fun j =>
    sMulK d ((List.range n).foldl (fun acc r =>
        sAddK d acc (sMulK d (sPolyK d (lget (B.num.getD j []) r) xs) (sPowK d Y r))) (sConstK d 0))
      (sInvK d (sPolyK d (lget B.den j) xs))
  let Dinv := sInvK d (sPolyK d (discBK n mc) xs)
  (holoIdxC n δ).map fun ia => (List.range d).map fun k =>
    sgetK (sMulK d (sMulK d (sPowK d xs ia.2)
      ((List.range n).foldl (fun acc j => sAddK d acc (sMulK d (sPolyK d (madjK (trMK mc n) n ia.1 j) xs) (W j)))
        (sConstK d 0))) Dinv) k

/-! ### `madjK` is the adjugate -/

/-- The `r`-th entry of `[0, n) \ {j}` is `j.succAbove r`. -/
lemma getD_erase_range (m : ℕ) (j : Fin (m + 1)) (r : Fin m) :
    ((List.range (m + 1)).erase j).getD r 0 = (j.succAbove r : ℕ) := by
  rw [List.erase_range, Nat.min_eq_right (by omega), List.getD_eq_getElem?_getD]
  by_cases h : r.castSucc < j
  · have h1 : (r : ℕ) < j := by simpa [Fin.lt_def] using h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, List.getElem?_append_left (by simpa using h1),
      List.getElem?_range h1]
    rfl
  · have h' : (j : ℕ) ≤ r := by simpa [Fin.lt_def] using h
    rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h'),
      List.getElem?_append_right (by simpa using h'), List.length_range, List.getElem?_range' (by omega)]
    simp only [Option.getD_some, Fin.val_succ]
    omega

lemma length_erase_range (n j : ℕ) (hj : j < n) : ((List.range n).erase j).length = n - 1 :=
  by rw [List.length_erase_of_mem (List.mem_range.2 hj), List.length_range]

/-- **`madjK` is Mathlib's adjugate.** -/
theorem toPoly_madjK (A : Mat K) (n : ℕ) (i j : Fin n) :
    tp (madjK A n i j) = (Risch.GC.K.toMat A n).adjugate i j := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, madjK, CPolynomial.toPoly_mul,
      Risch.GC.K.toPoly_detAux _ m _ _ (by rw [length_erase_range _ _ j.2]; rfl)
        (by rw [length_erase_range _ _ i.2]; rfl)]
    congr 1
    · rw [add_comm (j : ℕ)]
      rcases Nat.mod_two_eq_zero_or_one ((i : ℕ) + j) with h | h
      · simp only [h, reduceIte]
        rw [CPolynomial.toPoly_one, Even.neg_one_pow (Nat.even_iff.2 h)]
      · simp only [h, show (1 : ℕ) ≠ 0 by omega, reduceIte]
        rw [CPolynomial.toPoly_neg, CPolynomial.toPoly_one,
          Odd.neg_one_pow (Nat.odd_iff.2 h)]
    · congr 1
      refine Matrix.ext fun r c => ?_
      rw [Matrix.of_apply, Matrix.submatrix_apply, getD_erase_range, getD_erase_range]
      rfl

end Taylor

end Risch.GC.C6a
