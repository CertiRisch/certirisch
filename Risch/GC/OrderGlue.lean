import Risch.GC.Irreducible
import Risch.GC.Round2
import Risch.GC.K.OrderGlue
import Risch.K0.CompatPl

/-!
# General curves: from the checker's lists to Mathlib (ADR 0025, stage G1b)

The computable checker `checkMaxAt` (G1-E4) works with lists of `Poly ℚ`: polynomials in `y` as
coefficient lists (`ladd`, `lscale`, `lmul`, `yreduce`, `leqN`) and matrices as row lists (`mmul`,
`mdet`, `meq`). This file reads them as Mathlib objects:
* `toPolyY u : ℚ[X][X]`, the polynomial in `y` with coefficients `toPoly uᵢ`, and its laws;
* `yval C u : FF C`, its value at `y` (and `yreduce` preserves it);
* `mdet` is `Matrix.det` (Laplace expansion along the first row).
-/

open Polynomial CompPoly

namespace Risch.GC

/-! ## Polynomials in `y` -/

/-- The list `u` as a polynomial in `y` over `ℚ[x]`. -/
noncomputable def toPolyY (u : List PQ) : (Polynomial ℚ)[X] :=
  ∑ i ∈ Finset.range u.length, Polynomial.C (CPolynomial.toPoly (lget u i)) * Polynomial.X ^ i

lemma lget_eq_zero {u : List PQ} {i : ℕ} (h : u.length ≤ i) : lget u i = 0 := by
  k0wrapH Risch.GC.K.lget_eq_zero

lemma coeff_toPolyY (u : List PQ) (i : ℕ) : (toPolyY u).coeff i = CPolynomial.toPoly (lget u i) := by
  k0wrapH Risch.GC.K.coeff_toPolyY

lemma toPolyY_ext {u v : List PQ} (h : ∀ i, lget u i = lget v i) : toPolyY u = toPolyY v := by
  k0wrapH Risch.GC.K.toPolyY_ext

lemma lget_ladd (u v : List PQ) (i : ℕ) : lget (ladd u v) i = lget u i + lget v i := by
  k0wrapH Risch.GC.K.lget_ladd

lemma toPolyY_ladd (u v : List PQ) : toPolyY (ladd u v) = toPolyY u + toPolyY v := by
  k0wrapH Risch.GC.K.toPolyY_ladd

lemma lget_lscale (a : PQ) (u : List PQ) (i : ℕ) : lget (lscale a u) i = a * lget u i := by
  k0wrapH Risch.GC.K.lget_lscale

lemma toPolyY_lmul (u v : List PQ) : toPolyY (lmul u v) = toPolyY u * toPolyY v := by
  k0wrapH Risch.GC.K.toPolyY_lmul

/-- The `j`-th coefficient of `f` (`j < n`: `low_j`; `j = n`: `1`). -/
lemma coeff_toPoly_curve (C : Curve) (hv : C.low.length = C.n) (j : ℕ) :
    C.toPoly.coeff j = if j = C.n then 1 else CPolynomial.toPoly (lget C.low j) := by
  k0wrapH Risch.GC.K.coeff_toPoly_curve

/-- One reduction step of `yreduce`. -/
def yrStep (n : ℕ) (low w : List PQ) : List PQ :=
  let d := w.length - 1
  let c := lget w d
  ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))

lemma yreduce_eq (n : ℕ) (low u : List PQ) :
    yreduce n low u = (List.range n).map (lget ((List.range (u.length - n)).foldl
      (fun w _ => yrStep n low w) u)) := by
  k0wrapH Risch.GC.K.yreduce_eq

/-! ## Values at `y` in the function field -/

section Values

variable (C : Curve)

/-- The value of the list `u` at `y` in `FF C`. -/
noncomputable def yval (u : List PQ) : FF C :=
  (toPolyY u).eval₂ (algebraMap (Polynomial ℚ) (FF C)) (yF C)

lemma eval₂_curve_yF : C.toPoly.eval₂ (algebraMap (Polynomial ℚ) (FF C)) (yF C) = 0 := by
  k0wrapH Risch.GC.K.eval₂_curve_yF

lemma yval_ladd (u v : List PQ) : yval C (ladd u v) = yval C u + yval C v := by
  k0wrapH Risch.GC.K.yval_ladd

lemma yval_lscale (a : PQ) (u : List PQ) :
    yval C (lscale a u) = algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly a) * yval C u := by
  k0wrapH Risch.GC.K.yval_lscale

lemma yval_lmul (u v : List PQ) : yval C (lmul u v) = yval C u * yval C v := by
  k0wrapH Risch.GC.K.yval_lmul

lemma yval_eq_of_leqN {n : ℕ} {u v : List PQ} (h : leqN n u v = true) : yval C u = yval C v := by
  k0wrapH Risch.GC.K.yval_eq_of_leqN

/-- `yreduce` preserves the value at `y`. -/
lemma yval_yreduce (hv : C.low.length = C.n) (u : List PQ) :
    yval C (yreduce C.n C.low u) = yval C u := by
  k0wrapH Risch.GC.K.yval_yreduce

end Values

/-! ## Matrices -/

/-- The list matrix `A` as a Mathlib matrix (entries `toPoly`). -/
noncomputable def toMat (A : Mat) (n : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
  Matrix.of fun i j => CPolynomial.toPoly (mget A i j)

lemma toPoly_mdet (A : Mat) (n : ℕ) : CPolynomial.toPoly (mdet A n) = (toMat A n).det := by
  k0wrapH Risch.GC.K.toPoly_mdet

/-- A rectangular list matrix as a Mathlib matrix. -/
noncomputable def toMatR (A : Mat) (r c : ℕ) : Matrix (Fin r) (Fin c) (Polynomial ℚ) :=
  Matrix.of fun i j => CPolynomial.toPoly (mget A i j)

end Risch.GC
