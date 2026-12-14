import Risch.GC.C2.TransportDefs
import Mathlib.RingTheory.Norm.Defs

/-!
# ADR 0065 C2, P3′: the norm of `F_y(y)` (the precision bound's input)

`fyCoords`: `F_y(y)`'s coordinates in `B` (`toB` over `y`'s coordinates). `normFyE`: the determinant of its
multiplication matrix (`prodCoords`). **`toPoly_normFyE`**: it is `Algebra.norm K[X] (F_y(y))` (`norm_eq_matrix_det`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

section Exec

variable {K : Type} [Field K] [DecidableEq K]

/-- `F_y(y)`'s coefficients in `y` (`(i+1)·a_{i+1}`). -/
def fyPoly (C : Curve K) : List (Poly K) :=
  (List.range C.n).map fun i => pCK ((i + 1 : ℕ) : K) * Risch.GC.K.coefA C (i + 1)

/-- `F_y(y)`'s coordinates in `B`. -/
def fyCoords (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) : List (Poly K) :=
  toB C.n mc (ycoordsB B C.n) (fyPoly C)

/-- The norm of `F_y(y)`: the determinant of its multiplication matrix. -/
def normFyE (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) : Poly K :=
  mdet ((List.range C.n).map fun l => (List.range C.n).map fun j =>
    lget (prodCoords C.n mc (fyCoords C B mc) (unitV C.n j)) l) C.n

end Exec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

omit [CharZero K] [Fact (Irreducible C.toPolyK)] in
lemma lget_unitV (n j l : ℕ) (hl : l < n) : lget (unitV (K := K) n j) l = if l = j then 1 else 0 := by
  simp [unitV, lget, List.getD_eq_getElem?_getD, hl]

set_option synthInstance.maxHeartbeats 200000 in
/-- **`normFyE` is the norm** of the element with coordinates `fyCoords`. -/
theorem toPoly_normFyE (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) :
    tp (normFyE C B mc) = Algebra.norm K[X] (Risch.GC.K.zOC hmax (fyCoords C B mc)) := by
  classical
  rw [Algebra.norm_eq_matrix_det (bOC hmax hspan), normFyE, Risch.GC.K.toPoly_mdet]
  congr 1
  ext l j : 2
  rw [Risch.GC.K.toMat, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  simp only [Risch.GC.mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range l.2,
    List.getElem?_range j.2, Option.map_some, Option.getD_some]
  have hb : bOC hmax hspan j = Risch.GC.K.zOC hmax (unitV C.n j) := by
    apply Subtype.ext
    rw [bOC_apply, Risch.GC.K.zOC]
    simp only [Risch.GC.K.vecL]
    rw [Finset.sum_eq_single j (fun b _ hb => by rw [lget_unitV _ _ _ b.2, if_neg (fun h => hb (Fin.ext h)),
      CPolynomial.toPoly_zero, zero_smul]) (fun h => absurd (Finset.mem_univ j) h), lget_unitV _ _ _ j.2, if_pos rfl,
      CPolynomial.toPoly_one, one_smul]
  have hmul : Risch.GC.K.zOC hmax (fyCoords C B mc) * Risch.GC.K.zOC hmax (unitV C.n j) =
      Risch.GC.K.zOC hmax (prodCoords C.n mc (fyCoords C B mc) (unitV C.n j)) := by
    apply Subtype.ext
    simp only [Risch.GC.K.zOC, Subalgebra.coe_mul]
    rw [show prodCoords C.n mc (fyCoords C B mc) (unitV C.n j) = cmul mc C.n (fyCoords C B mc) (unitV C.n j) from rfl,
      Risch.GC.K.vecL_cmul hmax]
  rw [hb, hmul, bOC_repr_zOC]

end Risch.GC.C2
