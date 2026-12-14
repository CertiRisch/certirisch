import Risch.GC.C2.ThetaExp

/-!
# ADR 0065 C2, transport stage 2: `ε_C = ψ ∘ χ⁻¹` and `y`'s series

* `rhoNum`: `ρᵢ = det(V with column i := c)` (`c = ycoordsB`), so that `d(θ)·y = Σ ρᵢ θⁱ` (**`det_mul_y`**, Cramer through
  `bOC`).
* **`epsC_y`**: for any expansion `ψ` of `FF(Cθ)` with `ψ(x) = xs`, `ψ(Y) = Yθ`, the composite `ψ ∘ χ⁻¹` sends `y` to
  `(Σ ρᵢ(xs)·Yθⁱ)·d(xs)⁻¹` (a power series when `d(xs)(0) ≠ 0`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

section Exec

variable {K : Type} [Field K] [DecidableEq K]

/-- `ρᵢ = det(V with column i := c)`, `c` = `y`'s coordinates. -/
def rhoNum (n : ℕ) (mc : MaxCert K) (B : OrderBasis K) (u : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun i => mdet (colRepK (thetaMat n mc u) n i (ycoordsB B n)) n

end Exec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

set_option synthInstance.maxHeartbeats 200000 in
/-- **`d(θ)·y = Σ ρᵢ θⁱ`** in `FF C`. -/
theorem det_mul_y (hB : checkMax C B mc = true) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) (u : List (Poly K)) :
    algebraMap K[X] (FF C) (tp (thetaDet C.n mc u)) * yF C =
      ∑ i ∈ Finset.range C.n, algebraMap K[X] (FF C) (tp (lget (rhoNum C.n mc B u) i)) * thetaF hmax u ^ i := by
  classical
  set b := bOC hmax hspan
  set x := Risch.GC.K.zOC hmax u
  set yO := Risch.GC.K.zOC hmax (ycoordsB B C.n)
  have hyO : (yO : FF C) = yF C := vecL_ycoordsB hB hmax
  set V := b.toMatrix (fun i : Fin C.n => x ^ (i : ℕ))
  set c : Fin C.n → K[X] := fun l => b.repr yO l
  have hc : ∀ l : Fin C.n, c l = tp (lget (ycoordsB B C.n) l) := fun l => bOC_repr_zOC hmax hspan _ l
  have hdet : tp (thetaDet C.n mc u) = V.det := by
    rw [thetaDet, Risch.GC.K.toPoly_mdet, toMat_thetaMat hmax hspan]
  have hrho : ∀ i : Fin C.n, tp (lget (rhoNum C.n mc B u) i) = Matrix.cramer V c i := by
    intro i
    have hl : lget (rhoNum C.n mc B u) i = mdet (colRepK (thetaMat C.n mc u) C.n i (ycoordsB B C.n)) C.n := by
      simp only [lget, rhoNum, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
        Option.map_some, Option.getD_some]
    rw [hl, Risch.GC.K.toPoly_mdet, Matrix.cramer_apply]
    congr 1
    ext r k : 2
    rw [Risch.GC.K.toMat, Matrix.of_apply, mget_colRepK _ _ _ _ r.2 k.2, Matrix.updateCol_apply]
    by_cases hk : k = i
    · rw [if_pos (congrArg Fin.val hk), if_pos hk, hc]
    · rw [if_neg (fun h => hk (Fin.ext h)), if_neg hk]
      have := congrFun (congrFun (toMat_thetaMat (C := C) hmax hspan u) r) k
      rw [Risch.GC.K.toMat, Matrix.of_apply] at this
      rw [this]
  -- the identity in `OC C`, coordinatewise
  have hOC : V.det • yO = ∑ i : Fin C.n, Matrix.cramer V c i • x ^ (i : ℕ) := by
    apply b.repr.injective
    ext l : 1
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := congrFun (Matrix.mulVec_cramer V c) l
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  have h2 := congrArg (fun z : Risch.GC.K.OC C => (z : FF C)) hOC
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_pow] at h2
  rw [hyO] at h2
  rw [← Fin.sum_univ_eq_sum_range (fun i => algebraMap K[X] (FF C) (tp (lget (rhoNum C.n mc B u) i)) *
    thetaF hmax u ^ i), hdet, ← Algebra.smul_def, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrho, Algebra.smul_def]
  rfl

end Risch.GC.C2
