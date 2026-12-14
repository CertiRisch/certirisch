import Risch.GC.C2.ThetaBridge
import Risch.Rational.HermiteReduce

/-!
# ADR 0065 C2, amendment A: the θ-model (A-D6's `Φ`)

`thetaCurve n mc u`: the curve `Φ(x, Y) = Yⁿ + Σ cᵢ Yⁱ`, `cᵢ = det(V with column i := −w) / det V` (Cramer), where `V`
holds the coordinates of `1, θ, …, θⁿ⁻¹` and `w` those of `θⁿ`. **`thetaCurve_toPoly`**: when the index is nonzero,
`Φ = minpoly K[X] θ` (the divisions are exact).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

section Exec

variable {K : Type} [Field K] [DecidableEq K]

/-- `A` with column `i` replaced by `v`. -/
def colRepK (A : Mat K) (n i : ℕ) (v : List (Poly K)) : Mat K :=
  (List.range n).map fun r => (List.range n).map fun c => if c = i then lget v r else mget A r c

/-- **A-D6's `Φ`.** The lower coefficients by Cramer's rule. -/
def thetaPhi (n : ℕ) (mc : MaxCert K) (u : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun i =>
    mdet (colRepK (thetaMat n mc u) n i ((powC n mc u n).map fun a => -a)) n / thetaDet n mc u

/-- The θ-model curve. -/
def thetaCurve (n : ℕ) (mc : MaxCert K) (u : List (Poly K)) : Curve K := ⟨n, thetaPhi n mc u⟩

end Exec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- The coordinate matrix of the powers. -/
lemma toMat_thetaMat (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) :
    toMat (thetaMat C.n mc u) C.n = (bOC hmax hspan).toMatrix (fun i : Fin C.n => zOC hmax u ^ (i : ℕ)) := by
  ext l i
  rw [toMat, Matrix.of_apply, mget_thetaMat, Module.Basis.toMatrix_apply, ← zOC_powC hmax, bOC_repr_zOC]

set_option synthInstance.maxHeartbeats 200000 in
/-- A monic relation of degree `< n` would make the index vanish. -/
lemma natDegree_minpoly_ge (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) (hd : thetaDet C.n mc u ≠ 0) :
    C.n ≤ (minpoly K[X] (zOC hmax u)).natDegree := by
  classical
  set x := zOC hmax u
  set m := minpoly K[X] x
  have hxi : IsIntegral K[X] x := Algebra.IsIntegral.isIntegral x
  have hm : m.Monic := minpoly.monic hxi
  by_contra hlt
  push Not at hlt
  have hV : ((bOC hmax hspan).toMatrix (fun i : Fin C.n => x ^ (i : ℕ))).det ≠ 0 := by
    rw [← toMat_thetaMat hmax hspan, ← toPoly_mdet]
    exact fun h => hd (CPolynomial.toPoly_injective (by rw [thetaDet, h, CPolynomial.toPoly_zero]))
  apply hV
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun i => m.coeff i, fun h0 => ?_, ?_⟩
  · have := congrFun h0 ⟨m.natDegree, hlt⟩
    simp only [Pi.zero_apply] at this
    exact one_ne_zero (hm.coeff_natDegree ▸ this)
  · funext l
    have hsum : ∑ i : Fin C.n, m.coeff i • x ^ (i : ℕ) = 0 := by
      have h0 := minpoly.aeval K[X] x
      rw [Polynomial.aeval_eq_sum_range' (n := C.n) (by omega)] at h0
      rw [← h0, ← Fin.sum_univ_eq_sum_range (fun i => m.coeff i • x ^ i)]
    have := congrArg (fun z => (bOC hmax hspan).repr z l) hsum
    rw [map_sum, Finsupp.finset_sum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← this]
    exact Finset.sum_congr rfl fun i _ => by rw [Module.Basis.toMatrix_apply, mul_comm]

set_option synthInstance.maxHeartbeats 200000 in
/-- `deg minpoly ≤ n` (Cayley–Hamilton for left multiplication). -/
lemma natDegree_minpoly_le (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) : (minpoly K[X] (zOC hmax u)).natDegree ≤ C.n := by
  set x := zOC hmax u
  have hxi : IsIntegral K[X] x := Algebra.IsIntegral.isIntegral x
  set χ := (Algebra.lmul K[X] (Risch.GC.K.OC C) x).charpoly
  have hχd : χ.natDegree = C.n := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis (bOC hmax hspan), Fintype.card_fin]
  have hχ0 : Polynomial.aeval x χ = 0 := by
    have h := LinearMap.aeval_self_charpoly (Algebra.lmul K[X] (Risch.GC.K.OC C) x)
    rw [Polynomial.aeval_algHom_apply] at h
    have := congrArg (fun f : Module.End K[X] (Risch.GC.K.OC C) => f 1) h
    simpa [χ] using this
  have hdvd := minpoly.isIntegrallyClosed_dvd hxi hχ0
  rw [← hχd]
  exact Polynomial.natDegree_le_of_dvd hdvd (LinearMap.charpoly_monic _).ne_zero

lemma natDegree_minpoly_eq (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) (hd : thetaDet C.n mc u ≠ 0) : (minpoly K[X] (zOC hmax u)).natDegree = C.n :=
  le_antisymm (natDegree_minpoly_le hmax hspan u) (natDegree_minpoly_ge hmax hspan u hd)

omit [CharZero K] [Fact (Irreducible C.toPolyK)] in
lemma mget_colRepK (A : Mat K) (n i : ℕ) (v : List (Poly K)) {r c : ℕ} (hr : r < n) (hc : c < n) :
    mget (colRepK A n i v) r c = if c = i then lget v r else mget A r c := by
  simp only [colRepK, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
    List.getElem?_range hc, Option.map_some, Option.getD_some]

omit [CharZero K] [Fact (Irreducible C.toPolyK)] in
lemma lget_map_neg (l : List (Poly K)) (r : ℕ) : lget (l.map fun a => -a) r = -lget l r := by
  simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[r]? <;> simp

set_option synthInstance.maxHeartbeats 200000 in
/-- **Cramer's divisions are exact: `thetaPhi`'s entries are `minpoly`'s coefficients.** -/
lemma toPoly_thetaPhi (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) (hd : thetaDet C.n mc u ≠ 0) (i : Fin C.n) :
    tp (lget (thetaPhi C.n mc u) i) = (minpoly K[X] (zOC hmax u)).coeff i := by
  classical
  have hxi : IsIntegral K[X] (zOC hmax u) := Algebra.IsIntegral.isIntegral _
  have hm : (minpoly K[X] (zOC hmax u)).Monic := minpoly.monic hxi
  have hdeg := natDegree_minpoly_eq hmax hspan u hd
  set A := (bOC hmax hspan).toMatrix (fun i : Fin C.n => zOC hmax u ^ (i : ℕ)) with hAdef
  set w : Fin C.n → K[X] := fun l => (bOC hmax hspan).repr (zOC hmax u ^ C.n) l with hw
  -- `w + A·m = 0`
  have hAm : Matrix.mulVec A (fun j : Fin C.n => (minpoly K[X] (zOC hmax u)).coeff j) = -w := by
    funext l
    have h0 := minpoly.aeval K[X] (zOC hmax u)
    rw [Polynomial.aeval_eq_sum_range' (n := C.n + 1) (by omega), Finset.sum_range_succ,
      ← Fin.sum_univ_eq_sum_range (fun i => (minpoly K[X] (zOC hmax u)).coeff i • zOC hmax u ^ i), ← hdeg,
      hm.coeff_natDegree, one_smul, hdeg] at h0
    have := congrArg (fun z => (bOC hmax hspan).repr z l) h0
    rw [map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    rw [Matrix.mulVec, dotProduct, Pi.neg_apply, eq_neg_iff_add_eq_zero, ← this]
    simp only [hAdef, hw, Module.Basis.toMatrix_apply]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have hcr : (A.updateCol i (-w)).det = A.det * (minpoly K[X] (zOC hmax u)).coeff i := by
    rw [← Matrix.cramer_apply, ← hAm, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hA : A.det = tp (thetaDet C.n mc u) := by
    rw [thetaDet, toPoly_mdet, toMat_thetaMat hmax hspan]
  have hA0 : A.det ≠ 0 := by
    rw [hA]; exact fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  have hcol : tp (mdet (colRepK (thetaMat C.n mc u) C.n i ((powC C.n mc u C.n).map fun a => -a)) C.n) =
      (A.updateCol i (-w)).det := by
    rw [toPoly_mdet]
    congr 1
    ext r c : 2
    rw [toMat, Matrix.of_apply, mget_colRepK _ _ _ _ r.2 c.2, Matrix.updateCol_apply]
    by_cases hc : c = i
    · rw [if_pos (congrArg Fin.val hc), if_pos hc, lget_map_neg, CPolynomial.toPoly_neg, Pi.neg_apply, hw]
      simp only
      rw [← zOC_powC hmax, bOC_repr_zOC]
    · rw [if_neg (fun h => hc (Fin.ext h)), if_neg hc]
      have := congrFun (congrFun (toMat_thetaMat (C := C) hmax hspan u) r) c
      rw [toMat, Matrix.of_apply] at this
      rw [this]
  have hlget : lget (thetaPhi C.n mc u) i =
      mdet (colRepK (thetaMat C.n mc u) C.n i ((powC C.n mc u C.n).map fun a => -a)) C.n / thetaDet C.n mc u := by
    simp only [lget, thetaPhi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
      Option.map_some, Option.getD_some]
  rw [hlget, Risch.Poly.toPoly_div', hcol, hcr, ← hA, mul_div_cancel_left₀ _ hA0]

/-- **The θ-model is `θ`'s minimal polynomial.** -/
theorem thetaCurve_toPoly (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) (hd : thetaDet C.n mc u ≠ 0) :
    (thetaCurve C.n mc u).toPoly = minpoly K[X] (zOC hmax u) := by
  have hxi : IsIntegral K[X] (zOC hmax u) := Algebra.IsIntegral.isIntegral _
  have hm : (minpoly K[X] (zOC hmax u)).Monic := minpoly.monic hxi
  have hdeg := natDegree_minpoly_eq hmax hspan u hd
  have e1 : minpoly K[X] (zOC hmax u) = X ^ C.n + ∑ i ∈ Finset.range C.n,
      Polynomial.C ((minpoly K[X] (zOC hmax u)).coeff i) * X ^ i := by
    have := hm.as_sum
    rw [hdeg] at this
    exact this
  rw [e1, Curve.toPoly]
  show X ^ C.n + ∑ i ∈ Finset.range C.n, Polynomial.C (tp ((thetaPhi C.n mc u).getD i 0)) * X ^ i = _
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := toPoly_thetaPhi hmax hspan u hd ⟨i, Finset.mem_range.1 hi⟩
  simp only [lget] at this
  rw [this]

/-- **The θ-model is irreducible over `K(x)`** (Gauss's lemma). -/
theorem thetaCurve_irreducible (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (u : List (Poly K)) (hd : thetaDet C.n mc u ≠ 0) : Irreducible (thetaCurve C.n mc u).toPolyK := by
  have hxi : IsIntegral K[X] (zOC hmax u) := Algebra.IsIntegral.isIntegral _
  rw [Curve.toPolyK, thetaCurve_toPoly hmax hspan u hd]
  exact ((minpoly.monic hxi).irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).1
    (minpoly.irreducible hxi)

end Risch.GC.C2
