import Risch.GK.C4.Sigma

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S2 assembled: every root of `R_fin` is `reading/e` at some place

Ported from `Risch/GC/C4/Root2.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

* `leftMulMatrix_bOC`: the matrix of multiplication by `A` on C2's basis `bOC` is `M_Aᵀ`;
* **`root_readFin`** (C4-S2 v2: with `V` monic).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding exists_factor_root leftMulMatrix_bOC


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt Risch.GC.C2
open Risch.GC hiding BasisFacts bE checkMaxAt_basis checkMaxAt_of_checkMax vecL

local notation "tp" => CPolynomial.toPoly

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- The matrix of multiplication by `A = Σ Aₖ bₖ` on `bOC` is the transpose of `M_A`. -/
lemma leftMulMatrix_bOC (hB : checkMax C B mc) (A : List (Poly K)) (hA : vecL B C A ∈ Risch.GC.K.OC C) (i j : Fin C.n) :
    Algebra.leftMulMatrix (bOC (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB))
      (Risch.GC.K.span_eq_integralClosure C B mc hB)) ⟨vecL B C A, hA⟩ i j = tp (mget (multMat mc C.n A) j i) := by
  classical
  have hmaxQ : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  set b := bOC (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB))
    (Risch.GC.K.span_eq_integralClosure C B mc hB)
  set c : Fin C.n → K[X] := fun k => tp (mget (multMat mc C.n A) j k)
  have hprod : (⟨vecL B C A, hA⟩ : Risch.GC.K.OC C) * b j = ∑ k : Fin C.n, c k • b k := by
    apply Subtype.ext
    change vecL B C A * (b j : FF C) = (Risch.GC.K.OC C).val (∑ k : Fin C.n, c k • b k)
    rw [map_sum]
    simp only [Subalgebra.coe_val, Subalgebra.coe_smul, b, bOC_apply, Risch.GC.K.bv]
    erw [vecL_mul_bE hmaxQ A j.2]
    rw [← Fin.sum_univ_eq_sum_range (fun k => algebraMap K[X] (FF C)
      (tp (mget (multMat mc C.n A) j k)) * bE C B k)]
    exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]
  rw [Algebra.leftMulMatrix_eq_repr_mul, hprod, ← Module.Basis.equivFun_symm_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- A root of `g` is a root of one of `F.factor g`'s factors (over K: any `FactorSystem K`, e.g. a `ClassCBase`'s
`fs`, in place of `factorQ`). -/
lemma exists_factor_root (F : Risch.AlgC.FactorSystem K) {Ck : Type} [Field Ck] [Algebra K Ck] {g : (Poly K)}
    (hg : g ≠ 0) {α' : Ck} (h : Polynomial.aeval α' (tp g) = 0) : ∃ qe ∈ F.factor g, Polynomial.aeval α' (tp qe.1) = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hex, -, -⟩ := F.spec g hg
  have hlc : g.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact leadingCoeff_ne_zero.2 (Risch.Poly.toPoly_ne_zero hg)
  rw [← hex, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, map_mul, Polynomial.aeval_C] at h
  have h2 : tp (((F.factor g).map fun qe => qe.1 ^ qe.2).prod) =
      (((F.factor g).map fun qe => qe.1 ^ qe.2).map tp).prod := by
    have := map_list_prod (CPolynomial.ringEquiv (R := K)) ((F.factor g).map fun qe => qe.1 ^ qe.2)
    exact this
  rw [h2, map_list_prod, List.map_map, List.map_map] at h
  rcases mul_eq_zero.1 h with h0 | h0
  · exact hlc ((map_eq_zero_iff _ (algebraMap K Ck).injective).1 h0)
  · obtain ⟨x, hx, hx0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
    simp only [Function.comp_apply, CPolynomial.toPoly_pow, map_pow] at hx0
    exact hcon x hx (pow_eq_zero_iff'.1 hx0).1

end Risch.GK.C4
