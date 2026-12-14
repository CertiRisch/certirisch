import Risch.GC.C2.Theta
import Risch.GC.K.OrderGlue
import Risch.GC.K.Valuation
import Risch.GC.K.PrinComplete

/-!
# ADR 0065 C2, amendment A: A-S5 at a finite fibre (`thetaAt_isSome`)

`bOC`: the checked basis `B` as a Mathlib basis of `OC C` (C1's `span_eq_integralClosure`). `thetaDet` is
`bOC.det` of the powers of `θ` (`toPoly_thetaDet`), so `thetaOK` is "`d(θ) ∉ (π)`" (`thetaOK_iff`), and the abstract
grid theorem (`exists_grid_theta`) makes `thetaAt` total (`thetaAt_isSome`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- The order spanned by `B` is the integral closure. -/
lemma ord_eq_OC (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) : ord hmax = Risch.GC.K.OC C :=
  Subalgebra.toSubmodule_injective (by rw [ord_toSubmodule, hspan])

/-- **The checked basis as a basis of `OC C`.** -/
noncomputable def bOC (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) :
    Module.Basis (Fin C.n) K[X] (Risch.GC.K.OC C) :=
  (bO hmax).map (Subalgebra.equivOfEq _ _ (ord_eq_OC hmax hspan)).toLinearEquiv

lemma bOC_apply (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) (i : Fin C.n) :
    (bOC hmax hspan i : FF C) = bv B C i := by
  simp [bOC, bO_apply]

lemma zOC_eq_sum (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) (u : List (Poly K)) :
    zOC hmax u = ∑ l : Fin C.n, tp (lget u l) • bOC hmax hspan l := by
  apply Subtype.ext
  simp only [zOC, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, bOC_apply, vecL]

lemma bOC_repr_zOC (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) (u : List (Poly K))
    (l : Fin C.n) : (bOC hmax hspan).repr (zOC hmax u) l = tp (lget u l) := by
  rw [zOC_eq_sum hmax hspan, Module.Basis.repr_sum_self]

lemma zOC_powC (hmax : BasisFacts C B mc) (u : List (Poly K)) (i : ℕ) :
    zOC hmax (powC C.n mc u i) = zOC hmax u ^ i := by
  induction i with
  | zero => apply Subtype.ext; simp [zOC, powC, vecL_one hmax]
  | succ i ih =>
    apply Subtype.ext
    have := congrArg Subtype.val ih
    simp only [zOC] at this ⊢
    rw [powC, show prodCoords C.n mc u (powC C.n mc u i) = cmul mc C.n u (powC C.n mc u i) from rfl,
      vecL_cmul hmax, this, pow_succ', SubmonoidClass.coe_pow, Subalgebra.coe_mul]
    rfl

lemma mget_thetaMat (u : List (Poly K)) (l i : Fin C.n) :
    mget (thetaMat C.n mc u) l i = lget (powC C.n mc u i) l := by
  simp only [mget, thetaMat, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range l.2,
    List.getElem?_range i.2, Option.map_some, Option.getD_some, lget]

/-- **`thetaDet` is the index.** -/
lemma toPoly_thetaDet (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) (u : List (Poly K)) :
    tp (thetaDet C.n mc u) = (bOC hmax hspan).det (fun i : Fin C.n => zOC hmax u ^ (i : ℕ)) := by
  rw [thetaDet, toPoly_mdet, Module.Basis.det_apply]
  congr 1
  ext l i
  rw [toMat, Matrix.of_apply, mget_thetaMat, Module.Basis.toMatrix_apply, ← zOC_powC hmax, bOC_repr_zOC]

/-- **A-D3's meaning.** -/
lemma thetaOK_iff (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) {π : Poly K}
    (hπ : (tp π).Monic) (u : List (Poly K)) :
    thetaOK C.n mc π u = true ↔
      (bOC hmax hspan).det (fun i : Fin C.n => zOC hmax u ^ (i : ℕ)) ∉ Ideal.span {tp π} := by
  rw [thetaOK, bne_iff_ne, ne_eq, ← ev_nred_eq_zero hπ, ev_nred hπ, ev_apply, AdjoinRoot.mk_eq_zero,
    ← toPoly_thetaDet hmax hspan, Ideal.mem_span_singleton]

/-- **A-S5 at a finite fibre: the θ search never fails.** -/
theorem thetaAt_isSome (hmax : BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) {π : Poly K}
    (hπ : (tp π).Monic) (hirr : Irreducible (tp π)) : (thetaAt C.n mc π).isSome := by
  classical
  set p : Ideal K[X] := Ideal.span {tp π}
  have hpm : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  have : CharZero (K[X] ⧸ p) := charZero_of_injective_algebraMap (algebraMap K (K[X] ⧸ p)).injective
  have hp0 : p ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hirr.ne_zero
  have hI : p.map (algebraMap K[X] (Risch.GC.K.OC C)) ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_of_injective (algebraMap_OC_injective C)]; exact hp0
  obtain ⟨m, hmD, hdet⟩ := exists_grid_theta (bOC hmax hspan) p hI
  set u : List (Poly K) := List.ofFn fun j : Fin C.n => pCK (m j : K)
  have helt : elt (bOC hmax hspan) (fun j => ((m j : ℕ) : K[X])) = zOC hmax u := by
    rw [zOC_eq_sum hmax hspan, elt]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u, lget, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt]
    congr 1
    simp [pCK]
  have hok : thetaOK C.n mc π u = true := by
    rw [thetaOK_iff hmax hspan hπ, ← helt]; exact hdet
  unfold thetaAt
  cases hf : (thetaSmall C.n : List (List (Poly K))).find? (thetaOK C.n mc π) with
  | some v => simp [Option.orElse]
  | none =>
    simp only [Option.orElse]
    refine gridSearch_isSome C.n [] (List.ofFn m) (by simp) (fun x hx => ?_) ?_
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' m x).1 hx; exact hmD j
    · simpa [u, List.map_ofFn, Function.comp_def] using hok

end Risch.GC.C2
