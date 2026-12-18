import Risch.GC.C6c.SemSound1

/-!
# ADR 0065 C6c-6, S11 `ratTail_residueFree`: the ℚ branch's remainder is residue-free

In `ratBranchC0`'s final branch, the block is `(X, [(g/m, a)])` with `a = aeltOfB ⟨u, δ⟩` read at `z = 0` as the
certified function `aElem` (`prinOfC_sound` on `resDivC`'s checked support, lifted: `div aElem = wdiv s' m₁`,
`m₁ = Δ/g`). At a `DPlace` over a place `Q` (index `e`): `res_p(g) = e·Δ(Q)/m` (S1, `1 ≤ m`), and the block's residue
is `(g/m)·ord_p(aElem) = (g/m)·e·m₁(Q) = e·Δ(Q)/m` (`DPlace.res_logDeriv`, `Δ = g·m₁`). At a `DPlace` over no place
both residues are `0` (`res_unseen_C`; `aElem` has order `0` there).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local instance instFactMonicST1 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Tail

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- `resDivC`'s multiplicities are the scale times `m₁ = Δ/g`, pointwise on places. -/
lemma wdivFun_scale_divMults (C : Curve) [Fact (Irreducible C.toPolyK)]
    (s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)) (Δ : Mults) (Q : Risch.GC.K.Place C) :
    Risch.GC.K.wdivFun C s Δ Q = (scaleOf Δ : ℤ) * Risch.GC.K.wdivFun C s (divMults (scaleOf Δ) Δ) Q := by
  conv_lhs => rw [← scaleM_divMults Δ]
  exact Risch.GC.K.wdivFun_scaleM (C := C) _ _ _ _

/-- **C6c-6-S11 `ratTail_residueFree`** (the ℚ branch's remainder). In `ratBranchC0`'s final branch (the gate passed
and `prinOfC` answered), `g` minus the rational block has zero residue at every `DPlace`: `res_p(g) = e·Δ(Q)/m` (S1)
and `res_p((g/m)·u′/u) = (g/m)·e·Δ(Q)/g` (`DPlace.res_logDeriv`, `prinOfC_sound`). -/
theorem ratTail_residueFree [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (hdeg : degWK s (divMults (scaleOf Δ) Δ) = 0) {pc : PCert ℚ}
    (hpc : prinOfC inp.C B mc Bi δ (liftSuppC inp.C s (precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ)))
      (divMults (scaleOf Δ) Δ) = some pc)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - (([(pX, [(pC ((scaleOf Δ : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u,
      piPow ((liftSuppC inp.C s (precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ))).fins.map (·.π)) pc.aexp⟩)])] :
        List (PQ × List (PQ × AElt))).map (blockVal R)).sum) = 0 := by
  classical
  set N := precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ) with hN
  set m₁ := divMults (scaleOf Δ) Δ with hm₁
  have hB := checkMax_of_accept hA
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨m', s0, mD, Bi', mci', hsome, -, -, -, hm1, hchk, -⟩ :=
    C4.resDivC_spec_hermC hB hC.hn hC.hl (gC inp B mc) hd hrat
  have h' : C4.resDivC inp.C B mc (remC inp B mc) = some (m', s0, mD) := hsome
  rw [h'] at hs
  cases hs
  have hsF : Risch.GC.K.SuppFacts C4.S inp.C B mc Bi' mci' s := Risch.GC.K.checkSupp_facts inp.C hchk
  obtain ⟨hs', -, hw, -⟩ := liftSuppC_spec C4.S inp.C s hsF N
  obtain ⟨D, E, hD, hE, hP⟩ := prinOfC_sound C4.S inp.C B mc Bi Bi' mci' δ _ hs' m₁ pc hpc
  have ha0 := hP.1
  set δp := piPow ((liftSuppC inp.C s N).fins.map (·.π)) pc.aexp with hδp
  set aE := Risch.GC.K.aElem inp.C B (liftSuppC inp.C s N) pc with haEdef
  have haE : aE = BElt.val inp.C B ⟨pc.u, δp⟩ := by
    rw [haEdef, Risch.GC.K.aElem, val_eq_vecL, div_eq_mul_inv]
  have hδ : δp ≠ 0 := by
    intro h0
    apply ha0
    rw [haEdef, Risch.GC.K.aElem, ← hδp, h0, CPolynomial.toPoly_zero, map_zero, div_zero]
  obtain ⟨hv, -⟩ := aeltVal0_aeltOfB hmax ⟨pc.u, δp⟩ hδ
  have heval : R.eval 0 (aeltOfB inp.C.n B ⟨pc.u, δp⟩) = M1.embR R aE := by
    rw [← phiC_aeltVal0 R hC, hv, ← haE, embR_eq_phiC R hC]
  have hne : M1.embR R aE ≠ 0 := (map_ne_zero_iff _ (M1.embR R).injective).2 ha0
  -- the block's value
  have hblk : (([(pX, [(pC ((scaleOf Δ : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u, δp⟩)])] :
      List (PQ × List (PQ × AElt))).map (blockVal R)).sum =
      algebraMap Ck L (algebraMap ℚ Ck ((scaleOf Δ : ℚ) / (m : ℚ))) * ((M1.embR R aE)′ / M1.embR R aE) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, blockVal, rootsZ_pX,
      Finset.sum_singleton, M1.cval_pC, heval]
    ring
  rw [hblk, res_sub, DPlace.res_const_mul, DPlace.res_logDeriv p hne]
  have hm0 : (m : Ck) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  by_cases hseen : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (M1.embR R a)).order ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dover_gen (M1.embR R) (algebraMap ℚ Ck) (embR_C R) p hseen
    have hQ' : DOverC R p Q e := hQ
    have hval : Risch.GC.K.Place.val inp.C Q aE = WithZero.exp (-(Risch.GC.K.wdivFun inp.C s m₁ Q)) := by
      rw [hP.2 Q, congrFun hE Q, wdivFun_zeroOnK, congrFun hD Q, hw]
      simp
    have hord := hQ'.2 aE _ ha0 hval
    have h1 := resDivC_res hC hA hd hrat h' R p Q e hQ'
    rw [wdivFun_scale_divMults inp.C s Δ Q, ← hm₁] at h1
    rw [hord]
    push_cast at h1 ⊢
    field_simp
    linear_combination h1
  · push Not at hseen
    rw [res_unseen_C R p hseen, hseen aE ha0]
    simp

end Tail

end Risch.GC.C6c
