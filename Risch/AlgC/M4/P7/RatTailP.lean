import Risch.AlgC.M4.P7.SupportPrecP
import Risch.AlgC.M2.RB.RemTailNE
import Risch.AlgC.M3.Real
import Risch.GCInt5.Canon

/-!
# ADR 0062 P7-D6: `ratTailP`'s soundness (internal)

`ratTailP_holds`: given the residue identity `res g = c·res(a′/a)` at every place of every realization (supplied by
the branch from P7-S5 and `prinOfP`'s divisor), the remainder `remIn inp (bReduce (remP …))` is residue-free, so
P5's `residueFreeP_holds` applies to it; its `integral` plus the log block integrates `g` (`gVal_remP`,
`blockVal_log`), and its `notElementary` is `g`'s (`hasElem_sub_blockVal`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M2
open Risch.AlgC.M4.P4 (toGP)
open scoped Differential

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L] {inp : AlgInput}

/-- `gin inp` has the same curve. -/
local instance factGinTail {inp : AlgInput} [h : Fact (Irreducible inp.C.toPolyK)] :
    Fact (Irreducible (gin inp).C.toPolyK) := h

/-- A realization of the remainder input is one of the input (the same curve). -/
def ofRemP {e : BElt} (R : AlgReal (remIn inp e) Ck L) : AlgReal inp Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩

lemma toRem_ofRemP {e : BElt} (R : AlgReal (remIn inp e) Ck L) : (ofRemP R).toRem e = R := rfl

/-- `embR` is `toGP`'s `toFF`. -/
theorem embR_eq_toFF (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (a : FF inp.C) : embR R a = (toGP R hC).toFF a := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  have hΦ : algΦ₀ R = (toGP R hC).Φ₀ := by
    refine Risch.G0.ringHom_ext_RF (fun c => ?_) ?_
    · rw [← RatFunc.algebraMap_C, algΦ₀_algebraMap, GReal.Φ₀_algebraMap]; rfl
    · rw [← RatFunc.algebraMap_X, algΦ₀_algebraMap, GReal.Φ₀_algebraMap]; rfl
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    have h2 : (toGP R hC).toFF (AdjoinRoot.mk (gin inp).C.toPolyK p) = p.eval₂ (toGP R hC).Φ₀ (toGP R hC).y :=
      AdjoinRoot.lift_mk _ _
    rw [embR, AdjoinRoot.lift_mk, hΦ]
    exact h2.symm

lemma eval_bAElt_P (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (ρ : Ck)
    (e : BElt) : R.eval ρ (bAElt inp.C.n e) = (toGP R hC).eVal (powB inp.C.n) e := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  rw [GReal.eVal]
  simp only [AlgReal.eval, bAElt, List.length_map, List.length_range, kx_aeltPoly]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Risch.GC.K.getD_map_range (fun k => aeltPoly (lget e.c k)) [] (show k < inp.C.n from Finset.mem_range.1 hk),
    kx_aeltPoly]
  erw [(toGP R hC).bL_powB k (Finset.mem_range.1 hk)]
  rfl

/-- `⟨u, δ⟩`'s value is the image of `u/δ`. -/
lemma eVal_uδ (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (u : List PQ) (δ : PQ) :
    (toGP R hC).eVal (powB inp.C.n) ⟨u, δ⟩ = (toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C u /
      algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly δ)) := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  rw [← GReal.toFF_val]
  show (toGP R hC).toFF (BElt.val (gin inp).C (powB (gin inp).C.n) ⟨u, δ⟩) = _
  rw [← valF_eq_val]
  rfl

/-- **The log block's value**: `c·a′/a`. -/
lemma blockVal_log (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (c : ℚ)
    (u : List PQ) (δ : PQ) :
    blockVal R (pX, [(pC c, bAElt inp.C.n ⟨u, δ⟩)]) = algebraMap ℚ L c *
      ((toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C u /
        algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly δ)))′ /
      (toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C u /
        algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly δ)) := by
  unfold blockVal
  rw [rootsZ_pX, Finset.sum_singleton]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [M3.cval_pC, eval_bAElt_P hC R, eVal_uδ hC R, ← RingHom.comp_apply, algebraMap_comp_Q]

/-- **`ratTailP`'s answers hold**, given the residue identity `res g = c·res(a′/a)` (supplied by the branch). -/
theorem ratTailP_holds (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) {W : Type}
    (s : Risch.GC.K.WSuppK ℚ W) (pc : PCert) (c : ℚ)
    (hU : Risch.GC.K.vecL (powBK inp.C.n) inp.C pc.u ≠ 0) (hδ : piPow (s.fins.map (·.π)) pc.aexp ≠ 0)
    (hres : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
      p.res R.gVal = algebraMap ℚ Ck c *
        p.res (((toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C pc.u /
            algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp))))′ /
          (toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C pc.u /
            algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp)))))
    (R : AlgReal inp Ck L) : (ratTailP inp s pc c).Holds R := by
  -- the remainder is residue-free
  have hrf : ResidueFree (remIn inp (bReduce (remP inp s pc c))) := by
    intro Ck' L' _ _ _ _ _ _ _ R' p
    have h := (gVal_remP (ofRemP R') hC hd s pc c hU hδ).2
    rw [toRem_ofRemP] at h
    rw [h, DPlace.res_sub, mul_div_assoc, ← algebraMap_comp_Q (Ck := Ck') (L := L'), RingHom.comp_apply,
      DPlace.res_const_mul, hres Ck' L' (ofRemP R') p, sub_self]
  obtain ⟨hd', hg⟩ := gVal_remP R hC hd s pc c hU hδ
  have hJ := P5.residueFreeP_holds (R.toRem (bReduce (remP inp s pc c))) hC hd' hrf
  -- the log block
  have haF : (toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C pc.u /
      algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp))) ≠ 0 := by
    refine (map_ne_zero_iff _ (toGP R hC).toFF_injective).2 (div_ne_zero hU ?_)
    exact ιA_ne (C := (gin inp).C) hδ
  have hbv := blockVal_log hC R c pc.u (piPow (s.fins.map (·.π)) pc.aexp)
  unfold ratTailP
  rcases hres' : P5.residueFreeP (remIn inp (bReduce (remP inp s pc c))) with a | _ | why
  · rw [hres'] at hJ
    obtain ⟨hmi, hden, hblk, hval⟩ := hJ
    refine ⟨fun b hb => ?_, hden, fun b hb ρ hρ cu hcu => ?_, ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact hmi b hb
      · rw [List.mem_singleton] at hb; subst hb
        rw [show CPolynomial.toPoly (pX : PQ) = X from CPolynomial.X_toPoly]
        exact ⟨monic_X, irreducible_X⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact hblk b hb ρ hρ cu hcu
      · rw [List.mem_singleton] at hb; subst hb
        rw [rootsZ_pX, Finset.mem_singleton] at hρ; subst hρ
        rw [List.mem_singleton] at hcu; subst hcu
        have hne : R.eval 0 (bAElt inp.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) ≠ 0 := by
          rw [eval_bAElt_P hC R, eVal_uδ hC R]; exact haF
        exact ⟨fun h0 => hne (by rw [AlgReal.eval, h0, div_zero]), hne⟩
    · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hbv, ← add_assoc]
      have hval' : (R.toRem (bReduce (remP inp s pc c))).gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockVal R)).sum :=
        hval
      rw [← hval', hg]
      ring
  · rw [hres'] at hJ
    intro hel
    apply hJ
    have hsub := hasElem_sub_blockVal R R.gVal (pX, [(pC c, bAElt inp.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩)])
    rw [hbv] at hsub
    rw [hg]
    exact hsub.2 hel
  · trivial

end Risch.AlgC.M4.P7
