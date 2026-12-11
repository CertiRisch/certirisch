import Risch.AlgC.M4.P7.RatTailP
import Risch.AlgC.M4.P7.TragerP
import Risch.AlgC.M4.P6.PrinSpecP
import Risch.AlgC.M4.P6.OrdCompMainP

/-!
# ADR 0062 P7-S7 `ratBranchP_holds` (signed §2.28.22, amended §2.28.25, §2.28.27)

`branch_core`: an elementary integral gives, for the scaled residue divisor `D₁` (`⇑D₁ = wdivFun s m₁`),
`degP D₁ = 0` (option (b): Trager's `u` and `u⁻¹`, `degP_eq_zero_P`) and `k·D₁` principal over `ℚ` for some `k ≥ 1`
(`principal_descent_P`). The three answers of `ratBranchP` then hold:
* `degWK s m₁ ≠ 0 ↦ notElementary`: `degP D₁ = degWK s m₁ = 0`, a contradiction;
* `prinOfP = none ↦ notElementary`: `ordRedP_sound`, P7-S1's torsion transfer, `prinOfP_complete`;
* `prinOfP = some pc ↦ ratTailP`: `ratTailP_holds`, with the residue identity from P7-S5 and `prinOfP_sound`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M2
  Risch.AlgC.M4.P6
open Risch.AlgC.M4.P4 (toGP)
open scoped Differential

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L] {W : Type} [Inhabited W]

/-- `resDivP`'s multiplicities are the scale times `m₁`, pointwise on places. -/
lemma wdivFun_resDivP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (P : Risch.GC.K.Place inp.C) :
    Risch.GC.K.wdivFun inp.C (resDivP F S inp 0).2.1 (resDivP F S inp 0).2.2 P =
      (scaleOf (resDivP F S inp 0).2.2 : ℤ) * Risch.GC.K.wdivFun inp.C (resDivP F S inp 0).2.1
        (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2) P := by
  conv_lhs => rw [← scaleM_divMults (resDivP F S inp 0).2.2]
  exact Risch.GC.K.wdivFun_scaleM (C := inp.C) _ _ _ _

/-- **The branch's core.** -/
theorem branch_core (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (hd : inp.den ≠ 0) (hrat : RationalResidues inp)
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) (D₁ : Risch.GC.K.Divisor inp.C)
    (hD₁ : ⇑D₁ = Risch.GC.K.wdivFun inp.C (resDivP F S inp 0).2.1
      (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)) :
    degP inp.C D₁ = 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, Risch.GC.K.PrincipalRel inp.C (k • D₁) 0 a := by
  obtain ⟨M, u, hM, hu, hord, hunseen⟩ := trager_P F S hC hd hrat 0 R hel
  have hg := scaleOf_pos (resDivP F S inp 0).2.2
  set k : ℕ := M * scaleOf (resDivP F S inp 0).2.2 with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hord' : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e →
      (q.φ u).order = (e : ℤ) * (k • D₁) P := by
    intro q P e he
    have h1 := hord q P e he
    have h2 := wdivFun_resDivP F S inp P
    have h3 : D₁ P = Risch.GC.K.wdivFun inp.C (resDivP F S inp 0).2.1
        (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2) P := congrFun hD₁ P
    change (q.φ u).order = (e : ℤ) * (k • D₁ P)
    rw [h1, h2, h3, nsmul_eq_mul, hk]
    push_cast
    ring
  have hL := hL_of_good F S inp hC _ (primeRatP_spec F S inp hC)
  have hdeg := degP_eq_zero_P hC R (k • D₁) hL u hu hord' hunseen
  rw [← natCast_zsmul, degP_zsmul] at hdeg
  have hdeg₁ : degP inp.C D₁ = 0 := by
    rcases mul_eq_zero.1 hdeg with h | h
    · exact absurd h (by exact_mod_cast (show k ≠ 0 by omega))
    · exact h
  refine ⟨hdeg₁, k, hk1, principal_descent_P hC R (k • D₁) hL ?_ u hu hord' hunseen⟩
  rw [← natCast_zsmul, degP_zsmul, hdeg₁, mul_zero]

/-- **The residue identity** for `ratTailP` (from P7-S5 and `prinOfP_sound`): `res g = c·res(a′/a)`,
`c = g/(m·N)`, at every place. -/
theorem ratTail_hres (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (hd : inp.den ≠ 0) (hrat : RationalResidues inp)
    (N : ℕ) (hN : 1 ≤ N) (pc : PCert)
    (hpc : prinOfP inp.C (supportP F S inp (precNP F S inp (M1.Mults.smul (N : ℤ)
      (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2))))
      (M1.Mults.smul (N : ℤ) (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)) = some pc)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    Risch.GC.K.aElem inp.C (powBK inp.C.n) (supportP F S inp (precNP F S inp (M1.Mults.smul (N : ℤ)
      (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)))) pc ≠ 0 ∧
    p.res R.gVal = algebraMap ℚ Ck ((scaleOf (resDivP F S inp 0).2.2 : ℚ) / (((resDivP F S inp 0).1 : ℚ) * N)) *
      p.res ((embR R (Risch.GC.K.aElem inp.C (powBK inp.C.n) (supportP F S inp (precNP F S inp
        (M1.Mults.smul (N : ℤ) (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)))) pc))′ /
        embR R (Risch.GC.K.aElem inp.C (powBK inp.C.n) (supportP F S inp (precNP F S inp
          (M1.Mults.smul (N : ℤ) (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)))) pc)) := by
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hn2 : 2 ≤ inp.C.n := by have := hCs.1; omega
  set s := (resDivP F S inp 0).2.1 with hs
  set mults := (resDivP F S inp 0).2.2 with hmults
  set g := scaleOf mults with hgdef
  set m₁ := divMults g mults with hm₁
  set mN := M1.Mults.smul (N : ℤ) m₁ with hmN
  set s' := supportP F S inp (precNP F S inp mN) with hs'
  have hsF' := suppFacts_supportP F S inp hCs hsq hsm (precNP F S inp mN)
  obtain ⟨-, D, E, hD, hE, hprin⟩ := prinOfP_sound inp.C _ _ _ _ s' hsF' hsF'.fin mN pc hpc
  rw [wdivFun_zeroOnK] at hE
  set aE := Risch.GC.K.aElem inp.C (powBK inp.C.n) s' pc with haE
  have ha0 : aE ≠ 0 := hprin.1
  refine ⟨ha0, ?_⟩
  have hne : embR R aE ≠ 0 := (_root_.map_ne_zero _).2 ha0
  rw [DPlace.res_logDeriv p hne]
  have hm1 := resDivP_m F S inp 0
  have hg := scaleOf_pos mults
  by_cases hseen : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (embR R a)).order ≠ 0
  · obtain ⟨P, e, hDO⟩ := dplace_over_of Ck L R p hseen
    -- the order of `a`
    have hval : Place.val inp.C P aE = WithZero.exp (-(D P - E P)) := by
      rw [← Risch.K0.Wrap.placeVal_eq, hprin.2 P, neg_sub]
    have hord := hDO.2 aE (D P - E P) ha0 hval
    have hEP : E P = 0 := congrFun hE P
    have hDP : D P = (N : ℤ) * Risch.GC.K.wdivFun inp.C s m₁ P := by
      rw [congrFun hD P, (supportP_prec F S inp hCs hsq hsm 0 (precNP F S inp mN) mN).1, hmN]
      exact Risch.GC.K.wdivFun_scaleM (C := inp.C) _ _ _ _
    -- the residue of `g`
    obtain ⟨-, -, hres⟩ := resDivP_spec F S hC hd hrat 0
    have h5 := hres Ck L R p P e hDO
    rw [wdivFun_resDivP F S inp P] at h5
    rw [hord, hEP, sub_zero, hDP]
    have hm0 : ((resDivP F S inp 0).1 : Ck) ≠ 0 := by exact_mod_cast (show (resDivP F S inp 0).1 ≠ 0 by omega)
    have hN0 : (N : Ck) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [map_div₀, map_mul, map_natCast, map_natCast, map_natCast]
    push_cast
    field_simp
    rw [← hmults, ← hs, ← hgdef, ← hm₁] at h5
    push_cast at h5
    linear_combination h5
  · push Not at hseen
    rw [res_unseen_P hC R p hseen, hseen aE ha0]
    simp

/-- **P7-S7 `ratBranchP_holds`** (signed §2.28.22): on class P with `den ≠ 0` and `resRatP inp = true`, every answer of
`ratBranchP` holds in every realization. -/
theorem ratBranchP_holds (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (hC : ClassP inp.C)
    (hd : inp.den ≠ 0) (hrr : P4.resRatP inp = true) (R : AlgReal inp Ck L) :
    (ratBranchP F S inp hC).Holds R := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  have hrat := (P4.resRatP_iff inp hC hd).1 hrr
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S inp hCs hsq hsm 0
  obtain ⟨-, hm, -⟩ := resDivP_spec F S hC hd hrat 0
  have hm₁ := checkMults_divMults (resDivP F S inp 0).2.1 (resDivP F S inp 0).2.2
    (scaleOf (resDivP F S inp 0).2.2) hm
  obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of inp.C _ _ _ _ (resDivP F S inp 0).2.1
    (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2) hsF hm₁
  have hgood := primeRatP_spec F S inp hC
  obtain ⟨hp, hR, hRH, hTT⟩ := hgood
  haveI : Fact (primeRatP F S inp hC).p.Prime := ⟨hp⟩
  unfold ratBranchP
  dsimp only
  split_ifs with hdeg
  · intro hel
    obtain ⟨hdeg₁, -⟩ := branch_core F S inp hC hd hrat R hel D₁ hD₁
    simp only [degGateP, bne_iff_ne, ne_eq] at hdeg
    apply hdeg
    have h := degP_eq_degWK F S inp hC _ (primeRatP_spec F S inp hC) 0 _ hm₁ D₁ hD₁
    rw [hdeg₁] at h
    exact h.symm
  · simp only [degGateP, bne_iff_ne, ne_eq, not_not] at hdeg
    split
    · trivial
    · rename_i N hN
      obtain ⟨hN1, hred⟩ := ordRedP_sound (primeRatP F S inp hC) hR inp.C (supportP F S inp 0) _ _ _ _ hCs hsq hsm
        hsF _ hm₁ hdeg hRH _ N hN D₁ hD₁
      have hsF' := suppFacts_supportP F S inp hCs hsq hsm (precNP F S inp (M1.Mults.smul (N : ℤ)
        (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)))
      have hprec := supportP_prec F S inp hCs hsq hsm 0 (precNP F S inp (M1.Mults.smul (N : ℤ)
        (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)))
        (M1.Mults.smul (N : ℤ) (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2))
      split
      · rename_i hnone
        intro hel
        obtain ⟨hdeg₁, k, hk, a, ha⟩ := branch_core F S inp hC hd hrat R hel D₁ hD₁
        obtain ⟨b, hb⟩ := (hTT D₁ hdeg₁ N hN1 hred).2 ⟨k, hk, a, ha⟩
        have hctx : CtxP S inp.C (powBK inp.C.n) (mcPowP inp.C) (powBK inp.C.atInf.n) (mcPowP inp.C.atInf)
            (supportP F S inp (precNP F S inp (M1.Mults.smul (N : ℤ)
              (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)))) :=
          ⟨hsF', hCs, hsq, hsm, hsF'.fin, hsF'.span, hsF'.inf⟩
        have hmN : Risch.GC.K.checkMults (supportP F S inp (precNP F S inp (M1.Mults.smul (N : ℤ)
            (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2))))
            (M1.Mults.smul (N : ℤ) (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)) = true := by
          rw [hprec.2]; exact Risch.GC.K.checkMults_scaleM _ hm₁
        have hsome := prinOfP_complete hctx _ hmN (precPP_supportP F S inp hC _ _ le_rfl) ⟨(N : ℤ) • D₁, b, ?_, ?_⟩
        · rw [hnone] at hsome; exact absurd hsome (by simp)
        · funext P
          rw [hprec.1, Finsupp.smul_apply, smul_eq_mul, show D₁ P = _ from congrFun hD₁ P]
          exact (Risch.GC.K.wdivFun_scaleM (C := inp.C) _ _ _ _).symm
        · rw [natCast_zsmul]; exact hb
      · rename_i pc hpc
        obtain ⟨-, D, E, -, -, hprin⟩ := prinOfP_sound inp.C _ _ _ _ _ hsF' hsF'.fin _ pc hpc
        have ha0 := hprin.1
        have hU : Risch.GC.K.vecL (powBK inp.C.n) inp.C pc.u ≠ 0 := fun h0 => ha0 (by
          rw [Risch.GC.K.aElem, h0, zero_div])
        have hδ : piPow ((supportP F S inp (precNP F S inp (M1.Mults.smul (N : ℤ)
            (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)))).fins.map (·.π)) pc.aexp ≠ 0 :=
          fun h0 => ha0 (by rw [Risch.GC.K.aElem, h0, CPolynomial.toPoly_zero, map_zero, div_zero])
        refine ratTailP_holds hC hd _ pc _ hU hδ (fun Ck' L' _ _ _ _ _ _ _ R' p => ?_) R
        have h := (ratTail_hres F S inp hC hd hrat N hN1 pc hpc R' p).2
        rw [embR_eq_toFF hC R'] at h
        exact h

/-- `ratTailP` never refuses (`residueFreeP` never does). -/
lemma ratTailP_ne_refused {inp : AlgInput} (s : Risch.GC.K.WSuppK ℚ W) (pc : PCert) (c : ℚ) (why : AlgRefuse) :
    ratTailP inp s pc c ≠ .refused why := by
  unfold ratTailP
  rcases h : P5.residueFreeP (remIn inp (bReduce (remP inp s pc c))) with a | _ | w
  · simp
  · simp
  · exact absurd h (P5.residueFreeP_ne_refused _ w)

/-- **P7-S8 `ratBranchP_ne_refused`** (signed §2.28.22): on class P with `den ≠ 0` and rational residues,
`ratBranchP` never refuses. -/
theorem ratBranchP_ne_refused (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (hC : ClassP inp.C)
    (hd : inp.den ≠ 0) (hrat : RationalResidues inp) (why : AlgRefuse) :
    ratBranchP F S inp hC ≠ .refused why := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S inp hCs hsq hsm 0
  obtain ⟨-, hm, -⟩ := resDivP_spec F S hC hd hrat 0
  have hm₁ := checkMults_divMults (resDivP F S inp 0).2.1 (resDivP F S inp 0).2.2
    (scaleOf (resDivP F S inp 0).2.2) hm
  obtain ⟨hp, hR, hRH, -⟩ := primeRatP_spec F S inp hC
  haveI : Fact (primeRatP F S inp hC).p.Prime := ⟨hp⟩
  unfold ratBranchP
  dsimp only
  split_ifs with hdeg
  · simp
  · simp only [degGateP, bne_iff_ne, ne_eq, not_not] at hdeg
    split
    · rename_i hnone
      obtain ⟨N, hN⟩ := ordRedP_complete (primeRatP F S inp hC) hR inp.C hCs hsq hsm _ _ _ _ _
        hsF _ hm₁ hdeg hRH _ le_rfl
      have hN' : ordRedP (primeRatP F S inp hC) inp.C (resDivP F S inp 0).2.1
          (divMults (scaleOf (resDivP F S inp 0).2.2) (resDivP F S inp 0).2.2)
          (ordFuelP (primeRatP F S inp hC).p inp.C.n) = some N := hN
      rw [hnone] at hN'
      cases hN'
    · split
      · simp
      · exact ratTailP_ne_refused _ _ _ why

end Risch.AlgC.M4.P7
