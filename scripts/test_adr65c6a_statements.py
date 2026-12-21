"""Negative control for Test/Adr65C6aStatements.lean (run: python3 scripts/test_adr65c6a_statements.py).

`Test/Adr65C6aStatements.lean` restates ADR 0065 C6-7b's section `C6de` (2026-12-17) and C6a's, C6a-3's and C6a-4's
statements and body pins: sections `C6de`, `C6a`, `C6aT`, `C6aBody`, `C6a3`, `C6a3Body`, `C6a4`, `C6a4Body`.

Split from `scripts/test_adr65_statements.py` and `Test/Adr65Statements.lean` by stage (the lead, 2026-12-20: that
script's 306 sequential compiles of the whole file, about an hour, were in no gate). Each piece is the old file's
header, a consecutive run of its sections and its closing line, verbatim; the rows whose `old` lies in this piece
moved here unchanged. Each statement is restated verbatim, proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons; definitions are pinned by their bodies.

Each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). The driver is the old script's (logic unchanged). Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr65c6a_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr65C6aStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("torsion_iff_red_C_ext without goodRedCK",
     "    (hgood : Risch.GC.C6.goodRedCK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ\n      = true)\n    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]\n    (xA : K') (a : List K') (hPA : checkPtAK C.n (CM.mapMC ι mc) xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discBK C.n (CM.mapMC ι mc)).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC ι C))) (hvA : IsPlaceAK (CM.mapC ι C) (CM.mapB ι B) vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n (CM.mapMC ι mc) xA a ε = true)\n    (θ : List (Poly K')) (θO : Risch.GC.K.OC (CM.mapC ι C))\n    (hθO : (θO : FF (CM.mapC ι C)) = ∑ i : Fin (CM.mapC ι C).n,\n      algebraMap (Polynomial K') (FF (CM.mapC ι C)) (tp (lget θ i)) * (CM.mapB ι B).elemR (CM.mapC ι C) i)\n    (η : List (ZMod R.p)) (hsep : checkSepK R C.n (CM.mapMC ι mc) xA a ε θ η = true)\n    (Lg : List (List K'))\n    (hLg : leftInvPK R Lg (taylorCK C.n (CM.mapMC ι mc) xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurveK R (CM.mapC ι C)),\n      Risch.GC.K.PrincipalRel (redCurveK R (CM.mapC ι C))\n        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_ext hK ι C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep Lg hLg D N hN hred",
     "    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]\n    (xA : K') (a : List K') (hPA : checkPtAK C.n (CM.mapMC ι mc) xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discBK C.n (CM.mapMC ι mc)).eval xA ≠ 0)\n    (vA : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC ι C))) (hvA : IsPlaceAK (CM.mapC ι C) (CM.mapB ι B) vA xA a)\n    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n (CM.mapMC ι mc) xA a ε = true)\n    (θ : List (Poly K')) (θO : Risch.GC.K.OC (CM.mapC ι C))\n    (hθO : (θO : FF (CM.mapC ι C)) = ∑ i : Fin (CM.mapC ι C).n,\n      algebraMap (Polynomial K') (FF (CM.mapC ι C)) (tp (lget θ i)) * (CM.mapB ι B).elemR (CM.mapC ι C) i)\n    (η : List (ZMod R.p)) (hsep : checkSepK R C.n (CM.mapMC ι mc) xA a ε θ η = true)\n    (Lg : List (List K'))\n    (hLg : leftInvPK R Lg (taylorCK C.n (CM.mapMC ι mc) xA a δ (genusC δ)) (genusC δ) = true)\n    (D : Risch.GC.K.Divisor C) (N : ℕ) (hN : 1 ≤ N)\n    (hred : ∃ φ : FF (redCurveK R (CM.mapC ι C)),\n      Risch.GC.K.PrincipalRel (redCurveK R (CM.mapC ι C))\n        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ) :\n    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔\n      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by\n  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_ext hK ι C hn hl hA R σ hR hp2 sorry xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep Lg hLg D N hN hred",
     "a stronger, false statement (bad reduction at the prime of K′)"),
    ("torsion_iff_red_C_ext with hred at N = 1",
     "        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ) :",
     "        (redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ) :",
     "a stronger hypothesis than signed off"),
    ("exists_nonWeierCK without Rp ≠ 0",
     "∃ Rp : K[X], Rp ≠ 0 ∧ ∀ {K' : Type}",
     "∃ Rp : K[X], ∀ {K' : Type}",
     "vacuous with Rp = 0"),
    ("exists_basePointK without K′ finite over K",
     "      (letI := ι.toAlgebra; Module.Finite K K') ∧\n        ∃ a : List K', checkPtAK",
     "        ∃ a : List K', checkPtAK",
     "a weaker conclusion than signed off"),
    ("exists_leftInv_cofinite at every prime",
     "∃ B₀ : ℕ, ∀ b, B₀ ≤ b → ∃ L, leftInvPK (Dsys.find b m) L",
     "∃ B₀ : ℕ, ∀ b, ∃ L, leftInvPK (Dsys.find b m) L",
     "a stronger, false statement (finitely many primes fail)"),
    ("deg_divBCK with the degree doubled",
     "Divisor.deg C' (divBCK ι C C' D) = Divisor.deg C D",
     "Divisor.deg C' (divBCK ι C C' D) = 2 * Divisor.deg C D",
     "a false statement"),
    ("checkFlat_sound without the root of q",
     "        ι NF.gen = NF.ofCPoly f.β ∧ ((tp q).map ι).eval (NF.ofCPoly f.α) = 0 := by",
     "        ι NF.gen = NF.ofCPoly f.β := by",
     "a weaker conclusion than signed off"),
    ("checkFlat_sound with the degree claim",
     "      ∃ ι : NF P →+* NF (flatField f), (∀ x, ι x = embNF (NF.ofCPoly f.β) x) ∧",
     "      (flatField f).d = P.d * q.natDegree ∧ ∃ ι : NF P →+* NF (flatField f), (∀ x, ι x = embNF (NF.ofCPoly f.β) x) ∧",
     "a false statement (probe 5: M = X² + 1 passes for z² + 1 over ℚ(i))"),
    ("checkFlat_flattenNF without irreducibility",
     "    (hirr : Irreducible (tp q)) : checkFlat q (flattenNF q) = true := by\n  exact _root_.Risch.GC.C6a.checkFlat_flattenNF q hm hirr",
     "    : checkFlat q (flattenNF q) = true := by\n  exact _root_.Risch.GC.C6a.checkFlat_flattenNF q hm sorry",
     "a false statement (probe 3: z² + 1 over ℚ(i))"),
    ("yA_eq_of_check without checkYA",
     "    (hPA : checkPtAK C.n mc xA a = true) (yA' : K) (hy : checkYA C B xA a yA' = true)\n    (hg : genericA C B mc xA yA' = true) : yA' = yA hA xA a hPA := by\n  exact _root_.Risch.GC.C6a.yA_eq_of_check hA xA a hPA yA' hy hg",
     "    (hPA : checkPtAK C.n mc xA a = true) (yA' : K)\n    (hg : genericA C B mc xA yA' = true) : yA' = yA hA xA a hPA := by\n  exact _root_.Risch.GC.C6a.yA_eq_of_check hA xA a hPA yA' sorry hg",
     "a false statement (probe 6: −3 at (2, 3))"),
    ("taylorCKc_eq without genericA",
     "    (hg : genericA C B mc xA yA' = true) (d : ℕ) :\n    taylorCKc C B mc xA yA' δ d = taylorCK C.n mc xA a δ d := by\n  exact _root_.Risch.GC.C6a.taylorCKc_eq hA xA a hPA yA' hy hg d",
     "    (d : ℕ) :\n    taylorCKc C B mc xA yA' δ d = taylorCK C.n mc xA a δ d := by\n  exact _root_.Risch.GC.C6a.taylorCKc_eq hA xA a hPA yA' hy sorry d",
     "a stronger statement than signed off (F_y = 0)"),
    ("genericA_of_nonWeier without Rg ≠ 0",
     "    ∃ Rg : K[X], Rg ≠ 0 ∧ ∀ (xA : K)",
     "    ∃ Rg : K[X], ∀ (xA : K)",
     "vacuous with Rg = 0"),
    ("checkFlat body without the root check",
     "    evalQ (modulusC P) (NF.ofCPoly f.β : NF (flatField f)) == 0 &&\n    (mapNF (NF.ofCPoly f.β : NF (flatField f)) q).eval (NF.ofCPoly f.α) == 0)",
     "    evalQ (modulusC P) (NF.ofCPoly f.β : NF (flatField f)) == 0)",
     "a weaker check than signed off"),
    ("embNF body with a shifted power",
     "  ((evalQ x.toCPoly β) : NF Q) := rfl",
     "  ((evalQ x.toCPoly (β * β)) : NF Q) := rfl",
     "a different embedding"),
    ("checkYA body without F(x_A, y_A) = 0",
     "  (((Risch.AlgC.M4.P2.evalK (csC C) xA yA == 0) &&\n  (List.range C.n).all",
     "  (((List.range C.n).all",
     "a weaker check than signed off (probe 6's −3 would need only the basis equations)"),
    ("genericA body without F_y ≠ 0",
     "(discBK C.n mc).eval xA != 0 &&\n    sgetK (sBivK 1 (csD (csC C)) (xsK xA) [yA]) 0 != 0)",
     "(discBK C.n mc).eval xA != 0)",
     "a weaker check than signed off (probe 7's (−1, 0))"),
    ("place_complete_C without the span over K",
     "    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =\n      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule) :\n    CompleteBC S₀ S C B := by\n  exact _root_.Risch.GC.C6a.place_complete_C hK S₀ S C B mc hmax hsp hmaxK hspK",
     "    :\n    CompleteBC S₀ S C B := by\n  exact _root_.Risch.GC.C6a.place_complete_C hK S₀ S C B mc hmax hsp hmaxK sorry",
     "a stronger statement than signed off"),
    ("suppFacts_bcSupp without checkMaxAt at infinity",
     "    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)\n    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) :\n    Risch.GC.K.SuppFacts (F P).toIrrCert (C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc)\n      (OrderBasis.bc Bi) (MaxCert.bc mci) (bcSupp F P C mc mci s) := by\n  exact _root_.Risch.GC.C6a.suppFacts_bcSupp F P S₀ C hn hB hBi s hs",
     "    (hB : checkMax C B mc = true)\n    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) :\n    Risch.GC.K.SuppFacts (F P).toIrrCert (C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc)\n      (OrderBasis.bc Bi) (MaxCert.bc mci) (bcSupp F P C mc mci s) := by\n  exact _root_.Risch.GC.C6a.suppFacts_bcSupp F P S₀ C hn hB sorry s hs",
     "a stronger statement than signed off"),
    ("listed_bcSupp without coverage over Q",
     "    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) (g : PQ)\n    (hcov : ∀ v : HeightOneSpectrum (Risch.GC.OC C),\n      algebraMap (Polynomial ℚ) (Risch.GC.OC C) (CPolynomial.toPoly g) ∈ v.asIdeal →\n        ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal)\n    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF P))))\n    (hQ' : algebraMap (Polynomial (NF P)) (Risch.GC.K.OC (C.baseChange (NF P)))\n      ((CPolynomial.toPoly g).map (algebraMap ℚ (NF P))) ∈ Q'.asIdeal) :\n    ∃ fK ∈ (bcSupp F P C mc mci s).fins, ∃ wK ∈ fK.places,\n      Risch.GC.K.PlaceIs (C.baseChange (NF P)) wK Q'.asIdeal := by\n  exact _root_.Risch.GC.C6a.listed_bcSupp F P S₀ C hn hB hBi s hs g hcov Q' hQ'",
     "    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) (g : PQ)\n    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF P))))\n    (hQ' : algebraMap (Polynomial (NF P)) (Risch.GC.K.OC (C.baseChange (NF P)))\n      ((CPolynomial.toPoly g).map (algebraMap ℚ (NF P))) ∈ Q'.asIdeal) :\n    ∃ fK ∈ (bcSupp F P C mc mci s).fins, ∃ wK ∈ fK.places,\n      Risch.GC.K.PlaceIs (C.baseChange (NF P)) wK Q'.asIdeal := by\n  exact _root_.Risch.GC.C6a.listed_bcSupp F P S₀ C hn hB hBi s hs g sorry Q' hQ'",
     "a false statement (probe 6: a support missing a fibre)"),
    ("readFin_bcAt with the reading shifted",
     "      AdjoinRoot.mk _ (tp (mapP v)) := by\n  exact _root_.Risch.GC.C6a.readFin_bcAt",
     "      AdjoinRoot.mk _ (tp (mapP (v + 1))) := by\n  exact _root_.Risch.GC.C6a.readFin_bcAt",
     "a false statement"),
    ("resDivCK_spec with 2 ≤ m",
     "      1 ≤ m ∧\n      Risch.GC.K.SuppFacts (F (resFieldC C B mc R i)).toIrrCert",
     "      2 ≤ m ∧\n      Risch.GC.K.SuppFacts (F (resFieldC C B mc R i)).toIrrCert",
     "a false statement (probe 2: m = 1)"),
    ("resDivCK_spec without R.d squarefree",
     "    (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d))) (hVm : (tp R.d).Monic) (i : ℕ)\n    (hi : i < (resFactorsC C B mc R).length) (h2 : 2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree)\n    [Fact (Irreducible (resFieldC C B mc R i).poly)]\n    [Fact (Irreducible (C.baseChange (NF (resFieldC C B mc R i))).toPolyK)] :\n    ∃ m s mDs Bi mci, resDivCK C B mc R i = some (m, s, mDs) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n      1 ≤ m ∧\n      Risch.GC.K.SuppFacts (F (resFieldC C B mc R i)).toIrrCert (C.baseChange (NF (resFieldC C B mc R i)))\n        (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) s ∧\n      mDs.length = ((resFactorsC C B mc R).getD i 0).natDegree ∧\n      (∀ k < mDs.length, Risch.GC.K.checkMults s (mDs.getD k default) = true) ∧\n      (∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)),\n        π ∈ (factorQ R.d).map (·.1) → w ∈ (fibreC2 F S C B mc π).places →\n        ∀ μk ∈ b2_facs (F (resFieldC C B mc R i)) (mapP w.μ),\n        ∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),\n          Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i)))\n            (PlaceWK.bcAt (F (resFieldC C B mc R i)).toIrrCert w μk\n              (b2_piOf (F (resFieldC C B mc R i)) π w.α μk)) v.asIdeal →\n          ∃ r : PQ, readFinC C B R (ofK w) = some r ∧ ∀ k < mDs.length,\n            ((Risch.GC.K.wdivFun (C.baseChange (NF (resFieldC C B mc R i))) s (mDs.getD k default) (.inl v) : ℤ) : ℚ)\n              = (m : ℚ) * crdK (resFieldC C B mc R i)\n                (trK μk (nred μk (mapP r)) / (μk.natDegree : NF (resFieldC C B mc R i))) k) ∧\n      (∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),\n        algebraMap (Polynomial (NF (resFieldC C B mc R i))) (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i))))\n            ((tp R.d).map (algebraMap ℚ (NF (resFieldC C B mc R i)))) ∈ v.asIdeal →\n          ∃ fK ∈ s.fins, ∃ wK ∈ fK.places,\n            Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i))) wK v.asIdeal) := by\n  exact _root_.Risch.GC.C6a.resDivCK_spec C B mc hB hn hl R hR hVm i hi h2",
     "    (hVm : (tp R.d).Monic) (i : ℕ)\n    (hi : i < (resFactorsC C B mc R).length) (h2 : 2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree)\n    [Fact (Irreducible (resFieldC C B mc R i).poly)]\n    [Fact (Irreducible (C.baseChange (NF (resFieldC C B mc R i))).toPolyK)] :\n    ∃ m s mDs Bi mci, resDivCK C B mc R i = some (m, s, mDs) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n      1 ≤ m ∧\n      Risch.GC.K.SuppFacts (F (resFieldC C B mc R i)).toIrrCert (C.baseChange (NF (resFieldC C B mc R i)))\n        (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) s ∧\n      mDs.length = ((resFactorsC C B mc R).getD i 0).natDegree ∧\n      (∀ k < mDs.length, Risch.GC.K.checkMults s (mDs.getD k default) = true) ∧\n      (∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)),\n        π ∈ (factorQ R.d).map (·.1) → w ∈ (fibreC2 F S C B mc π).places →\n        ∀ μk ∈ b2_facs (F (resFieldC C B mc R i)) (mapP w.μ),\n        ∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),\n          Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i)))\n            (PlaceWK.bcAt (F (resFieldC C B mc R i)).toIrrCert w μk\n              (b2_piOf (F (resFieldC C B mc R i)) π w.α μk)) v.asIdeal →\n          ∃ r : PQ, readFinC C B R (ofK w) = some r ∧ ∀ k < mDs.length,\n            ((Risch.GC.K.wdivFun (C.baseChange (NF (resFieldC C B mc R i))) s (mDs.getD k default) (.inl v) : ℤ) : ℚ)\n              = (m : ℚ) * crdK (resFieldC C B mc R i)\n                (trK μk (nred μk (mapP r)) / (μk.natDegree : NF (resFieldC C B mc R i))) k) ∧\n      (∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),\n        algebraMap (Polynomial (NF (resFieldC C B mc R i))) (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i))))\n            ((tp R.d).map (algebraMap ℚ (NF (resFieldC C B mc R i)))) ∈ v.asIdeal →\n          ∃ fK ∈ s.fins, ∃ wK ∈ fK.places,\n            Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i))) wK v.asIdeal) := by\n  exact _root_.Risch.GC.C6a.resDivCK_spec C B mc hB hn hl R sorry hVm i hi h2",
     "a stronger statement than signed off (probe 6)"),
    ("CompleteBC body with a vacuous conclusion",
     "      LiesOver C K (.inl Q') (.inl P) e → ∃ μk ∈ μs, Q' = Q μk) : Prop) := rfl",
     "      LiesOver C K (.inl Q') (.inl P) e → ∃ μk ∈ μs, Q' = Q μk ∨ True) : Prop) := rfl",
     "a weaker definition"),
    ("bcSupp body with the finite separator at infinity",
     "sepFK Fs n (MaxCert.bc mci) (s.inf, m0.inf) πI⟩⟩) : Risch.GC.K.WSuppK (NF P) Unit) := rfl",
     "sepFK Fs n (MaxCert.bc mc) (s.inf, m0.inf) πI⟩⟩) : Risch.GC.K.WSuppK (NF P) Unit) := rfl",
     "a different definition"),
    ("resDivCK body with coordinate 0 everywhere",
     "    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)) :",
     "    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a 0).num), avgI.map fun a => ((m : ℚ) * crdK P a 0).num⟩)) :",
     "a different definition"),
    ("readInfC body lifting 0 steps",
     "    (((w.e : ℤ) + w.e * ic.1 + 1 - w.ys.length).toNat)\n  let w : PlaceW := { w with ys := wl.ys, M := wl.M, z0 := wl.z0 }",
     "    0\n  let w : PlaceW := { w with ys := wl.ys, M := wl.M, z0 := wl.z0 }",
     "a different definition (no lift: the reading at infinity fails on x³ + 1/x on y² = x, §28.21)"),
    ("resSuppC body over R.d squared",
     "  | some (Bi, mci) => some ⟨(Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1),",
     "  | some (Bi, mci) => some ⟨(Risch.AlgC.factorQ (R.d * R.d)).map (fun qe => fibreC2 F S C B mc qe.1),",
     "a different definition"),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem torsion_iff_red_C_ext ', 'theorem  torsion_iff_red_C_ext ')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65C6aStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65c6a_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        rc, out = compile_copy(work, name, src.replace(old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr65C6aStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65C6aStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
