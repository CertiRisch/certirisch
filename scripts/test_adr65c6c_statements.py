"""Negative control for Test/Adr65C6cStatements.lean (run: python3 scripts/test_adr65c6c_statements.py).

`Test/Adr65C6cStatements.lean` restates ADR 0065 C6c-1+2's S1–S11 and D1–D9 bodies (2026-12-17), C6c-6's S1–S3, S5–S13
and D1's body (2026-12-18), C6c-4's S1–S4, S8–S10 and the bodies they reach (2026-12-18), C6c-3's S1–S9 and bodies,
re-targeted to §28.27 (A)'s two-pair texts with `goodInfCK`'s body (2026-12-19): sections `C6c12`, `C6c12Body`,
`C6c6`, `C6c6Body`, `C6c4`, `C6c4Body`, `C6c3`, `C6c3Body`.

Split from `scripts/test_adr65_statements.py` and `Test/Adr65Statements.lean` by stage (the lead, 2026-12-20: that
script's 306 sequential compiles of the whole file, about an hour, were in no gate). Each piece is the old file's
header, a consecutive run of its sections and its closing line, verbatim; the rows whose `old` lies in this piece
moved here unchanged. Each statement is restated verbatim, proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons; definitions are pinned by their bodies.

Each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). The driver is the old script's (logic unchanged). Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr65c6c_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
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
SRC = ROOT / "Test" / "Adr65C6cStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    # C6c-1+2 (S1–S11 and D1–D9's bodies, frozen-v5; §28.16)
    ("gC_val without checkMax",
     "    (hB : checkMax inp.C B mc = true) :\n    BElt.val inp.C B (gC inp B mc) = gF inp := by\n  exact _root_.Risch.GC.C6c.gC_val inp hB",
     "    :\n    BElt.val inp.C B (gC inp B mc) = gF inp := by\n  exact _root_.Risch.GC.C6c.gC_val inp sorry",
     "a stronger statement than signed off (no maximal-order check)"),
    ("residueFreeC_deriv without rowAt0 a.v.den ≠ 0",
     "    a.blocks = [] ∧ rowAt0 a.v.den ≠ 0 ∧ (aeltVal0 inp.C a.v)′ = gF inp := by",
     "    a.blocks = [] ∧ (aeltVal0 inp.C a.v)′ = gF inp := by",
     "a weaker statement than signed off (a zero denominator makes aeltVal0 meaningless)"),
    ("absIrrDecide_one_length from checkAccept alone",
     "    {mci : MaxCert K} {δ : List ℤ} (h : R2.absIrrDecide C = .accept B mc Bi mci δ) : mc.one.length ≤ C.n := by",
     "    {mci : MaxCert K} {δ : List ℤ} (h : AC.checkAccept C B mc Bi mci δ = true) : mc.one.length ≤ C.n := by",
     "a false statement (v4-1: the padded certificate passes checkAccept with mc.one.length = 3 > 2)"),
    ("prinOfC_complete without hone",
     "    (hone : mc.one.length ≤ C.n) {Bs : OrderBasis K}\n    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)\n    (hm : Risch.GC.K.checkMults s m = true) (hp : precC C B Bi δs s m = true)\n    (hpr : ∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧\n      Risch.GC.K.PrincipalRel C E 0 a) :\n    (prinOfC C B mc Bi δs s m).isSome := by\n  exact _root_.Risch.GC.C6c.prinOfC_complete S C hA hone s hs m hm hp hpr",
     "    {Bs : OrderBasis K}\n    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)\n    (hm : Risch.GC.K.checkMults s m = true) (hp : precC C B Bi δs s m = true)\n    (hpr : ∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧\n      Risch.GC.K.PrincipalRel C E 0 a) :\n    (prinOfC C B mc Bi δs s m).isSome := by\n  exact _root_.Risch.GC.C6c.prinOfC_complete S C hA sorry s hs m hm hp hpr",
     "a false statement (v4-1: the padded certificate, D-C6c12-7)"),
    ("liftSuppC_spec without SuppFacts kept",
     "    Risch.GC.K.SuppFacts S C B mc Bs mcs (liftSuppC C s N) ∧\n      (∀ m, Risch.GC.K.checkMults (liftSuppC C s N) m",
     "    (∀ m, Risch.GC.K.checkMults (liftSuppC C s N) m",
     "a weaker statement than signed off"),
    ("precC_liftSuppC with one step fewer",
     "    (hm : Risch.GC.K.checkMults s m = true) (N : ℕ) (hN : precNC C B Bi δs s m ≤ N) :",
     "    (hm : Risch.GC.K.checkMults s m = true) (N : ℕ) (hN : precNC C B Bi δs s m ≤ N + 1) :",
     "a stronger statement than signed off (a smaller lift)"),
    ("degWK_resDiv_eq_zero without resRatC on the ℚ conjunct",
     "    (C4.resRatC C B mc (C3.hermC C B g).r = true →\n      ∀ m s Δ, C4.resDivC C B mc (C3.hermC C B g).r = some (m, s, Δ) → degWK s Δ = 0) ∧",
     "    (∀ m s Δ, C4.resDivC C B mc (C3.hermC C B g).r = some (m, s, Δ) → degWK s Δ = 0) ∧",
     "a false statement (v3-1, D-C6c12-5: y² = x, 1/(x² + x − 1) has degree 4)"),
    ("degWK_resDiv_eq_zero without hD",
     "    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hD : R2.absIrrDecide C = .accept B mc Bi mci δ)\n    (hA : AC.checkAccept C B mc Bi mci δ = true) (g : BElt)\n    (hg : g.d ≠ 0) (hRT : ResThmC C Fact.out) :\n    (C4.resRatC C B mc (C3.hermC C B g).r = true →\n      ∀ m s Δ, C4.resDivC C B mc (C3.hermC C B g).r = some (m, s, Δ) → degWK s Δ = 0) ∧\n      ∀ i, 2 ≤ ((C6a.resFactorsC C B mc (C3.hermC C B g).r).getD i 0).natDegree →\n        ∀ [Fact (Irreducible (C6a.resFieldC C B mc (C3.hermC C B g).r i).poly)] m s mDs,\n          C6a.resDivCK C B mc (C3.hermC C B g).r i = some (m, s, mDs) → ∀ Δ ∈ mDs, degWK s Δ = 0 := by\n  exact _root_.Risch.GC.C6c.degWK_resDiv_eq_zero C hD hA g hg hRT",
     "    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}\n    (hA : AC.checkAccept C B mc Bi mci δ = true) (g : BElt)\n    (hg : g.d ≠ 0) (hRT : ResThmC C Fact.out) :\n    (C4.resRatC C B mc (C3.hermC C B g).r = true →\n      ∀ m s Δ, C4.resDivC C B mc (C3.hermC C B g).r = some (m, s, Δ) → degWK s Δ = 0) ∧\n      ∀ i, 2 ≤ ((C6a.resFactorsC C B mc (C3.hermC C B g).r).getD i 0).natDegree →\n        ∀ [Fact (Irreducible (C6a.resFieldC C B mc (C3.hermC C B g).r i).poly)] m s mDs,\n          C6a.resDivCK C B mc (C3.hermC C B g).r i = some (m, s, mDs) → ∀ Δ ∈ mDs, degWK s Δ = 0 := by\n  exact _root_.Risch.GC.C6c.degWK_resDiv_eq_zero C sorry hA g hg hRT",
     "the text before D-C6c12-9 (a) (any checkAccept certificate; ResThmC covers only absIrrDecide's)"),
    ("integrateMC0_holds for any answer",
     "    (h : integrateMC0 inp = .integral a) : (AlgResult2.integral a : AlgResult2 inp).Holds R := by\n  exact _root_.Risch.GC.C6c.integrateMC0_holds inp Ck L R a h",
     "    : (AlgResult2.integral a : AlgResult2 inp).Holds R := by\n  exact _root_.Risch.GC.C6c.integrateMC0_holds inp Ck L R a sorry",
     "a false statement (every AlgAntider2 would hold)"),
    ("integrateMC0_refused allowing outOfScope everywhere",
     "    why.Meaning (fun inp => SC inp ∧ genusMC inp = 0) inp := by",
     "    why.Meaning (fun _ => False) inp := by",
     "a weaker statement than signed off (outOfScope allowed on SC genus-0 inputs)"),
    ("SC body without AbsIrr",
     "  ((inp.Valid ∧ AbsIrr inp.C) : Prop) := rfl",
     "  ((inp.Valid) : Prop) := rfl",
     "a larger scope than signed off (§5)"),
    ("prinOfC body without its self-check",
     "      if Risch.GC.K.checkPrinRest C B mc s m (M2.zeroOnK s) pc then some pc else none) : Option (PCert K)) := rfl",
     "      some pc) : Option (PCert K)) := rfl",
     "an unchecked witness (D-C6c-3)"),
    ("liftSuppC body lifting 0 steps",
     "  ((⟨s.fins.map fun fw => { fw with places := fw.places.map fun w => liftWN C w N },\n    { s.inf with places := s.inf.places.map fun w => liftWN C.atInf w N }⟩)",
     "  ((⟨s.fins.map fun fw => { fw with places := fw.places.map fun w => liftWN C w 0 },\n    { s.inf with places := s.inf.places.map fun w => liftWN C.atInf w 0 }⟩)",
     "a different definition (no precision; probe (7)'s 5·(P₀ − ∞) fails unlifted)"),
    ("ResThmC body without the places at infinity",
     "(nred wv.1.μ wv.2)).sum).sum +\n        ((s.inf.places.zip qi).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum = 0) : Prop) := rfl",
     "(nred wv.1.μ wv.2)).sum).sum = 0) : Prop) := rfl",
     "a different, false hypothesis (v3-2: the finite part of 1/x is nonzero)"),
    ("integrateMC0 body without the checkAccept test",
     "    if AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0 then",
     "    if C5c.genusC δ == 0 then",
     "the text before D-C6c12-8 (an unchecked certificate)"),
    # C6c-6 (S1–S3, S5–S13 and D1 DOverC's body, frozen-v3; §28.17–§28.21)
    ('rbTail_residueFree without hnl',
     '    (hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)\n    (hcs : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) = some cs)\n    (hout : ∀ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length,\n      (rbAtC0 inp B mc Bi δ i).isNoOrder = false ∧ (rbAtC0 inp B mc Bi δ i).isNotPrin = false)\n    (R : AlgReal inp Ck L) (p : DPlace Ck L) :\n    p.res (R.gVal - ((logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs\n      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.mOf)\n      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.NOf)\n      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.gsOf)\n      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map\n        RBOut.usOf)).map (blockVal R)).sum) = 0 := by\n  exact _root_.Risch.GC.C6c.rbTail_residueFree hC hA hd hnl hcs hout R p',
     '    (hcs : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) = some cs)\n    (hout : ∀ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length,\n      (rbAtC0 inp B mc Bi δ i).isNoOrder = false ∧ (rbAtC0 inp B mc Bi δ i).isNotPrin = false)\n    (R : AlgReal inp Ck L) (p : DPlace Ck L) :\n    p.res (R.gVal - ((logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs\n      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.mOf)\n      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.NOf)\n      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.gsOf)\n      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map\n        RBOut.usOf)).map (blockVal R)).sum) = 0 := by\n  exact _root_.Risch.GC.C6c.rbTail_residueFree hC hA hd sorry hcs hout R p',
     'a false statement (permanent test P7: 1/x on y² = x, all residues rational, psiOf answers, no blocks)'),
    ('rbTail_residueFree without the notPrin conjunct',
     '      (rbAtC0 inp B mc Bi δ i).isNoOrder = false ∧ (rbAtC0 inp B mc Bi δ i).isNotPrin = false)',
     '      (rbAtC0 inp B mc Bi δ i).isNoOrder = false)',
     'a stronger statement than signed off (a notPrin factor contributes no block)'),
    ('integrateMC0_sound for every answer',
     '    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (integrateMC0 inp).Holds R := by',
     '    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgResult2 inp) : a.Holds R := by',
     'a false statement (an answer the run did not give, e.g. notElementary for 1, holds nowhere)'),
    ('resDivC_res with the index e dropped',
     '    (m : Ck) * p.res R.gVal = (e : Ck) * (Risch.GC.K.wdivFun inp.C s Δ Q : Ck) := by',
     '    (m : Ck) * p.res R.gVal = (Risch.GC.K.wdivFun inp.C s Δ Q : Ck) := by',
     'a false statement at a ramified place (1/x on y² = x: e = 2 at x = 0)'),
    ('resDivCK_res with the index e dropped',
     '        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s',
     '        (Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s',
     'a false statement at a ramified place'),
    ('residueFree_of_resZeroC without resZeroC',
     '    (hd : inp.den ≠ 0) (hz : C4.resZeroC inp.C B mc (remC inp B mc) = true)\n    (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.res R.gVal = 0 := by\n  exact _root_.Risch.GC.C6c.residueFree_of_resZeroC hC hA hd hz R p',
     '    (hd : inp.den ≠ 0)\n    (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.res R.gVal = 0 := by\n  exact _root_.Risch.GC.C6c.residueFree_of_resZeroC hC hA hd sorry R p',
     'a false statement (1/x has residue 2 at x = 0 on y² = x)'),
    ('const_of_order_zeroC without the order hypothesis',
     '(w : L) (hw : w ≠ 0) (hord : ∀ p : DPlace Ck L, (p.φ w).order = 0) : w′ = 0 := by\n  exact _root_.Risch.GC.C6c.const_of_order_zeroC hC hA R w hw hord',
     '(w : L) (hw : w ≠ 0) : w′ = 0 := by\n  exact _root_.Risch.GC.C6c.const_of_order_zeroC hC hA R w hw sorry',
     'a false statement (x is not a constant)'),
    ('elementary_iff_of_residueFree_C without residue-freeness',
     '    (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :\n    HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by\n  exact _root_.Risch.GC.C6c.elementary_iff_of_residueFree_C hC hA R h0',
     '    (R : AlgReal inp Ck L) :\n    HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by\n  exact _root_.Risch.GC.C6c.elementary_iff_of_residueFree_C hC hA R sorry',
     'a false statement (1/x: elementary, no antiderivative in L)'),
    ('antideriv_descentC without the antiderivative in L',
     '    (z : FF inp.C) (h : ∃ v : L, v′ = M1.embR R z) : ∃ w : FF inp.C, w′ = z := by\n  exact _root_.Risch.GC.C6c.antideriv_descentC hC R z h',
     '    (z : FF inp.C) : ∃ w : FF inp.C, w′ = z := by\n  exact _root_.Risch.GC.C6c.antideriv_descentC hC R z sorry',
     'a false statement (1/x has no antiderivative in FF C)'),
    ('deg_wdiv_eq_degWK off by one',
     '    C5c.Divisor.deg C D = degWK s m := by',
     '    C5c.Divisor.deg C D = degWK s m + 1 := by',
     'a false statement'),
    ('torsion_of_elementary_CQ with N = 1',
     '    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel inp.C (N • D) 0 a := by',
     '    ∃ a, Risch.GC.K.PrincipalRel inp.C D 0 a := by',
     'a stronger statement than signed off (torsion of order > 1, §28.12)'),
    ('torsion_of_elementary_CK with N = 1',
     '    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel\n      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (N • D) 0 a := by',
     '    ∃ a, Risch.GC.K.PrincipalRel\n      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) D 0 a := by',
     'a stronger statement than signed off (torsion of order > 1)'),
    ('ratTail_residueFree without the block subtracted',
     '    p.res (R.gVal - (([(pX, [(pC ((scaleOf Δ : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u,\n      piPow ((liftSuppC inp.C s (precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ))).fins.map (·.π)) pc.aexp⟩)])] :\n        List (PQ × List (PQ × AElt))).map (blockVal R)).sum) = 0 := by',
     '    p.res R.gVal = 0 := by',
     'a false statement (g = 1/x itself has residue 2 at x = 0)'),
    ('DOverC body with the index ignored',
     '    (p.φ (M1.embR R a)).order = (e : ℤ) * j) : Prop) := rfl',
     '    (p.φ (M1.embR R a)).order = j) : Prop) := rfl',
     'a different definition (every place unramified)'),
    # C6c-4 (S1–S4, S8–S10 and the D1–D7 / C6c-3 bodies they reach, frozen-v1; §28.24)
    ('primeTestAt_sound without the gate conjunct',
     "      redGateC (comapF ι R') C B mc Bi mci Bs mcs δ s m = true ∧ (comapF ι R').Realizes (σ'.comp ι) ∧\n",
     "      (comapF ι R').Realizes (σ'.comp ι) ∧\n",
     "a weaker statement than signed off (C6c-3's S11 needs the gate at R′ ∘ ι)"),
    ("primeTestAt_sound with the base point's checks weakened to True",
     '    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true)\n    (h : primeTestAt',
     '    (hbase : True)\n    (h : primeTestAt',
     'a stronger, false statement (checkPtAK and D(x_A) ≠ 0 come from baseCheckC, not from the prime)'),
    ('epsC_tube with D(x_A) ≠ 0 over K in place of p ∤ D(x_A)',
     '    (hD : R.res ((discBK C.n mc).eval xA) ≠ 0) :\n',
     '    (hD : (discBK C.n mc).eval xA ≠ 0) :\n',
     'a weaker hypothesis, false statement (p | D(x_A): T̄ singular, solve answers inr, epsC = [], checkTubeK rejects)'),
    ('epsC_tube with the tube check on []',
     '    checkTubeK R C.n mc xA a (epsC R C.n mc xA a) = true := by',
     '    checkTubeK R C.n mc xA a [] = true := by',
     'a false statement (the empty ε is no idempotent; checkTubeK rejects it)'),
    ('sepC_of_tube with η = ε in place of 1 − ε',
     '    checkSepK R C.n mc xA a ε (thetaC R C.n ε) (etaC C.n ε) = true := by',
     '    checkSepK R C.n mc xA a ε (thetaC R C.n ε) ε = true := by',
     'a different, false statement (θ̄ − θ̄(Ā) = 1 − ε̄, not ε̄)'),
    ('sepC_of_tube for any ε of length n',
     ' (hε : checkTubeK R C.n mc xA a ε = true) :\n    checkSepK',
     ' (hε : ε.length = C.n) :\n    checkSepK',
     'a stronger, false statement (ε = 0 gives η̄ = 1, θ̄ = 0)'),
    ('leftInvC_spec with det M ≠ 0 unreduced',
     '    (hdet : R.res (Risch.GC.K.detK M) ≠ 0) :\n    leftInvPK R (leftInvC R g M) M g = true := by',
     '    (hdet : Risch.GC.K.detK M ≠ 0) :\n    leftInvPK R (leftInvC R g M) M g = true := by',
     'a weaker hypothesis, false statement (det M = p: M̄ singular)'),
    ('comapF_realizes without R′ realized by σ′',
     '    (h : R.Realizes σ) : (comapF ι R).Realizes (σ.comp ι) := by\n  exact _root_.Risch.GC.C6c.Srch.comapF_realizes ι R σ h',
     '    : (comapF ι R).Realizes (σ.comp ι) := by\n  exact _root_.Risch.GC.C6c.Srch.comapF_realizes ι R σ sorry',
     'a stronger, false statement (any σ′)'),
    ('exists_baseOKNF without n ≥ 2',
     'theorem exists_baseOKNF (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)\n    {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :\n    ∃ x : ℕ, baseOKNF (P := P) C B mc δ x = true := by\n  exact _root_.Risch.GC.C6c.Srch.exists_baseOKNF (P := P) C hn hl hA',
     'theorem exists_baseOKNF (C : Curve) [Fact (Irreducible C.toPolyK)] (hl : C.low.length = C.n)\n    {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :\n    ∃ x : ℕ, baseOKNF (P := P) C B mc δ x = true := by\n  exact _root_.Risch.GC.C6c.Srch.exists_baseOKNF (P := P) C sorry hl hA',
     'a stronger statement than signed off (n = 1: genus and Taylor rows degenerate)'),
    ('xASearch_spec off by one',
     '      ∀ x < xASearch (P := P) C hn hl hA, baseOKNF (P := P) C B mc δ x = false := by',
     '      ∀ x < xASearch (P := P) C hn hl hA + 1, baseOKNF (P := P) C B mc δ x = false := by',
     'a false statement (the found x itself passes)'),
    ('primeTestAt body without the gate',
     "    redGateC (comapF ι R') C B mc Bi mci Bs mcs δ s m &&\n    witTestAt R'",
     "    witTestAt R'",
     'a different definition (primeTestC would accept primes where the reduced residue divisor is unchecked)'),
    ('redGateC body without deg D̄ = 0',
     '      Risch.GC.K.checkMults sm.1 sm.2 && degWK sm.1 sm.2 == 0\n  | none => false) : Bool) := rfl',
     '      Risch.GC.K.checkMults sm.1 sm.2\n  | none => false) : Bool) := rfl',
     'a different definition (the gate would pass a reduced divisor of nonzero degree)'),
    ('epsC body returning 0',
     '  | .inl x => List.ofFn x\n  | .inr _ => []) : List (ZMod R.p)) := rfl',
     '  | .inl x => List.ofFn (0 : Fin n → ZMod R.p)\n  | .inr _ => []) : List (ZMod R.p)) := rfl',
     'a different definition (the produced tube is always 0)'),
    ('baseCheckC body without genericA',
     '  ((checkPtAK C.n mc xA a && checkYA C B xA a yA && genericA C B mc xA yA &&\n',
     '  ((checkPtAK C.n mc xA a && checkYA C B xA a yA &&\n',
     'a different definition (the base point could lie over a branch point, D(x_A) = 0)'),
    # C6c-3 (S1–S9 and the D3a, D4, D5 bodies, frozen-v1 `b1673d6c…`; S10, S11, S11c → C6c-3b, §28.23)
    ('redInst without p ∤ n',
     '    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (hpn : C.n % R.p ≠ 0) :\n    Irreducible C0.toPolyK ∧ Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0) ∧\n      Irreducible (redCurveK R C).toPolyK ∧ Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C)) := by\n  exact _root_.Risch.GC.C6c.Ord.redInst R C B mc Bi mci δ C0 hC0 hgood hpn',
     '    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) :\n    Irreducible C0.toPolyK ∧ Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0) ∧\n      Irreducible (redCurveK R C).toPolyK ∧ Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C)) := by\n  exact _root_.Risch.GC.C6c.Ord.redInst R C B mc Bi mci δ C0 hC0 hgood sorry',
     'a stronger, false statement (p | n: the reduced curve can be inseparable over F_p(x))'),
    ('finite_effective without 0 ≤ E',
     '{E : Risch.GC.K.Divisor C | 0 ≤ E ∧ Risch.GC.C5c.Divisor.deg C E = d}.Finite := by',
     '{E : Risch.GC.K.Divisor C | Risch.GC.C5c.Divisor.deg C E = d}.Finite := by',
     'a stronger, false statement (P − Q + E for every pair of places: infinitely many divisors of degree d)'),
    ('torsion_of_finite without deg D = 0',
     '    (hD : Risch.GC.C5c.Divisor.deg C D = 0) :\n    ∃ N : ℕ, 1 ≤ N ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by\n  exact _root_.Risch.GC.C6c.Ord.torsion_of_finite C hA D hD',
     '    :\n    ∃ N : ℕ, 1 ≤ N ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by\n  exact _root_.Risch.GC.C6c.Ord.torsion_of_finite C hA D sorry',
     'a stronger, false statement (deg N·D = N·deg D ≠ 0, never principal)'),
    ('ordTestC_complete without the gate',
     'theorem ordTestC_complete (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)\n    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)\n    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true)\n    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}\n    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))\n    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]\n    (D0 : Risch.GC.K.Divisor C0)\n    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2)\n    (N : ℕ) (hN : 1 ≤ N) (hpr : ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 (N • D0) 0 φ) :\n    ordTestC R C B mc Bi mci Bs mcs δ s m N = true := by\n  exact _root_.Risch.GC.C6c.Ord.ordTestC_complete R C B mc Bi mci Bs mcs δ s m h hred D0 hD0 N hN hpr',
     'theorem ordTestC_complete (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)\n    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)\n    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}\n    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))\n    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]\n    (D0 : Risch.GC.K.Divisor C0)\n    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2)\n    (N : ℕ) (hN : 1 ≤ N) (hpr : ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 (N • D0) 0 φ) :\n    ordTestC R C B mc Bi mci Bs mcs δ s m N = true := by\n  exact _root_.Risch.GC.C6c.Ord.ordTestC_complete R C B mc Bi mci Bs mcs δ s m sorry hred D0 hD0 N hN hpr',
     'a stronger statement than signed off (without the gate, the reduced support is unchecked)'),
    ('exists_ordTestC with N = 1',
     '    ∃ k, ordTestC R C B mc Bi mci Bs mcs δ s m (k + 1) = true := by',
     '    ordTestC R C B mc Bi mci Bs mcs δ s m 1 = true := by',
     'a stronger, false statement (D̄ itself need not be principal)'),
    ('ordC_spec without leastness',
     '(ordC R C B mc Bi mci Bs mcs δ s m h) = true ∧\n      ∀ N, 1 ≤ N → N < ordC R C B mc Bi mci Bs mcs δ s m h → ordTestC R C B mc Bi mci Bs mcs δ s m N = false := by',
     '(ordC R C B mc Bi mci Bs mcs δ s m h) = true := by',
     'a weaker statement than signed off (ordC is the least order)'),
    ('ordTestC_sound concluding D̄ principal',
     '    ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 (N • D0) 0 φ := by',
     '    ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 D0 0 φ := by',
     'a stronger, false statement (a pass at N says N·D̄ is principal, not D̄)'),
    ('principal_baseChange reversed',
     "    (N : ℕ) (φ : FF C) (h : Risch.GC.K.PrincipalRel C (N • D) 0 φ) :\n    Risch.GC.K.PrincipalRel C' (N • E) 0 (ιF φ) := by",
     "    (N : ℕ) (φ : FF C) (h : Risch.GC.K.PrincipalRel C' (N • E) 0 (ιF φ)) :\n    Risch.GC.K.PrincipalRel C (N • D) 0 φ := by",
     "a different statement (descent from C' to C, the hard direction, not signed off)"),
    ('exists_ffRed with index 2',
     "        ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z := by",
     "        ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z ^ 2 := by",
     'a false statement (the constant-field extension is unramified: index 1)'),
    ('ordTestC body without the precision lift',
     '    (prinOfC C0 B0 mc0 Bi0 δ (liftSuppC C0 sm.1 (precNC C0 B0 Bi0 δ sm.1 mN)) mN).isSome\n  | none => false) : Bool) := rfl',
     '    (prinOfC C0 B0 mc0 Bi0 δ sm.1 mN).isSome\n  | none => false) : Bool) := rfl',
     "a different definition (the unlifted support fails the test where the lifted one passes; the draft's probes)"),
    ('ordC body without + 1',
     '  ((Nat.find (_root_.Risch.GC.C6c.Ord.exists_ordTestC R C B mc Bi mci Bs mcs δ s m h) + 1) : ℕ) := rfl',
     '  ((Nat.find (_root_.Risch.GC.C6c.Ord.exists_ordTestC R C B mc Bi mci Bs mcs δ s m h)) : ℕ) := rfl',
     'a different definition (off by one: ordC would be N − 1)'),
    # §28.27 (A), the two-pair amendment (lead, 2026-12-19)
    ('redGateC body with checkSuppK on Bi0 mci0 (the one-pair gate)',
     '    decide (mc0.one.length ≤ C0.n) && Risch.GC.K.checkSuppK (irrZp R.p) C0 B0 mc0 Bs0 mcs0 sm.1 &&\n',
     '    decide (mc0.one.length ≤ C0.n) && Risch.GC.K.checkSuppK (irrZp R.p) C0 B0 mc0 Bi0 mci0 sm.1 &&\n',
     'the old one-pair gate (it refuses honest supports whose pair at infinity is not the accepted one: y⁴ = x² + 1)'),
    ('goodInfCK body checking the finite curve',
     '  | some C0, some Bs0, some mcs0 => Risch.GC.checkMaxAt C0.atInf Bs0 mcs0\n',
     '  | some C0, some Bs0, some mcs0 => Risch.GC.checkMaxAt C0 Bs0 mcs0\n',
     'a different definition (the support pair is a basis at infinity, on C₀.atInf)'),
    ('RelMap0 body without the constants clause',
     " ∧\n    ∀ c : F, ιF (algebraMap F (FF C) c) = algebraMap F' (FF C') (ι c)) : Prop) := rfl",
     ') : Prop) := rfl',
     'a different definition (ιF need not extend ι on constants)'),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem gC_val ', 'theorem  gC_val ')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65C6cStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65c6c_statements-", dir=SCRATCH))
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
        print("Adr65C6cStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65C6cStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
