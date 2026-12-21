"""Negative control for Test/Adr65C6c5Statements.lean (run: python3 scripts/test_adr65c6c5_statements.py).

`Test/Adr65C6c5Statements.lean` restates ADR 0065 C6c-3b's S10, S11, S11c (2026-12-19), and C6c-5's S1–S6, S8′, S9–S14
and the bodies D1–D5, H5, H5b and H5c's type (2026-12-19): section `C6c3b`, namespace `C6c5` and section `C6c5Body`.

Split from `scripts/test_adr65_statements.py` and `Test/Adr65Statements.lean` by stage (the lead, 2026-12-20: that
script's 306 sequential compiles of the whole file, about an hour, were in no gate). Each piece is the old file's
header, a consecutive run of its sections and its closing line, verbatim; the rows whose `old` lies in this piece
moved here unchanged. Each statement is restated verbatim, proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons; definitions are pinned by their bodies.

Each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). The driver is the old script's (logic unchanged). Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr65c6c5_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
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
SRC = ROOT / "Test" / "Adr65C6c5Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ('C6c-3b redSuppC_pullback without the gate',
     "    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)\n    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}\n    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))\n    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]\n    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]\n    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :\n    ∃ D0 : Risch.GC.K.Divisor C0,\n      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2 ∧\n      ∀ ιF : FF C0 →+* FF (redCurveK R C), RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF →\n        ∀ (Q' : Risch.GC.K.Place (redCurveK R C)) (Q : Risch.GC.K.Place C0),\n          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →\n          redDivK R C B Bi D Q' = D0 Q := by\n  exact _root_.Risch.GC.C6c.Ord.redSuppC_pullback R S C hA s hs m hm σ hR hgate hred D hD",
     "    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)\n    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}\n    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))\n    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]\n    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]\n    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :\n    ∃ D0 : Risch.GC.K.Divisor C0,\n      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2 ∧\n      ∀ ιF : FF C0 →+* FF (redCurveK R C), RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF →\n        ∀ (Q' : Risch.GC.K.Place (redCurveK R C)) (Q : Risch.GC.K.Place C0),\n          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →\n          redDivK R C B Bi D Q' = D0 Q := by\n  exact _root_.Risch.GC.C6c.Ord.redSuppC_pullback R S C hA s hs m hm σ hR sorry hred D hD",
     'a stronger statement than signed off (without the gate, the reduced support is unchecked)'),
    ('C6c-3b hred_of_ordTestC without the test',
     '    (N : ℕ) (hN : 1 ≤ N) (hT : ordTestC R C B mc Bi mci Bs mcs δ s m N = true) :\n    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ := by\n  exact _root_.Risch.GC.C6c.Ord.hred_of_ordTestC R S C hA s hs m hm σ hR hgate D hD N hN hT',
     '    (N : ℕ) (hN : 1 ≤ N) :\n    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ := by\n  exact _root_.Risch.GC.C6c.Ord.hred_of_ordTestC R S C hA s hs m hm σ hR hgate D hD N hN sorry',
     'a stronger, false statement (N·D̄ principal for every N ≥ 1)'),
    ('C6c-3b ordC_hred without hD',
     '    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :\n    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C)\n      (ordC R C B mc Bi mci Bs mcs δ s m hgate • redDivK R C B Bi D) 0 φ := by\n  exact _root_.Risch.GC.C6c.Ord.ordC_hred R S C hA s hs m hm σ hR hgate D hD',
     '    (D : Risch.GC.K.Divisor C) :\n    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C)\n      (ordC R C B mc Bi mci Bs mcs δ s m hgate • redDivK R C B Bi D) 0 φ := by\n  exact _root_.Risch.GC.C6c.Ord.ordC_hred R S C hA s hs m hm σ hR hgate D sorry',
     "a stronger, false statement (D unrelated to the run's divisor)"),
    # ADR 0065 C6c-5 (pinned 2026-12-19): S1–S6, S8′, S9–S14, and the bodies D1–D5, H5, H5b and H5c's type
    ('C6c-5 hbase_runK only for n ≥ 3',
     'theorem hbase_runK (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)\n    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert}',
     'theorem hbase_runK (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)\n    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (h3 : 3 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}',
     'a weaker statement than signed off (an extra hypothesis: cubic and higher curves only)'),
    ('C6c-5 hbase_runQ only for n ≥ 3',
     'theorem hbase_runQ (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)\n    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert}',
     'theorem hbase_runQ (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)\n    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (h3 : 3 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}',
     'a weaker statement than signed off (an extra hypothesis: cubic and higher curves only)'),
    ('C6c-5 ordAtC_spec without h',
     "    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults) (N : ℕ)\n    (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N) :\n    1 ≤ N ∧ Risch.GC.K.checkMults s m = true ∧ degWK s m = 0 ∧\n      ∃ b : ℕ, primeTestC D' 1 ι C B mc Bi mci Bs mcs δ s m xA yA a b = true ∧\n        (haveI : Fact (D'.find b 1).p.Prime := ⟨D'.prime b 1⟩\n         ordTestC (comapF ι (D'.find b 1)) C B mc Bi mci Bs mcs δ s m N = true) := by\n  exact _root_.Risch.GC.C6c.D5.ordAtC_spec D' ι S C hA s hs xA yA a hbase m N h",
     "    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults) (N : ℕ) :\n    1 ≤ N ∧ Risch.GC.K.checkMults s m = true ∧ degWK s m = 0 ∧\n      ∃ b : ℕ, primeTestC D' 1 ι C B mc Bi mci Bs mcs δ s m xA yA a b = true ∧\n        (haveI : Fact (D'.find b 1).p.Prime := ⟨D'.prime b 1⟩\n         ordTestC (comapF ι (D'.find b 1)) C B mc Bi mci Bs mcs δ s m N = true) := by\n  exact _root_.Risch.GC.C6c.D5.ordAtC_spec D' ι S C hA s hs xA yA a hbase m N sorry",
     'a stronger, false statement (every N ≥ 1 would pass ordTestC at a gate prime)'),
    ('C6c-5 ordAtC_isSome without hone',
     "    (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) :\n    (ordAtC D' ι S C hA s hs xA yA a hbase m).isSome = true := by\n  exact _root_.Risch.GC.C6c.D5.ordAtC_isSome D' ι S C hA s hs xA yA a hbase m hBs hm hdeg hone",
     "    (hdeg : degWK s m = 0) :\n    (ordAtC D' ι S C hA s hs xA yA a hbase m).isSome = true := by\n  exact _root_.Risch.GC.C6c.D5.ordAtC_isSome D' ι S C hA s hs xA yA a hbase m hBs hm hdeg sorry",
     'a stronger, false statement (ordAtC answers none when mc.one.length > C.n)'),
    ('C6c-5 redSuppC_pullback_divBCK without the gate',
     "    (hm : Risch.GC.K.checkMults s m = true) (hgate : redGateC (comapF ι R) C B mc Bi mci Bs mcs δ s m = true)\n    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}\n    (hred : redAll (comapF ι R) C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))\n    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]\n    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]\n    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :\n    ∃ D0 : Risch.GC.K.Divisor C0,\n      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC (comapF ι R) C0.n mc0 mcs0 s m).1\n        (redSuppC (comapF ι R) C0.n mc0 mcs0 s m).2 ∧\n      ∀ ιF : FF C0 →+* FF (redCurveK R (CM.mapC ι C)),\n        RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF →\n        ∀ (Q' : Risch.GC.K.Place (redCurveK R (CM.mapC ι C))) (Q : Risch.GC.K.Place C0),\n          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →\n          redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D) Q' = D0 Q := by\n  exact _root_.Risch.GC.C6c.D5.redSuppC_pullback_divBCK hK ι R hR S C hA s hs m hm hgate hred D hD",
     "    (hm : Risch.GC.K.checkMults s m = true)\n    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}\n    (hred : redAll (comapF ι R) C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))\n    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]\n    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]\n    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]\n    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :\n    ∃ D0 : Risch.GC.K.Divisor C0,\n      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC (comapF ι R) C0.n mc0 mcs0 s m).1\n        (redSuppC (comapF ι R) C0.n mc0 mcs0 s m).2 ∧\n      ∀ ιF : FF C0 →+* FF (redCurveK R (CM.mapC ι C)),\n        RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF →\n        ∀ (Q' : Risch.GC.K.Place (redCurveK R (CM.mapC ι C))) (Q : Risch.GC.K.Place C0),\n          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →\n          redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D) Q' = D0 Q := by\n  exact _root_.Risch.GC.C6c.D5.redSuppC_pullback_divBCK hK ι R hR S C hA s hs m hm sorry hred D hD",
     'a stronger statement than signed off (without the gate the reduced support is unchecked)'),
    ("C6c-5 hred_ext' without the order test",
     "    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)\n    (hT : ordTestC (comapF ι R) C B mc Bi mci Bs mcs δ s m N = true) :\n    ∃ φ : FF (redCurveK R (CM.mapC ι C)),\n      Risch.GC.K.PrincipalRel (redCurveK R (CM.mapC ι C))\n        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ := by\n  exact _root_.Risch.GC.C6c.D5.hred_ext' hK ι S C hA s hs m hm R σ hR hgate D hD N hT",
     "    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ) :\n    ∃ φ : FF (redCurveK R (CM.mapC ι C)),\n      Risch.GC.K.PrincipalRel (redCurveK R (CM.mapC ι C))\n        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ := by\n  exact _root_.Risch.GC.C6c.D5.hred_ext' hK ι S C hA s hs m hm R σ hR hgate D hD N sorry",
     'a stronger, false statement (N·D̄ principal for every N)'),
    ('C6c-5 principal_dvd without N₀ ∣ N',
     '    {N₀ N : ℕ} (hdvd : N₀ ∣ N) (h : ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N₀ • D) 0 φ) :\n    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by\n  exact _root_.Risch.GC.C6c.D5.principal_dvd C D hdvd h',
     '    {N₀ N : ℕ} (h : ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N₀ • D) 0 φ) :\n    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by\n  exact _root_.Risch.GC.C6c.D5.principal_dvd C D sorry h',
     'a stronger, false statement (N₀ = 2, N = 1 on a 2-torsion divisor)'),
    ('C6c-5 ratBranchC1_pair without the failed support check',
     '    (Bs : OrderBasis) (mcs : MaxCert) (hf : R2.finite inp.C.atInf = some (Bs, mcs))\n    (hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = false) :\n    ratBranchC1 inp B mc Bi mci δ hA hn hl = .refused .outOfScope := by\n  exact _root_.Risch.GC.C6c.D5.ratBranchC1_pair inp B mc Bi mci δ hA hn hl m s Δ hr hdeg Bs mcs hf hcs',
     '    (Bs : OrderBasis) (mcs : MaxCert) (hf : R2.finite inp.C.atInf = some (Bs, mcs)) :\n    ratBranchC1 inp B mc Bi mci δ hA hn hl = .refused .outOfScope := by\n  exact _root_.Risch.GC.C6c.D5.ratBranchC1_pair inp B mc Bi mci δ hA hn hl m s Δ hr hdeg Bs mcs hf sorry',
     'a stronger, false statement (the rational branch would always refuse)'),
    ('C6c-5 rbFactorC1_pair with the accepted pair at the gate',
     '              (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) (OrderBasis.bc Bs)\n              (MaxCert.bc mcs) δ s (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) = true ∧',
     '              (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) (OrderBasis.bc Bi)\n              (MaxCert.bc mci) δ s (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) = true ∧',
     "a different statement (the gate on the accepted pair (Bi, mci), not the run's R2.finite C.atInf pair: §28.27)"),
    ('C6c-5 torsion_step without N₀ ∣ N',
     "    (N₀ N : ℕ) (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N₀) (hdvd : N₀ ∣ N) :\n    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by\n  exact _root_.Risch.GC.C6c.D5.torsion_step hK D' ι S C hn hl hA s hs xA yA a hbase m D hD htor N₀ N h hdvd",
     "    (N₀ N : ℕ) (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N₀) :\n    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by\n  exact _root_.Risch.GC.C6c.D5.torsion_step hK D' ι S C hn hl hA s hs xA yA a hbase m D hD htor N₀ N h sorry",
     'a stronger, false statement (N = 1 on a divisor of order 2)'),
    ('C6c-5 exists_algReal_C without SC',
     'theorem exists_algReal_C {inp : AlgInput} (hS : SC inp) :\n    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L) (_ : CharZero L),\n      Nonempty (AlgReal inp (AlgebraicClosure ℚ) L) := by\n  exact _root_.Risch.GC.C6c.D5.exists_algReal_C hS',
     'theorem exists_algReal_C {inp : AlgInput} :\n    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L) (_ : CharZero L),\n      Nonempty (AlgReal inp (AlgebraicClosure ℚ) L) := by\n  exact _root_.Risch.GC.C6c.D5.exists_algReal_C sorry',
     'a stronger, false statement (an invalid input has no realization)'),
    ('C6c-5 integrateMC1_holds without h',
     '    (h : integrateMC1 inp = .integral a) : (AlgResult2.integral a : AlgResult2 inp).Holds R := by\n  exact _root_.Risch.GC.C6c.D5.integrateMC1_holds inp Ck L R a h',
     '    : (AlgResult2.integral a : AlgResult2 inp).Holds R := by\n  exact _root_.Risch.GC.C6c.D5.integrateMC1_holds inp Ck L R a sorry',
     'a stronger, false statement (every antiderivative would hold)'),
    ('C6c-5 integrateMC1_sound only on SC inputs',
     '    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (integrateMC1 inp).Holds R := by',
     '    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (hS : SC inp) : (integrateMC1 inp).Holds R := by',
     'a weaker statement than signed off (an extra hypothesis)'),
    ('C6c-5 integrateMC1_refused without the genus condition',
     '    why.Meaning (fun inp => SC inp ∧ genusMC inp ≠ 0) inp := by',
     '    why.Meaning (fun inp => SC inp) inp := by',
     'a different, false statement (genus-0 inputs are refused by integrateMC1)'),
    ('C6c-5 piQi body x² + 2',
     'example : @_root_.Risch.GC.C6c.D5.piQi = ((CompPoly.CPolynomial.X ^ 2 + 1 : PQ)) := rfl',
     'example : @_root_.Risch.GC.C6c.D5.piQi = ((CompPoly.CPolynomial.X ^ 2 + 2 : PQ)) := rfl',
     'a different definition (ℚ(√−2) in place of ℚ(i))'),
    ('C6c-5 Qi body on (x² + 1)²',
     'example : @_root_.Risch.GC.C6c.D5.Qi = ((nfParams piQi piQi_deg) : CompPoly.Extension.ExtensionParams ℚ) := rfl',
     'example : @_root_.Risch.GC.C6c.D5.Qi = ((nfParams (piQi * piQi) sorry) : CompPoly.Extension.ExtensionParams ℚ) := rfl',
     'a different definition (a reducible modulus)'),
    ('C6c-5 Qi_irr type weakened to squarefree',
     'example : type_of% @_root_.Risch.GC.C6c.D5.Qi_irr = Fact (Irreducible Qi.poly) := rfl',
     'example : type_of% @_root_.Risch.GC.C6c.D5.Qi_irr = Fact (Squarefree Qi.poly) := rfl',
     'a weaker instance type (squarefree, not irreducible)'),
    ('C6c-5 ordAtC body answering 1 when hone fails',
     'hbase).1))\n        else none',
     'hbase).1))\n        else some 1',
     'a different definition (an unchecked order 1 off the guard)'),
    ('C6c-5 rbFactorC1 body on the accepted pair',
     '      match hf : R2.finite inp.C.atInf with\n      | none => .noOrder\n      | some (Bs, mcs) =>\n        let x := xASearch (P := P) inp.C hn hl hA\n        let q := fibFacNF (P := P) inp.C (x : ℚ)\n        if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then\n          haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1\n          let ι := embOf q (C6a.flattenNF q) hfl\n          haveI : Fact (Irreducible (CM.mapC ι CK).toPolyK) := ⟨irr_mapC_bc_of_accept P ι hA⟩\n          let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)\n          let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α\n          let a := aOfY (CM.mapC ι CK) (CM.mapB ι BK) xA yA\n          if hbase : baseCheckC (CM.mapC ι CK) (CM.mapB ι BK) (CM.mapMC ι mcK) δ xA yA a = true then\n          let Nks := ds.map fun gd =>\n            ordAtC (degOnePrimeNF (C6a.flatField (C6a.flattenNF q))) ι (C4.F P).toIrrCert CK\n              (checkAccept_runK P hA) s (suppFacts_runK hA hn hl hd i hi h2 hr hf)',
     '      match hf : (some (Bi, mci) : Option (OrderBasis × MaxCert)) with\n      | none => .noOrder\n      | some (Bs, mcs) =>\n        let x := xASearch (P := P) inp.C hn hl hA\n        let q := fibFacNF (P := P) inp.C (x : ℚ)\n        if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then\n          haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1\n          let ι := embOf q (C6a.flattenNF q) hfl\n          haveI : Fact (Irreducible (CM.mapC ι CK).toPolyK) := ⟨irr_mapC_bc_of_accept P ι hA⟩\n          let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)\n          let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α\n          let a := aOfY (CM.mapC ι CK) (CM.mapB ι BK) xA yA\n          if hbase : baseCheckC (CM.mapC ι CK) (CM.mapB ι BK) (CM.mapMC ι mcK) δ xA yA a = true then\n          let Nks := ds.map fun gd =>\n            ordAtC (degOnePrimeNF (C6a.flatField (C6a.flattenNF q))) ι (C4.F P).toIrrCert CK\n              (checkAccept_runK P hA) s (suppFacts_runK (Bs := Bs) (mcs := mcs) hA hn hl hd i hi h2 hr sorry)',
     "a different definition (ordAtC, so the gate and ordC, on the accepted pair (bc Bi, bc mci), not the run's R2.finite pair; §28.27)"),
    ('C6c-5 rbFactorC1 body reporting N = 1',
     '            if us.all Option.isSome then .ok m N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin',
     '            if us.all Option.isSome then .ok m 1 (ds.map (·.1)) (us.map (·.getD default)) else .notPrin',
     'a different definition (N dropped from the block constant: logBlocksC0 reads NOf)'),
    ('C6c-5 rbAtC1 body treating every unchecked factor as linear',
     '    else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder',
     '    else .ok 1 1 [] []',
     'a different definition (a nonlinear factor without an irreducibility certificate is skipped)'),
    ('C6c-5 rbBranchC1 body without the noOrder refusal',
     'let outs := (List.range Rs.length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)\n    if outs.any RBOut.isNoOrder then .refused .outOfScope\n    else if outs.any RBOut.isNotPrin then .notElementary',
     'let outs := (List.range Rs.length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)\n    if outs.any RBOut.isNotPrin then .notElementary',
     'a different definition (a factor without an order is read as having one)'),
    ('C6c-5 ratBranchC1 body on the accepted pair',
     '      match R2.finite inp.C.atInf with\n      | none => .refused .outOfScope\n      | some (Bs, mcs) =>\n        if hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = true then',
     '      match (some (Bi, mci) : Option (OrderBasis × MaxCert)) with\n      | none => .refused .outOfScope\n      | some (Bs, mcs) =>\n        if hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = true then',
     "a different definition (the support check, so ordAtC, on the accepted pair (Bi, mci), not the run's R2.finite pair; §28.27)"),
    ('C6c-5 ratBranchC1 body without N in the block constant',
     "                  [(pX, [(pC ((g : ℚ) / ((m : ℚ) * N)), aeltOfB inp.C.n B ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]",
     "                  [(pX, [(pC ((g : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]",
     'a different definition (the log coefficient g/m, not g/(mN): wrong by the factor N)'),
    ('C6c-5 integrateMC1 body without the genus guard',
     '          if C5c.genusC δ != 0 then\n            if C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ\n            else if C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1 inp B mc Bi mci δ hA hn hl',
     '          if true then\n            if C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ\n            else if C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1 inp B mc Bi mci δ hA hn hl',
     'a different definition (the genus-≥-1 run also at genus 0)'),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem redSuppC_pullback ', 'theorem  redSuppC_pullback ')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65C6c5Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65c6c5_statements-", dir=SCRATCH))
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
        print("Adr65C6c5Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65C6c5Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
