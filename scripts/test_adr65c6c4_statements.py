"""Negative control for Test/Adr65C6c4Statements.lean (run: python3 scripts/test_adr65c6c4_statements.py).

`Test/Adr65C6c4Statements.lean` restates ADR 0065 C6c-4's S1–S4, S8–S10 and the bodies they reach (2026-12-18) and
C6c-3's S1–S9 and bodies, as re-targeted to §28.27 (A)'s two-pair texts with `goodInfCK`'s body (2026-12-19): sections
`C6c4`, `C6c4Body`, `C6c3`, `C6c3Body`.

Split from `scripts/test_adr65_statements.py` and `Test/Adr65Statements.lean` by stage (the lead, 2026-12-20: that
script's 306 sequential compiles of the whole file, about an hour, were in no gate). Each piece is the old file's
header, a consecutive run of its sections and its closing line, verbatim; the rows whose `old` lies in this piece
moved here unchanged. Each statement is restated verbatim, proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons; definitions are pinned by their bodies.

Each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). The driver is the old script's (logic unchanged). Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr65c6c4_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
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
SRC = ROOT / "Test" / "Adr65C6c4Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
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
          ('whitespace only', 'theorem comapF_realizes ', 'theorem  comapF_realizes ')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65C6c4Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65c6c4_statements-", dir=SCRATCH))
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
        print("Adr65C6c4Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65C6c4Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
