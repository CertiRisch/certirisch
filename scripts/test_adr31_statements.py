"""Negative control for Test/Adr31Statements.lean (run: python3 scripts/test_adr31_statements.py).

`Test/Adr31Statements.lean` restates ADR 0031's signed-off statements proved so far (draft v3,
Appendix A) verbatim, each proved by the repository lemma of the same name, with `type_of%` `rfl`
and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b):
each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. The driver is `scripts/test_adr28_statements.py`'s; only the file and the
perturbations differ. Each later stage that adds statements to the check adds perturbations here.

Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr31_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr31Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("S1 with mul read as add",
     "    (∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a * AW.toL ev r j b) ∧",
     "    (∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a + AW.toL ev r j b) ∧",
     "a different, false statement"),
    ("S1 without hq",
     "    (hq : ∀ i < j, 1 ≤ qs i)\n    (hb : ∀ i < j,",
     "    (hb : ∀ i < j,",
     "a stronger statement than signed off (q = 0 breaks the reduction)"),
    ("S1b with the integrand read as 0",
     "    AW.toL R.ev R.r inp.nodes.length e = R.srcVal :=",
     "    AW.toL R.ev R.r inp.nodes.length e = 0 :=",
     "a different, false statement"),
    ("S1b without well-formed nodes",
     "    (hwf : (List.range inp.nodes.length).all (fun i => decide (2 ≤ qsOf inp.nodes i) &&\n      decide ((inp.nodes.getD i default).base.refs ≤ i)) = true)\n    (R : G0FRealization inp C L) :\n    (∀ i < inp.nodes.length",
     "    (R : G0FRealization inp C L) :\n    (∀ i < inp.nodes.length",
     "a stronger statement than signed off"),
    ("S2 with every factor vanishing",
     "    (R : G0FRealization inp C L) : ∃ fa ∈ c.factors, fa.evalAt R.ev R.srcVal = 0 :=",
     "    (R : G0FRealization inp C L) : ∀ fa ∈ c.factors, fa.evalAt R.ev R.srcVal = 0 :=",
     "a stronger, false statement (two branch classes)"),
    ("S3 negated",
     "    Irreducible ((fa.F.zipIdx.map fun p => Polynomial.C (toR0 p.1) *",
     "    ¬ Irreducible ((fa.F.zipIdx.map fun p => Polynomial.C (toR0 p.1) *",
     "a different, false statement"),
    ("S4 without the root hypothesis",
     "    (R : G0FRealization inp C L) (w : L) (hw : fa.evalAt R.ev w = 0) :\n    ∃! ρ",
     "    (R : G0FRealization inp C L) (w : L) :\n    ∃! ρ",
     "a stronger, false statement (w need not be a root)"),
    ("S4 with existence only",
     "    ∃! ρ : Lvl 0 →+* L, ρ fa.X = R.ev (Lvl.x 0) ∧ ρ fa.W = w :=",
     "    ∃ ρ : Lvl 0 →+* L, ρ fa.X = R.ev (Lvl.x 0) ∧ ρ fa.W = w :=",
     "a different (weaker) statement than signed off"),
    ("S5 negated",
     "    (R : G0FRealization inp C L) : (runG0F prod inp).Holds R :=",
     "    (R : G0FRealization inp C L) : ¬ (runG0F prod inp).Holds R :=",
     "a different, false statement"),
    ("S6 about another function",
     "    HasElementaryIntegral L R.srcVal :=",
     "    HasElementaryIntegral L (R.srcVal + 1) :=",
     "a different statement than signed off"),
    ("S8 without the coordinate map's existence (re-review N-4)",
     "      (∃ ρ : Lvl 0 →+* L, ρ (Lvl.x 0) = p.1.coordAt R.ev R.srcVal) ∧\n",
     "",
     "a different (weaker) statement than signed off"),
    ("S8 reading 0",
     "        R.srcVal = certVal C ρ p.2.1 :=\n  by apply _root_.Risch.G0F.holds_reads",
     "        0 = certVal C ρ p.2.1 :=\n  by apply _root_.Risch.G0F.holds_reads",
     "a different, false statement"),
    ("S9 without the producer conjunct",
     "    prod inp = some c ∧ ratIntegrals c.factors = some ics :=",
     "    ratIntegrals c.factors = some ics :=",
     "a different (weaker) statement than signed off"),
    ("S7 without the producer hypothesis",
     "    (hp : prod inp = some c) (hc : checkG0F inp c = true) :\n    ∃ ics, runG0F prod inp",
     "    (hc : checkG0F inp c = true) :\n    ∃ ics, runG0F prod inp",
     "a stronger, false statement (the producer may return another certificate)"),
    ("S7 with c implicit",
     "theorem runG0F_total (prod : G0FInput → Option G0FCert) (inp : G0FInput) (c : G0FCert)",
     "theorem runG0F_total (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}",
     "a changed binder kind (#same_binders)"),
    ("S10 without the checked certificate",
     "theorem exists_g0fRealization {inp : G0FInput} {c : G0FCert} (hc : checkG0F inp c = true)\n    (C : Type u)",
     "theorem exists_g0fRealization {inp : G0FInput} {c : G0FCert}\n    (C : Type u)",
     "a stronger, false statement (a node (x, 0) has no realization: r^0 = 1 ≠ x)"),
    ("S10 without characteristic 0",
     "    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :\n    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),\n      Nonempty (G0FRealization inp C L)",
     "    (C : Type u) [Field C] [IsAlgClosed C] :\n    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),\n      Nonempty (G0FRealization inp C L)",
     "a stronger, false statement (in characteristic p, (x^p)′ = 0 with x^p not in C)"),
    ("S2 with c explicit",
     "theorem annihilated {inp : G0FInput} {c : G0FCert} (hc",
     "theorem annihilated {inp : G0FInput} (c : G0FCert) (hc",
     "a changed binder kind (#same_binders)"),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', "theorem annihilated {inp", "theorem  annihilated {inp")]



def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr31Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr31_statements-", dir=SCRATCH))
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
    # C4neg (ADR 0031 v3, re-review N-2): C4's implication for the forgery icN, appended to the
    # controls file, must not compile (it is false, by C1 and C2)
    ctl = (ROOT / "Test" / "G0FControls.lean").read_text(encoding="utf-8")
    neg = (ROOT / "scripts" / "g0f" / "C4neg.lean").read_text(encoding="utf-8")
    rc, out = compile_copy(work, "C4neg", ctl + "\n" + neg)
    if rc == 0 and "error" not in out:
        fails.append("C4neg: the forged implication compiled")
    elif "unsolved goals" not in out:
        fails.append(f"C4neg: failed for another reason than its proof (vacuous control): {out[:300]}")
    if fails:
        print("Adr31Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr31Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; C4neg refused)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
