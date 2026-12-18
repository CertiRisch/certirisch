"""Negative control for Test/Adr45Statements.lean (run: python3 scripts/test_adr45_statements.py).

`Test/Adr45Statements.lean` restates ADR 0045's signed-off statements (GC-S1-S7) verbatim, each
proved by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy
below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass.
On the pattern of `scripts/test_adr43_statements.py`. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr45_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)
from statement_perturb import perturb, sorry_for  # noqa: E402  (T5: only the pins judge a perturbed statement)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr45Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ('GC-S1 without the allowlist hypothesis',
     '    (prG : ProducerGC) (e : Expr) (h : gcTrigger (routeExpr5 pr pr2 prF e) = false) :',
     '    (prG : ProducerGC) (e : Expr) :',
     'a stronger, false statement (the route acts on the trigger)'),
    ('GC-S2 on routeExpr5 without a verdict',
     '    (prG : ProducerGC) (e : Expr) {b : Bool} (h : (routeExpr5 pr pr2 prF e).verdict = some b) :',
     '    (prG : ProducerGC) (e : Expr) (h : (routeExpr5 pr pr2 prF e).verdict = none) :',
     'a false statement (conservativity only where routeExpr5 answers)'),
    ('GC-S3 with the verdict flipped',
     '    (routeExpr6 pr pr2 prF prG e).verdict = some b := by',
     '    (routeExpr6 pr pr2 prF prG e).verdict = some (!b) := by',
     'a false statement (a flip, rule 14)'),
    ('GC-S4 without gcAnswer',
     '        r = rischGC5b (fun _ => c) (inpOf p st) ∧ gcAnswer r = true := by',
     '        r = rischGC5b (fun _ => c) (inpOf p st) := by',
     'a weaker statement than signed off'),
    ('GC-S4 with the source check failing',
     '      ∃ c, prG p = some (st, c) ∧ checkSrcGC p st = true ∧ checkDegGC p st = true ∧',
     '      ∃ c, prG p = some (st, c) ∧ checkSrcGC p st = false ∧ checkDegGC p st = true ∧',
     'a false statement (the route checks the source)'),
    ("GC-S5 without Eisenstein's witness",
     'theorem irreducible_of_checkDegGC (p : XYProblem) (st : GCStored) (h : checkDegGC p st = true)',
     'theorem irreducible_of_checkDegGC (p : XYProblem) (st : GCStored)',
     'a stronger, false statement (T without a simple root)'),
    ('GC-S5 with C implicit',
     '    (hn : 1 ≤ p.n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :',
     '    (hn : 1 ≤ p.n) {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] :',
     'a binder kind (only #same_binders catches it)'),
    ('GC-S6 without the source check',
     '    (hs : checkSrcGC p st = true) (hd : checkDegGC p st = true) :',
     '    (hd : checkDegGC p st = true) :',
     'a stronger, false statement (a forged stored integrand)'),
    ('GC-S6 with the transfer reversed',
     '        (HasElementaryIntegralAnyConstants L (e.eval S X) →\n          HasElementaryIntegralAnyConstants K R.gVal) := by',
     '        (HasElementaryIntegralAnyConstants K R.gVal →\n          HasElementaryIntegralAnyConstants L (e.eval S X)) := by',
     'a different statement (the upward transfer; review M-1)'),
    ('GC-S7 without definedness',
     '    (hdef : e.Defined S X) : (routeExpr6 pr pr2 prF prG e).Holds C S X := by',
     '    : (routeExpr6 pr pr2 prF prG e).Holds C S X := by',
     'a stronger statement than signed off'),
    ('GC-S7 without the generation hypothesis',
     '    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)\n    (hdef : e.Defined S X) : (routeExpr6',
     '    (hdef : e.Defined S X) : (routeExpr6',
     'a stronger statement than signed off'),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem gc_bridge {L', 'theorem  gc_bridge {L')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr45Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr45_statements-", dir=SCRATCH))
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
        rc, out = compile_copy(work, name, perturb(src, old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr45Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr45Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
