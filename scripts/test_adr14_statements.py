"""Negative control for Test/Adr14Statements.lean (run: python3 scripts/test_adr14_statements.py).

`Test/Adr14Statements.lean` restates ADR 0014's signed-off statements K1–K8 (K4 without `hc`)
verbatim, each proved by the repository lemma of the same name, with `type_of%` `rfl` and
`#same_binders` comparisons.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. Added at the
lead's request (2026-11-10, ADR 0014 R3), on the pattern of `scripts/test_g0k_statements.py`.

The perturbations include weaker statements (a conclusion conjunct dropped, an extra hypothesis),
stronger ones (a hypothesis dropped), a changed conclusion, and a changed binder kind (caught by
`#same_binders` only). Docstrings are not compared. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr14_statements-XXXXXXXX/ (rule 8), removed when the run passes and
kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr14Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [('K1 without y ≠ 0', 'y ^ p.n = ev p.a) ∧ y ≠ 0 ∧', 'y ^ p.n = ev p.a) ∧', 'a weaker conclusion'), ('K2 with s implicit', 'theorem g0_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)\n    (s : G0Stored)', 'theorem g0_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)\n    {s : G0Stored}', 'a binder kind (only #same_binders catches it)'), ('K4 with hc back', '(hn : p.n = 2) (s : HypStored) (hsrc : checkSrcH (p.toHyp s) = true)', '(hn : p.n = 2) (s : HypStored) {c : HypCert} (hc : checkCurve (p.toHyp s) c = true)\n    (hsrc : checkSrcH (p.toHyp s) = true)', 'the pre-amendment, weaker statement'), ('K5′ only AnyConstants', '    HasElementaryIntegral L (e.eval S X) := by', '    HasElementaryIntegralAnyConstants L (e.eval S X) := by', 'a weaker conclusion'), ('K6 direct reversed', '(h : routeExpr pr e = .direct r) : r = integrateExpr e := by', '(h : routeExpr pr e = .direct r) : integrateExpr e = r := by', 'a different statement'), ('K8 on route g0 only', '        IsRegularTower s.T) ∨\n      (∃ (p : XYProblem) (k : SubKind) (s : G0Stored) (c : ParamCert), toXY e = some p ∧\n        p.kind = .sub k ∧ checkParamS (p.toSub k s) c = true ∧\n        checkSrcS (p.toSub k s) c = true ∧ IsRegularTower s.T))', '        IsRegularTower s.T))', 'a weaker statement (M-1: K8 covers both routes)')]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', 'theorem routeExpr_direct (pr', 'theorem  routeExpr_direct (pr')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr14Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr14_statements-", dir=SCRATCH))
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
        print("Adr14Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr14Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
