"""Negative control for Test/Adr31RStatements.lean (run: python3 scripts/test_adr31R_statements.py).

`Test/Adr31RStatements.lean` restates the signed-off statements of ADR 0031's amendment R (draft v3,
Appendix A: RF6-RF14, RF8a) verbatim, each proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons, and pins the definitions RF1-RF5, RF2b by `rfl`
(re-review N-2). This script shows the check has teeth (CLAUDE.md rules 9, 9b, item 12): each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change)
must pass. The driver is `scripts/test_adr31_statements.py`'s; only the file and the perturbations
differ.

Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr31R_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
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
SRC = ROOT / "Test" / "Adr31RStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("RF8a with the allowlist reversed",
     "(h : rootOverLog4 (routeExpr4 pr pr2 e) = false) :",
     "(h : rootOverLog4 (routeExpr4 pr pr2 e) = true) :",
     "a different, false statement (a rootOverLog report is where G0-F answers)"),
    ("RF6 without its verdict hypothesis",
     "{b : Bool} (h : (routeExpr4 pr pr2 e).verdict = some b) :\n    routeExpr5 pr pr2 prF e = .base",
     "{b : Bool} :\n    routeExpr5 pr pr2 prF e = .base",
     "a stronger, false statement"),
    ("RF9 without the allowlist conjunct",
     "    rootOverLog4 (routeExpr4 pr pr2 e) = true ∧ (routeExpr4 pr pr2 e).verdict = none ∧",
     "    (routeExpr4 pr pr2 e).verdict = none ∧",
     "a different (weaker) statement than signed off"),
    ("RF10 reading the integrand as 0",
     "R.ev (Lvl.x 0) = X ∧ R.srcVal = e.eval S X :=",
     "R.ev (Lvl.x 0) = X ∧ R.srcVal = 0 :=",
     "a different, false statement"),
    ("RF11 negated",
     "(hdef : e.Defined S X) : (routeExpr5 pr pr2 prF e).Holds C S X :=",
     "(hdef : e.Defined S X) : ¬ (routeExpr5 pr pr2 prF e).Holds C S X :=",
     "a different, false statement"),
    ("RF14 without definedness in hmod",
     "(insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)\n    (pr pr' : Producers)",
     "(insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)\n    (pr pr' : Producers)",
     "a stronger statement than signed off"),
    ("RF9 with inp implicit",
     "(inp : G0FInput) (r : G0FResult inp) (h : routeExpr5 pr pr2 prF e = .g0f inp r)",
     "{inp : G0FInput} (r : G0FResult inp) (h : routeExpr5 pr pr2 prF e = .g0f inp r)",
     "a changed binder kind (#same_binders)"),
    ("RF4 pin: the g0f meaning without the elementary integral (the review's MF)",
     "(HasElementaryIntegral L (e.eval S X) ∧",
     "(True ∧",
     "RF4's body changed"),
    ("RF4 pin: the quantifier without reading e's value",
     "R.srcVal = e.eval S X → r.Holds R) := rfl",
     "r.Holds R) := rfl",
     "RF4's quantifier changed"),
    ("RF2b pin: the allowlist admitting undefined reports",
     "decide (o.kind = .rootOverLog) := rfl",
     "decide (o.kind = .undefined) := rfl",
     "RF2b's body changed"),
    ("RF3 pin: G0-F asked on every no-verdict answer",
     "      if rootOverLog4 r4 then\n",
     "      if r4.verdict.isNone then\n",
     "RF3's body changed"),
    ("RF5 pin: a g0f integral read as false",
     "(Routed5.g0f (e := e) inp (.integral c hc ics)).verdict = some true := rfl",
     "(Routed5.g0f (e := e) inp (.integral c hc ics)).verdict = some false := rfl",
     "RF5's body changed"),
    ("RF1 pin: zp's negative power not inverted",
     "else if 0 ≤ k then .pow r k.toNat else .inv (.pow r k.natAbs)) := rfl",
     "else if 0 ≤ k then .pow r k.toNat else .pow r k.natAbs) := rfl",
     "RF1's zp changed"),
    ("RF1 pin: the radical's numerator dropped",
     "      pure (zp (.root i) c.num)) := rfl",
     "      pure (zp (.root i) 1)) := rfl",
     "RF1's trF changed"),
    ("RF1 pin: the node key without q",
     "(match s.1.findIdx? (· == (a, q)) with",
     "(match s.1.findIdx? (·.1 == a) with",
     "RF1's nodeOf changed"),
    ("RF1 pin: toG0F without the no-node guard",
     "| some (f, (_, ns)) => if ns.isEmpty then none else some ⟨ns, f⟩",
     "| some (f, (_, ns)) => some ⟨ns, f⟩",
     "RF1's toG0F changed"),
    ("RF2 pin: a g0f constructor of another type",
     "∀ {e : Expr} (inp : G0FInput), G0FResult inp → Routed5 e := rfl",
     "∀ {e : Expr} (inp : G0FInput), G0FResult inp → Routed4 e := rfl",
     "RF2's constructor changed"),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', "theorem routeExpr5_g0f (pr", "theorem  routeExpr5_g0f (pr")]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr31RStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr31R_statements-", dir=SCRATCH))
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
        print("Adr31RStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr31RStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
