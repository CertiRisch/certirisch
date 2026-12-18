"""Negative control for Test/Adr28RStatements.lean (run: python3 scripts/test_adr28R_statements.py).

`Test/Adr28RStatements.lean` restates ADR 0028 amendment R's signed-off statements RR5-RR14 (draft
v2, Appendix A) verbatim, each proved by the repository lemma of the same name, with `type_of%`
`rfl` and `#same_binders` comparisons, and pins the definitions RR3/RR4 by three `rfl` examples
(review L-2). This script shows the check has teeth (CLAUDE.md rules 9, 9b), on the pattern of
`scripts/test_adr28_statements.py` (same driver):

1. Each perturbed copy of the check below must **fail** to compile, and the unmodified copy (and
   a whitespace-only change) must pass. The perturbations include weaker statements (a
   conclusion conjunct dropped), stronger ones (a hypothesis dropped), different false ones (a
   changed verdict), a changed binder kind (caught by `#same_binders` only), and a changed pin.
2. Review L-2's C5/C6 mutate the **definition** `Routed4.Holds` (RR3's `g0x` or `base` case
   replaced by `True`: an answer that holds vacuously). The repository is not touched: a copy of
   `Risch/Route/Run4.lean` (on its own imports, not `Risch`) with the mutated body, followed by
   the check's pin section verbatim, must **fail with an error inside the pin section** (the
   mutation also breaks RR9-RR11's proofs; those errors alone would not show the pins have
   teeth); the same copy unmutated must pass.
   Likewise the binder-kind perturbation must fail at `#same_binders` ("binders differ"), not
   elsewhere.

Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr28R_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
"""

import os
import re
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)
from statement_perturb import perturb, sorry_for  # noqa: E402  (T5: only the pins judge a perturbed statement)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr28RStatements.lean"
RUN4 = ROOT / "Risch" / "Route" / "Run4.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))
PINS = "/-! ## Review L-2: RR3 and RR4 pinned by `rfl` -/"

# (name, old, new, why it must fail): perturbations of the check file
PERTURB = [
    ("RR5 with none for some b",
     "theorem routeExpr4_base_of_verdict (pr : Producers) (pr2 : Producers2) (e : Expr) {b : Bool}\n"
     "    (h : (routeExpr3 pr pr2 e).verdict = some b) :",
     "theorem routeExpr4_base_of_verdict (pr : Producers) (pr2 : Producers2) (e : Expr) {b : Bool}\n"
     "    (h : (routeExpr3 pr pr2 e).verdict = none) :",
     "a different, false statement (runG0X may answer where routeExpr3 has none)"),
    ("RR5 with b explicit",
     "(e : Expr) {b : Bool}\n    (h : (routeExpr3 pr pr2 e).verdict = some b) :",
     "(e : Expr) (b : Bool)\n    (h : (routeExpr3 pr pr2 e).verdict = some b) :",
     "a changed binder kind (#same_binders)", "binders differ"),
    ("RR6 without its hypothesis",
     "(e : Expr) (b : Bool)\n    (h : (routeExpr3 pr pr2 e).verdict = some b) : (routeExpr4 pr pr2 e).verdict = some b :=",
     "(e : Expr) (b : Bool)\n    : (routeExpr4 pr pr2 e).verdict = some b :=",
     "a stronger, false statement"),
    ("RR7 without runG0X's refusal",
     "(h : (routeExpr3 pr pr2 e).verdict = none) {msg : String} (hr : runG0X e = .refused msg) :",
     "(h : (routeExpr3 pr pr2 e).verdict = none) {msg : String} :",
     "a stronger, false statement (runG0X may answer)"),
    ("RR8 without 'never a refusal'",
     "    (routeExpr3 pr pr2 e).verdict = none ∧ r = runG0X e ∧ ∀ msg, r ≠ .refused msg := by",
     "    (routeExpr3 pr pr2 e).verdict = none ∧ r = runG0X e := by",
     "a weaker statement than signed off (review question 2: a vacuous g0x answer)"),
    ("RR8 without the provenance r = runG0X e",
     "    (routeExpr3 pr pr2 e).verdict = none ∧ r = runG0X e ∧ ∀ msg, r ≠ .refused msg := by",
     "    (routeExpr3 pr pr2 e).verdict = none ∧ ∀ msg, r ≠ .refused msg := by",
     "a weaker statement than signed off (rule 9c)"),
    ("RR9 without hgen",
     "    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)\n"
     "    (hdef : e.Defined S X) : (routeExpr4 pr pr2 e).Holds C S X :=",
     "    (hdef : e.Defined S X) : (routeExpr4 pr pr2 e).Holds C S X :=",
     "a stronger, false statement (X-S7 needs hgen)"),
    ("RR10 concluding from a false verdict",
     "(h : (routeExpr4 pr pr2 e).verdict = some true) :",
     "(h : (routeExpr4 pr pr2 e).verdict = some false) :",
     "a different, false statement"),
    ("RR11 without Holds",
     "    (h : r.verdict = some false) (hH : r.Holds C S X) :",
     "    (h : r.verdict = some false) :",
     "a stronger, false statement (an arbitrary Routed4 value)"),
    ("RR12 without X' = 1 in the model",
     "      (S : ExpLog L) (X : L), X′ = 1 ∧",
     "      (S : ExpLog L) (X : L),",
     "a stronger statement than signed off (a model with a wrong x)"),
    ("RR13 without toXYk",
     "    toXY e = none ∧ toXYk e = none := by",
     "    toXY e = none := by",
     "a weaker statement than signed off"),
    ("RR14 without the G0X hypothesis",
     "theorem routeExpr4_producers {e : Expr} {P : G0XProblem} (h : toG0X e = some P)\n",
     "theorem routeExpr4_producers {e : Expr} {P : G0XProblem}\n",
     "a stronger, false statement (producers decide routeExpr3's verdict elsewhere)"),
    ("the g0x pin with True",
     "    (Routed4.g0x r).Holds C S X = r.Holds C S X := rfl",
     "    (Routed4.g0x r).Holds C S X = True := rfl",
     "a false pin"),
    # amendment R2 (2026-11-16): rows in the established pattern
    ("RR15 without the kind",
     "    ∃ w o h, routeExpr3 pr pr2 e = .base (.base (.direct (.report w o h))) ∧\n      o.kind = .rootOverLog := by\n  apply _root_.Risch.Route.routeExpr4_g0x_trigger",
     "    ∃ w o h, routeExpr3 pr pr2 e = .base (.base (.direct (.report w o h))) := by\n  apply _root_.Risch.Route.routeExpr4_g0x_trigger",
     "a weaker statement than signed off (the allowlist's kind dropped)"),
    ("RR15 with undefined for rootOverLog",
     "      o.kind = .rootOverLog := by\n  apply _root_.Risch.Route.routeExpr4_g0x_trigger",
     "      o.kind = .undefined := by\n  apply _root_.Risch.Route.routeExpr4_g0x_trigger",
     "a false statement"),
    ("RR16 without its hypothesis",
     "    (h : g0xTrigger (routeExpr3 pr pr2 e) = false) :\n    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by\n  apply _root_.Risch.Route.routeExpr4_base_of_not_trigger",
     "    :\n    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by\n  apply _root_.Risch.Route.routeExpr4_base_of_not_trigger",
     "a stronger, false statement"),
    ("RR17 without hk",
     "    (hk : o.kind = .undefined) :\n    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by\n  apply _root_.Risch.Route.routeExpr4_base_of_undefined",
     "    :\n    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by\n  apply _root_.Risch.Route.routeExpr4_base_of_undefined",
     "a stronger, false statement (a rootOverLog report may be replaced)"),
    ("the trigger pin with true",
     "(.base (.direct (.report w o h)))) = (o.kind == .rootOverLog) := rfl",
     "(.base (.direct (.report w o h)))) = true := rfl",
     "a false pin (the allowlist dropped)"),
    ("the run pin without the trigger",
     "      if g0xTrigger (routeExpr3 pr pr2 e) then\n        (match",
     "      if (routeExpr3 pr pr2 e).verdict.isNone then\n        (match",
     "a false pin (amendment R's RR2)"),
    ("the verdict pin with none",
     "(Routed4.base r).verdict = r.verdict := rfl",
     "(Routed4.base r).verdict = none := rfl",
     "a false pin"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem routeExpr4_sound (pr", "theorem  routeExpr4_sound (pr")]

# (name, old, new): review L-2's C5/C6, mutations of the definition RR3 in a copy of Run4.lean
DEFMUT = [
    ("C5: RR3's g0x case True", "  | .g0x r => r.Holds C S X\n", "  | .g0x r => True\n"),
    ("C6: RR3's base case True", "  | .base r => r.Holds C S X\n", "  | .base r => True\n"),
    # amendment R2: the allowlist dropped in the definition; the pins must catch it
    ("R2: allowlist dropped", "  | .base (.base (.direct (.report _ o _))) => o.kind == .rootOverLog\n",
     "  | .base (.base (.direct (.report _ o _))) => true\n"),
    ("R2: trigger back to no verdict", "  if g0xTrigger (routeExpr3 pr pr2 e) then\n",
     "  if (routeExpr3 pr pr2 e).verdict.isNone then\n"),
]


def compile_copy(work, name, text, fname="Adr28RStatements.lean"):
    d = work / name.replace(" ", "_").replace("/", "_").replace(":", "").replace("'", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / fname
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr28R_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    run4 = RUN4.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        text = src if old is None else src.replace(old, new)
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, old, new, why, *expect in PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        rc, out = compile_copy(work, name, perturb(src, old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
        elif expect and expect[0] not in out:
            fails.append(f"{name}: failed, but not with {expect[0]!r} ({why})")
    # C5/C6: the check's pin section, verbatim, after a copy of Run4.lean
    if src.count(PINS) != 1:
        fails.append("pin section not found in the check")
    else:
        pins = "\n" + src[src.index(PINS):]
        first = run4.count("\n") + 2  # the first line of the pin section in the copy
        rc, out = compile_copy(work, "defs unmutated", run4 + pins, "Run4Pins.lean")
        if rc != 0 or "error" in out:
            fails.append(f"defs unmutated: expected to compile, got rc={rc}: {out[:300]}")
        for name, old, new in DEFMUT:
            if run4.count(old) != 1:
                fails.append(f"{name}: pattern occurs {run4.count(old)} times in Run4.lean")
                continue
            rc, out = compile_copy(work, name, run4.replace(old, new) + pins, "Run4Pins.lean")
            lines = [int(m.group(1)) for m in re.finditer(r"Run4Pins\.lean:(\d+):\d+: error", out)]
            if not any(n >= first for n in lines):
                fails.append(f"{name}: no error in the pin section (error lines {lines}, pins "
                             f"from line {first})")
    if fails:
        print("Adr28RStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr28RStatements negative control passed ({len(HONEST) + 1} positive, "
          f"{len(PERTURB) + len(DEFMUT)} negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
