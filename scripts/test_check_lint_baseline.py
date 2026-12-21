"""Self-test of scripts/check_lint_baseline.py (run: python3 scripts/test_check_lint_baseline.py).

Fixture git repositories under ~/scratch (CLAUDE.md rule 8), each with a base commit and a working
tree. Positive: the baseline shrinks; unchanged; introduced with the linter (the base has neither).
Negative controls, each must be rejected: a new theorem; a new hypothesis on a listed theorem; an
entry line that does not parse; the baseline deleted at the base while the linter exists there and
re-added; the working tree's baseline missing. The real repository must pass against HEAD.
"""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "check_lint_baseline.py"
B = "Risch/Lint/DroppedHypBaseline.lean"
L = "Risch/Lint/DroppedHyp.lean"


def text(entries):
    return "def droppedHypBaseline : List (Lean.Name × List Lean.Name) := [\n" + \
        "".join(f"  {e},\n" for e in entries) + "]\n"


BASE = text(["(`Risch.A.t1, [`h])", "(`Risch.A.t2, [`hR, `hs])", "(`Risch.B.t3', [`hσ])"])


def repo(base_files, head_files):
    d = Path(tempfile.mkdtemp(prefix="lintbase.", dir=Path.home() / "scratch"))
    g = lambda *a: subprocess.run(["git", "-C", str(d), *a], check=True, capture_output=True)
    g("init", "-q")
    for rel, t in base_files.items():
        (d / rel).parent.mkdir(parents=True, exist_ok=True)
        (d / rel).write_text(t, encoding="utf-8")
    g("add", "-A")
    g("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "--allow-empty", "-m", "base")
    for rel, t in head_files.items():
        p = d / rel
        if t is None:
            p.unlink(missing_ok=True)
        else:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(t, encoding="utf-8")
    return d


def run(d, *extra):
    r = subprocess.run([sys.executable, "-I", str(SCRIPT), "--root", str(d), "--base", "HEAD", *extra],
                       capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


CASES = [
    ("shrinks: passes", {B: BASE, L: ""},
     {B: text(["(`Risch.A.t1, [`h])", "(`Risch.A.t2, [`hR])"])}, 0, "only shrinks: 2 pairs, 4 at"),
    ("unchanged: passes", {B: BASE, L: ""}, {}, 0, "only shrinks: 4 pairs, 4 at"),
    ("introduced with the linter: passes", {}, {B: BASE, L: ""}, 0, "introduced: 4"),
    ("a new theorem: rejected", {B: BASE, L: ""},
     {B: BASE.replace("]\n", "  (`Risch.C.t4, [`h]),\n]\n")}, 1, "new entry (Risch.C.t4, h)"),
    ("a new hypothesis on a listed theorem: rejected", {B: BASE, L: ""},
     {B: BASE.replace("[`h])", "[`h, `hx])")}, 1, "new entry (Risch.A.t1, hx)"),
    ("an entry that does not parse: rejected", {B: BASE, L: ""},
     {B: BASE.replace("(`Risch.A.t1, [`h])", "(`Risch.A.t1, `h)")}, 1, "does not parse"),
    ("deleted at the base while the linter exists, re-added larger: rejected", {L: ""},
     {B: text(["(`Risch.A.t1, [`h])"])}, 1, "is missing at"),
    ("the working tree's baseline missing: rejected", {B: BASE, L: ""}, {B: None}, 1, "is missing"),
]


def main():
    fails = 0
    for name, base, head, want, pat in CASES:
        d = repo(base, head)
        try:
            rc, out = run(d)
        finally:
            shutil.rmtree(d, ignore_errors=True)
        if rc == want and pat in out:
            print(f"ok   {name} (exit {rc})")
        else:
            print(f"FAIL {name}: exit {rc}, wanted {want} with {pat!r}\n{out}")
            fails += 1
    # the repository against HEAD (the CI container may have no origin/main)
    r = subprocess.run([sys.executable, "-I", str(SCRIPT), "--base", "HEAD"], capture_output=True, text=True)
    if r.returncode == 0:
        print(f"ok   repository passes ({r.stdout.strip()})")
    else:
        print(f"FAIL repository: exit {r.returncode}\n{r.stdout}{r.stderr}")
        fails += 1
    if fails:
        print(f"check_lint_baseline.py self-test FAILED ({fails})")
        return 1
    print(f"check_lint_baseline.py self-test passed (3 positive, 5 negative controls, the repository)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
