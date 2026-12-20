"""Self-test of scripts/check_imports.py (run: python3 scripts/test_check_imports.py).

Builds small fixture trees under ~/scratch (CLAUDE.md rule 8) and checks the
exit status and message. One positive control (every file reached, including
through a transitive import and an `import A B` line) and three negative
controls (an orphan file, a file only mentioned in a comment, a file reached
only from another orphan), each of which must be rejected. Then the bare
`import Mathlib` rule: four negative controls (in a module, in Risch.lean, as
one name of an `import A B` line, in an orphan file) and two positive ones
(`import Mathlib.Tactic`, and `import Mathlib` in a comment). Then the linter
rule (every file reaches Risch.Lint.DroppedHyp): four negative controls (a file
that does not, the import only in a comment, the linter file deleted, a GC file
outside the exempt directories) and one positive (files under the exempt
Risch/GC/K/ and Risch/GC/C5b/). The real repository must pass.
"""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "check_imports.py"


def tree(base, files):
    for rel, text in files.items():
        p = base / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")


def run(root):
    r = subprocess.run([sys.executable, "-I", str(SCRIPT), str(root)],
                       capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


GOOD = {
    "Risch.lean": "import Risch.A\nimport Mathlib.Tactic\n",
    "Risch/A.lean": "import Risch.B Risch.Sub.C\n",
    "Risch/B.lean": "import Risch.Lint.DroppedHyp\n-- leaf\n",
    "Risch/Lint/DroppedHyp.lean": "",
    "Risch/Sub/C.lean": "import Risch.B\n",
}

CASES = [
    # the linter rule (the lead, 2026-12-19): every Risch/ file reaches Risch.Lint.DroppedHyp, the
    # never-edited Risch/GC/K/ and Risch/GC/C5*/ aside
    ("a file not reaching the linter rejected",
     {**GOOD, "Risch/B.lean": "-- leaf\n"}, 1, "Risch/B.lean does not reach Risch.Lint.DroppedHyp"),
    ("the linter's import only in a comment does not count",
     {**GOOD, "Risch/B.lean": "-- import Risch.Lint.DroppedHyp\n"}, 1, "Risch/B.lean does not reach"),
    ("the linter file deleted: every file rejected",
     {k: v for k, v in GOOD.items() if k != "Risch/Lint/DroppedHyp.lean"}, 1, "Risch/A.lean does not reach"),
    # the linter's own import (its baseline) is exempt; a file the linter does not import, beside it, is not
    ("linter-dep-exempt",
     {**GOOD, "Risch/Lint/DroppedHyp.lean": "import Risch.Lint.Base\n", "Risch/Lint/Base.lean": ""}, 0, ""),
    ("linter-sibling-not-exempt",
     {**GOOD, "Risch/Lint/Other.lean": ""}, 1, "Risch/Lint/Other.lean does not reach"),
    ("exempt Risch/GC/K/ and Risch/GC/C5b/ pass",
     {**GOOD, "Risch.lean": "import Risch.A Risch.GC.K.Key Risch.GC.C5b.Tab\n", "Risch/GC/K/Key.lean": "",
      "Risch/GC/C5b/Tab.lean": ""}, 0, "import check passed"),
    ("a GC file outside the exempt dirs rejected",
     {**GOOD, "Risch.lean": "import Risch.A Risch.GC.Round2\n", "Risch/GC/Round2.lean": ""},
     1, "Risch/GC/Round2.lean does not reach"),
    ("clean tree passes", GOOD, 0, "import check passed (4 files"),
    ("orphan file rejected", {**GOOD, "Risch/Orphan.lean": "theorem t : True := trivial\n"},
     1, "Risch/Orphan.lean is not imported"),
    ("import in a comment does not count",
     {**GOOD, "Risch.lean": "import Risch.A\n-- import Risch.D\n", "Risch/D.lean": ""},
     1, "Risch/D.lean is not imported"),
    ("reached only from an orphan rejected",
     {**GOOD, "Risch/E.lean": "import Risch.F\n", "Risch/F.lean": ""},
     1, "Risch/F.lean is not imported"),
    ("bare import Mathlib in a module rejected", {**GOOD, "Risch/B.lean": "import Mathlib\n"},
     1, "Risch/B.lean has a bare `import Mathlib`"),
    ("bare import Mathlib in Risch.lean rejected",
     {**GOOD, "Risch.lean": "import Risch.A\nimport Mathlib\n"},
     1, "Risch.lean has a bare `import Mathlib`"),
    ("bare Mathlib on an import A B line rejected",
     {**GOOD, "Risch/B.lean": "import Mathlib.Tactic Mathlib\n"},
     1, "Risch/B.lean has a bare `import Mathlib`"),
    ("bare import Mathlib in an orphan rejected",
     {**GOOD, "Risch/G.lean": "import Mathlib\n"},
     1, "Risch/G.lean has a bare `import Mathlib`"),
    ("a Mathlib submodule passes",
     {**GOOD, "Risch/B.lean": "import Mathlib.Data.Nat.Basic\nimport Risch.Lint.DroppedHyp\n"},
     0, "none imports all of Mathlib"),
    ("import Mathlib in a comment passes",
     {**GOOD, "Risch/B.lean": "-- import Mathlib\nimport Risch.Lint.DroppedHyp\n"},
     0, "none imports all of Mathlib"),
]


def main():
    scratch = Path.home() / "scratch"
    scratch.mkdir(exist_ok=True)
    base = Path(tempfile.mkdtemp(prefix="check_imports.", dir=scratch))
    fail = False
    try:
        for i, (name, files, want, msg) in enumerate(CASES):
            root = base / str(i)
            tree(root, files)
            code, out = run(root)
            ok = (code == 0) == (want == 0) and msg in out
            print(f"{'ok  ' if ok else 'FAIL'} {name} (exit {code})")
            if not ok:
                print(out)
                fail = True
        code, out = run(HERE.parent)
        print(f"{'ok  ' if code == 0 else 'FAIL'} repository passes (exit {code})")
        if code != 0:
            print(out)
            fail = True
    finally:
        shutil.rmtree(base)
    if fail:
        print("check_imports.py self-test FAILED", file=sys.stderr)
        return 1
    npos = sum(1 for c in CASES if c[2] == 0)
    print(f"check_imports.py self-test passed ({npos} positive, {len(CASES) - npos} negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
