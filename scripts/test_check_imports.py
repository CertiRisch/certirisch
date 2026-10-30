"""Self-test of scripts/check_imports.py (run: python3 scripts/test_check_imports.py).

Builds small fixture trees under ~/scratch (CLAUDE.md rule 8) and checks the
exit status and message. One positive control (every file reached, including
through a transitive import and an `import A B` line) and three negative
controls (an orphan file, a file only mentioned in a comment, a file reached
only from another orphan), each of which must be rejected. The real
repository must pass.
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
    "Risch/B.lean": "-- leaf\n",
    "Risch/Sub/C.lean": "import Risch.B\n",
}

CASES = [
    ("clean tree passes", GOOD, 0, "import check passed (3 files"),
    ("orphan file rejected", {**GOOD, "Risch/Orphan.lean": "theorem t : True := trivial\n"},
     1, "Risch/Orphan.lean is not imported"),
    ("import in a comment does not count",
     {**GOOD, "Risch.lean": "import Risch.A\n-- import Risch.D\n", "Risch/D.lean": ""},
     1, "Risch/D.lean is not imported"),
    ("reached only from an orphan rejected",
     {**GOOD, "Risch/E.lean": "import Risch.F\n", "Risch/F.lean": ""},
     1, "Risch/F.lean is not imported"),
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
    print(f"check_imports.py self-test passed (1 positive, {len(CASES) - 1} negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
