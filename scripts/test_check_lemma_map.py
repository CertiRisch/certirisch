"""Self-test of scripts/check_lemma_map.py (run: python3 scripts/test_check_lemma_map.py).

Fixture lemma maps and a fixture axiom audit under ~/scratch (CLAUDE.md rule 8). One positive
control (qualified, relative and external names; a `todo` row naming a missing declaration is
ignored) and seven negative controls, each of which must be rejected:

1. a `proved` row naming a `Risch.` declaration that does not exist;
2. a `proved` row naming a declaration that depends on `sorryAx`;
3. a relative `.name` that resolves to nothing;
4. a relative name that resolves to a `sorryAx` declaration;
5. a `proved` row that names no `Risch.` declaration;
6. an external (Mathlib-style) name that does not exist (`#check` fails);
7. the native_decide auxiliary axiom.

The real repository must pass.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "check_lemma_map.py"

AUDIT = """'Risch.good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Ns.first' depends on axioms: [propext]
'Risch.Ns.second_spec' depends on axioms: []
'Risch.Ns.bad_spec' depends on axioms: [propext, sorryAx]
'Risch.bogus' depends on axioms: [sorryAx]
'Risch.nd' depends on axioms: [Risch.nd._native.native_decide.ax_1_1]
audited 6 declarations
"""

HEAD = "| ID | Paper | Source | Lean name | Status |\n|---|---|---|---|---|\n"

GOOD = HEAD + (
    "| A-1 | x | y | `Risch.good`; `Risch.Ns.first` (`second_spec`, `.second_spec`); via "
    "Mathlib `mul_comm`; prose `K = ℚ`, `Test/X.lean`, `todo` | `proved` |\n"
    "| A-2 | x | y | `Risch.missing` | `todo` |\n"
)

BAD = {
    "missing decl": ("| B-1 | x | y | `Risch.good`, `Risch.missing` | `proved` |\n",
                     "is not a declaration"),
    "sorryAx decl": ("| B-2 | x | y | `Risch.bogus` | `proved` |\n", "sorryAx"),
    "unresolved relative": ("| B-3 | x | y | `Risch.Ns.first`, `.nope` | `proved` |\n",
                            "does not resolve"),
    "relative to sorryAx": ("| B-4 | x | y | `Risch.Ns.first` (`bad_spec`) | `proved` |\n",
                            "sorryAx"),
    "no Risch name": ("| B-5 | x | y | Mathlib `mul_comm` | `proved` (definitions) |\n",
                      "names no Risch."),
    "external missing": ("| B-6 | x | y | `Risch.good`; `Mathlib.noSuchLemma_xyz` | `proved` |\n",
                         "#check failed"),
    "native_decide axiom": ("| B-7 | x | y | `Risch.nd` | `proved` |\n", "native_decide"),
}


def run(args):
    r = subprocess.run([sys.executable, "-I", str(SCRIPT)] + args, capture_output=True,
                       text=True)
    return r.returncode, r.stdout + r.stderr


def main():
    scratch = Path(os.path.expanduser("~/scratch"))
    scratch.mkdir(exist_ok=True)
    d = Path(tempfile.mkdtemp(prefix="test_lemma_map.", dir=scratch))
    fail = 0
    try:
        audit = d / "audit.txt"
        audit.write_text(AUDIT, encoding="utf-8")
        good = d / "good.md"
        good.write_text(GOOD, encoding="utf-8")
        code, out = run(["--map", str(good), "--audit", str(audit)])
        if code != 0:
            print("FAIL positive control rejected:\n" + out)
            fail = 1
        for name, (row, msg) in BAD.items():
            p = d / "bad.md"
            p.write_text(HEAD + row, encoding="utf-8")
            code, out = run(["--map", str(p), "--audit", str(audit)])
            if code == 0 or msg not in out:
                print(f"FAIL negative control '{name}' not rejected (or wrong message):\n{out}")
                fail = 1
        code, out = run([])
        if code != 0:
            print("FAIL the repository's lemma map does not pass:\n" + out)
            fail = 1
    finally:
        shutil.rmtree(d)
    if fail:
        sys.exit(1)
    print(f"check_lemma_map.py self-test passed (1 positive, {len(BAD)} negative controls, "
          "repository map passes)")


if __name__ == "__main__":
    main()
