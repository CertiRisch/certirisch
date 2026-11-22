#!/usr/bin/env python3
"""Mutation check for the Kronecker checkers: every conjunct is needed.

`checkDerivK` and `checkRootK` (`Risch/Certificate/Kronecker.lean`) are defined as
`(…Parts …).all id`. For each conjunct `i` of each checker, this script deletes
it (`(…Parts …).eraseIdx i`), concatenates the library with
`Test/KroneckerCheckers.lean`, and compiles. It checks:

* unmutated: no errors (control: the harness does not always fail);
* each mutant: some test fails, i.e. some negative control (a forgery that only
  conjunct `i` stops, CLAUDE.md rule 9b) is now accepted. It prints the failing
  tests, named by the comment line above each.

Exit status 0 iff the unmutated file passes and every mutant is killed.
Work files go to ~/scratch/mutation-checkers (CLAUDE.md rule 8).
"""
import os
import re
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, "Risch/Certificate/Kronecker.lean")
TEST = os.path.join(ROOT, "Test/KroneckerCheckers.lean")
OUT = os.path.expanduser("~/scratch/mutation-checkers")

CHECKERS = [
    ("checkDerivK", "(checkDerivKParts T f vnum vden).all id",
     ["valid", "wellDefined", "vden ≠ 0", "identity"]),
    ("checkRootK", "(checkRootKParts T f r).all id",
     ["valid", "wellDefined", "lc R ≠ 0", "length g < length R", "B ≠ 0", "e ≠ 0",
      "id₁", "id₂", "id₃"]),
]


def split(path):
    imports, body = [], []
    for line in open(path):
        (imports if line.startswith("import ") else body).append(line)
    return imports, body


def concat(lib_text):
    li, lb = [], []
    for line in lib_text.splitlines(keepends=True):
        (li if line.startswith("import ") else lb).append(line)
    ti, tb = split(TEST)
    imports = []
    for line in li + ti:
        if line.strip() != "import Risch.Certificate.Kronecker" and line not in imports:
            imports.append(line)
    return "".join(imports) + "".join(lb) + "\n" + "".join(tb)


def run(name, text):
    path = os.path.join(OUT, name)
    with open(path, "w") as f:
        f.write(text)
    r = proclimit.run_lean(["lake", "env", "lean", path], cwd=ROOT)
    out = r.stdout + r.stderr
    with open(path + ".out", "w") as f:
        f.write(out)
    errs = sorted({int(m.group(1)) for m in re.finditer(rf"{re.escape(path)}:(\d+):\d+: error", out)})
    return r.returncode, errs


def label(lines, n):
    """The comment line above line `n` (1-indexed), naming the test."""
    for k in range(n - 1, 0, -1):
        s = lines[k - 1].strip()
        if s.startswith("-- "):
            # go up to the first line of this comment block
            while k > 1 and lines[k - 2].strip().startswith("-- "):
                k -= 1
            return lines[k - 1].strip()[3:]
        if s.startswith("/-!"):
            return s
    return "?"


def main():
    os.makedirs(OUT, exist_ok=True)
    lib = open(LIB).read()
    base = concat(lib)
    rc, errs = run("unmutated.lean", base)
    ok = rc == 0 and not errs
    print(f"unmutated: {'PASS' if ok else 'FAIL'} (errors at lines {errs})")
    if not ok:
        return 1
    killed_all = True
    for name, expr, parts in CHECKERS:
        if lib.count(expr) != 1:
            print(f"{name}: definition `{expr}` not found exactly once")
            return 1
        for i, part in enumerate(parts):
            mutated = lib.replace(expr, f"(({expr[:-len('.all id')]}).eraseIdx {i}).all id")
            text = concat(mutated)
            rc, errs = run(f"{name}_{i}.lean", text)
            lines = text.splitlines()
            if errs:
                names = "; ".join(sorted({label(lines, n) for n in errs}))
                print(f"{name} without conjunct {i} ({part}): killed by {len(errs)} test(s): {names}")
            else:
                killed_all = False
                print(f"{name} without conjunct {i} ({part}): SURVIVED (no test fails)")
    print("RESULT:", "PASS (every mutant killed)" if killed_all else "FAIL")
    return 0 if killed_all else 1


if __name__ == "__main__":
    sys.exit(main())
