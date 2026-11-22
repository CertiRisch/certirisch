#!/usr/bin/env python3
"""Mutation check for `ElementaryTower`'s indexing: `Set.Iio` -> `Set.Iic`.

Under `Set.Iic`, step `i` may be "elementary" over a field that already
contains `gen i`, so every extension has a tower (v0.2 review). This script
concatenates `Risch/DifferentialAlgebra/Elementary.lean` and
`Test/Elementary.lean` into one file, so the tests see the definition in the
same file, and checks:

* unmutated: no errors (control: the harness does not always fail);
* mutated (every `Set.Iio` replaced by `Set.Iic`): errors (the mutant is killed).

It prints, for each declaration of the concatenation, whether it survives
the mutant. Positive controls are expected to survive (an `Iio` tower is an
`Iic` tower); the kill comes from the negative controls and the library
proofs. Exit status 0 iff the unmutated file passes and the mutant fails.

Work files go to ~/scratch/mutation-iic (CLAUDE.md rule 8).
"""
import os
import re
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, "Risch/DifferentialAlgebra/Elementary.lean")
TEST = os.path.join(ROOT, "Test/Elementary.lean")
OUT = os.path.expanduser("~/scratch/mutation-iic")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|example|structure)\b\s*([^\s:(\[{]*)")


def split(path):
    imports, body = [], []
    for line in open(path):
        (imports if line.startswith("import ") else body).append(line)
    return imports, body


def concat():
    li, lb = split(LIB)
    ti, tb = split(TEST)
    imports = []
    for line in li + ti:
        if line.strip() != "import Risch.DifferentialAlgebra.Elementary" and line not in imports:
            imports.append(line)
    return "".join(imports) + "".join(lb) + "\n" + "".join(tb)


def decls(text):
    """(start line, label) of each declaration, 1-indexed."""
    out = []
    for n, line in enumerate(text.splitlines(), 1):
        m = DECL.match(line)
        if m:
            out.append((n, f"{m.group(1)} {m.group(2)}".strip() + f" (line {n})"))
    return out


def run(name, text):
    path = os.path.join(OUT, name)
    with open(path, "w") as f:
        f.write(text)
    r = proclimit.run_lean(["lake", "env", "lean", path], cwd=ROOT)
    out = r.stdout + r.stderr
    with open(path + ".out", "w") as f:
        f.write(out)
    errs = [int(m.group(1)) for m in re.finditer(rf"{re.escape(path)}:(\d+):\d+: error", out)]
    return r.returncode, errs


def owner(ds, line):
    best = None
    for start, label in ds:
        if start <= line:
            best = label
    return best or "<header>"


def main():
    os.makedirs(OUT, exist_ok=True)
    text = concat()
    rc0, errs0 = run("Unmutated.lean", text)
    print(f"unmutated: exit {rc0}, {len(errs0)} errors")
    mutant = text.replace("Set.Iio", "Set.Iic")
    if mutant == text:
        print("FAIL: no `Set.Iio` to mutate")
        return 1
    rc1, errs1 = run("MutantIic.lean", mutant)
    print(f"mutant:    exit {rc1}, {len(errs1)} errors")
    ds = decls(mutant)
    killed = sorted({owner(ds, e) for e in errs1}, key=lambda s: int(s.rsplit("line ", 1)[1][:-1]))
    print("declarations with errors under the mutant:")
    for k in killed:
        print("  " + k)
    ok = rc0 == 0 and not errs0 and rc1 != 0 and errs1
    print("RESULT:", "PASS (mutant killed)" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
