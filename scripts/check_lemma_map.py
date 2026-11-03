"""Check that every lemma-map row marked `proved` names real, audited declarations.

Run: python3 scripts/check_lemma_map.py [--map PATH] [--audit FILE] [--no-external]

A row of `notes/lemma-map.md` whose status cell starts with `` `proved` `` passes when:

1. its Lean-name cell names at least one `Risch.` declaration;
2. every backticked name in that cell exists:
   - a qualified `Risch.…` name must appear in the axiom audit (so it is defined in a
     `Risch.*` module imported by `Risch.lean`) with only the allowed axioms
     (`propext`, `Classical.choice`, `Quot.sound`);
   - a relative name (`.of_dvd`, `toRatFunc_zero`) must resolve, against the namespaces of the
     `Risch.` names before it in the same cell, to an audited declaration with allowed axioms;
   - any other dotted or underscored name (a Mathlib or CompPoly name, or a relative name that
     does not resolve in the audit) must pass `#check` in a generated file importing `Risch`
     (skipped with `--no-external`).

Backticked text that is not a name (contains spaces, `/`, or operators, or is a plain word
with neither `.` nor `_`, such as `K` or `todo`) is ignored. Planned names in a `proved`
row must not be backticked as names; write them in prose or mark the row otherwise.

`--audit FILE` reads saved output of `lake env lean Test/Axioms.lean` (the format
`scripts/check_axioms.sh` parses); without it the script runs that file. The self-test is
`scripts/test_check_lemma_map.py`.
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAME_RE = re.compile(r"^\.?[^\W\d][^\s`/(){}\[\],:=<>+*−·∣≠∈≤≥→↔∑∏|;\"\\]*$")


def load_audit(path):
    if path is None:
        r = subprocess.run(["lake", "env", "lean", "Test/Axioms.lean"], cwd=ROOT,
                           capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit("error: Test/Axioms.lean failed:\n" + r.stdout + r.stderr)
        text = r.stdout
    else:
        text = Path(path).read_text(encoding="utf-8")
    decls = {}
    for line in text.splitlines():
        m = re.match(r"^'(.*)' depends on axioms: \[(.*)\]$", line.strip())
        if m:
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            decls[m.group(1)] = axs
    if not decls:
        sys.exit("error: no declarations in the axiom audit output")
    return decls


def is_name(tok):
    return bool(NAME_RE.match(tok)) and ("." in tok or "_" in tok)


def namespaces(qualified):
    parts = qualified.split(".")
    return [".".join(parts[:i]) for i in range(len(parts) - 1, 0, -1)]


def rows(path):
    for i, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        if not line.startswith("| "):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or not cells[-1].startswith("`proved`"):
            continue
        yield i, cells[0], cells[-2]


def external_check(names):
    """Return the subset of `names` that fail `#check` (one generated file)."""
    if not names:
        return set()
    scratch = Path(os.path.expanduser("~/scratch"))
    scratch.mkdir(exist_ok=True)
    d = Path(tempfile.mkdtemp(prefix="lemma_map.", dir=scratch))
    f = d / "Check.lean"
    names = sorted(names)
    lines = ["import Risch", ""] + [f"#check @{n}" for n in names]
    f.write_text("\n".join(lines) + "\n", encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True,
                       text=True)
    out = r.stdout + r.stderr
    bad = set()
    for m in re.finditer(r":(\d+):\d+: error", out):
        ln = int(m.group(1))
        if 3 <= ln < 3 + len(names):
            bad.add(names[ln - 3])
    if r.returncode != 0 and not bad:
        sys.exit("error: external #check file failed to run:\n" + out)
    for p in d.iterdir():
        p.unlink()
    d.rmdir()
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--map", default=str(ROOT / "notes" / "lemma-map.md"))
    ap.add_argument("--audit", default=None)
    ap.add_argument("--no-external", action="store_true")
    a = ap.parse_args()
    decls = load_audit(a.audit)
    errors = []
    external = {}  # name -> list of (line, id)
    nrows = 0
    for ln, rid, cell in rows(a.map):
        nrows += 1
        context = []
        named = False
        for tok in re.findall(r"`([^`]+)`", cell):
            tok = tok.strip()
            if not is_name(tok):
                continue
            if tok.startswith("Risch."):
                if tok not in decls:
                    errors.append(f"line {ln} ({rid}): `{tok}` is not a declaration in Risch/")
                    continue
                bad = decls[tok] - ALLOWED
                if bad:
                    errors.append(f"line {ln} ({rid}): `{tok}` depends on {sorted(bad)}")
                    continue
                context.append(tok)
                named = True
                continue
            cands = []
            for q in context:
                for ns in namespaces(q):
                    cands.append(ns + ("" if tok.startswith(".") else ".") + tok)
            hit = next((c for c in cands if c in decls), None)
            if hit is not None:
                bad = decls[hit] - ALLOWED
                if bad:
                    errors.append(f"line {ln} ({rid}): `{tok}` (`{hit}`) depends on {sorted(bad)}")
                continue
            if tok.startswith("."):
                errors.append(f"line {ln} ({rid}): `{tok}` does not resolve against "
                              f"{context or 'any preceding Risch. name'}")
                continue
            external.setdefault(tok, []).append((ln, rid))
        if not named:
            errors.append(f"line {ln} ({rid}): a `proved` row names no Risch. declaration")
    if not a.no_external:
        for tok in sorted(external_check(set(external))):
            for ln, rid in external[tok]:
                errors.append(f"line {ln} ({rid}): `{tok}` does not exist (#check failed)")
    for e in errors:
        print("error: " + e, file=sys.stderr)
    if errors:
        sys.exit(1)
    print(f"lemma-map check passed ({nrows} proved rows, {len(external)} external names"
          f"{' not checked' if a.no_external else ' checked'})")


if __name__ == "__main__":
    main()
