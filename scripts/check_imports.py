"""Check that every Lean file under Risch/ is imported from Risch.lean, and that none imports all of Mathlib.

Run: python3 scripts/check_imports.py [ROOT]

Follows `import` lines transitively from ROOT/Risch.lean (default ROOT: the
repository) through modules `Risch.*` and fails, naming each file, if some
ROOT/Risch/**/*.lean is not reached. Such a file is neither built by
`lake build` nor seen by the axiom audit (CLAUDE.md, "Commands").

Also fails, naming each file, if Risch.lean or a file under ROOT/Risch/ has a
bare `import Mathlib` (the whole library). Through `import Risch` it reaches
every test, and it made `Poly` ambiguous in two of them (ADR 0062, gate
35925fd1, 2026-12-09). Import the specific Mathlib modules instead.
Also fails, naming each file, if a file under ROOT/Risch/ does not reach
Risch.Lint.DroppedHyp through its imports (the lead, 2026-12-19): that linter
(section hypotheses silently dropped from a theorem) runs only in files that
import it. Exempt: Risch/GC/K/ and Risch/GC/C5*/, which are never edited
(CLAUDE.md), so their files cannot take the import.
Self-test with negative controls: scripts/test_check_imports.py.
"""

import re
import sys
from pathlib import Path

IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(.*)$")


def imports(path):
    """Module names imported by a Lean file (`import A B` lines)."""
    mods = []
    for line in path.read_text(encoding="utf-8").splitlines():
        m = IMPORT.match(line)
        if m:
            mods.extend(m.group(1).split("--")[0].split())
    return mods


def module_path(root, mod):
    return root.joinpath(*mod.split(".")).with_suffix(".lean")


def unimported(root):
    """Files under root/Risch/ not reached from root/Risch.lean."""
    seen = set()
    stack = ["Risch"]
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = module_path(root, mod)
        if not path.is_file():
            continue
        for m in imports(path):
            if m == "Risch" or m.startswith("Risch."):
                stack.append(m)
    files = sorted((root / "Risch").rglob("*.lean"))
    return [f for f in files
            if ".".join(f.relative_to(root).with_suffix("").parts) not in seen], len(files)


LINTER = "Risch.Lint.DroppedHyp"
LINT_EXEMPT = ("Risch/GC/K/", "Risch/GC/C5")


def unlinted(root):
    """Files under root/Risch/ that do not reach LINTER through their imports (exempt dirs and the
    linter's own imports aside)."""
    files = sorted((root / "Risch").rglob("*.lean"))
    mods = {".".join(f.relative_to(root).with_suffix("").parts): f for f in files}
    memo = {}
    present = module_path(root, LINTER).is_file()

    def reaches(mod):
        if not present:  # importing a missing module by name reaches nothing
            return False
        stack, seen = [mod], set()
        while stack:
            m = stack.pop()
            if m == LINTER or memo.get(m):
                return True
            if m in seen:
                continue
            seen.add(m)
            path = module_path(root, m)
            if path.is_file():
                stack.extend(x for x in imports(path) if x.startswith("Risch."))
        return False

    # the linter's own Risch imports (its baseline) cannot import it back: exempt, and only those
    deps, stack = set(), [LINTER] if present else []
    while stack:
        m = stack.pop()
        for x in imports(module_path(root, m)) if module_path(root, m).is_file() else []:
            if x.startswith("Risch.") and x not in deps:
                deps.add(x); stack.append(x)

    out = []
    for mod, f in mods.items():
        rel = f.relative_to(root).as_posix()
        if mod == LINTER or mod in deps or rel.startswith(LINT_EXEMPT):
            continue
        memo[mod] = reaches(mod)
        if not memo[mod]:
            out.append(f)
    return sorted(out)


def bare_mathlib(root):
    """Risch.lean and the files under root/Risch/ with a bare `import Mathlib`."""
    files = [root / "Risch.lean"] + sorted((root / "Risch").rglob("*.lean"))
    return [f for f in files if f.is_file() and "Mathlib" in imports(f)]


def main(argv):
    root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent.parent
    if not (root / "Risch.lean").is_file():
        print(f"error: {root / 'Risch.lean'} not found", file=sys.stderr)
        return 1
    missing, total = unimported(root)
    if total == 0:
        print(f"error: no files under {root / 'Risch'}", file=sys.stderr)
        return 1
    for f in missing:
        print(f"error: {f.relative_to(root)} is not imported from Risch.lean",
              file=sys.stderr)
    bare = bare_mathlib(root)
    for f in bare:
        print(f"error: {f.relative_to(root)} has a bare `import Mathlib`; "
              "import the specific Mathlib modules", file=sys.stderr)
    nolint = unlinted(root)
    for f in nolint:
        print(f"error: {f.relative_to(root)} does not reach {LINTER} through its imports; "
              f"add `import {LINTER}` (or import a module that reaches it)", file=sys.stderr)
    if missing or bare or nolint:
        return 1
    print(f"import check passed ({total} files under Risch/, all imported, "
          f"none imports all of Mathlib, all reach {LINTER} but the exempt Risch/GC/K/, Risch/GC/C5*/)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
