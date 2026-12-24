"""Check that the T8 binder scan sees every module in its scope (preflight tier 0; ADR 0057 amendment D).

Run: python3 scripts/check_t8_scope.py [ROOT]

`Test/Adr57K03Binders.lean`'s binder scan checks the theorems of modules whose names start with its
scope prefixes (`Risch.G5.K`, `Risch.AlgC.M2`, `Risch.AlgC.M3`, `Risch.AlgC.M4`, and the same four under
`Risch.Algebraic.Generic` since the generic move, lead, 2026-12-24; M3 added for ADR 0060
S1+S1b, lead, 2026-12-03; M4 for ADR 0062 milestone 4, lead, 2026-12-08, before its first module), but only modules in its environment, i.e. those the
file imports, directly or transitively. A module in scope that it does not import is silently
unscanned (2026-12-02: B4/B5's 41 `RB/` modules, 152 unclassified binder theorems; lead, P1).

This check reads the prefixes from the scan's own `inScope` (so the two cannot drift apart), follows
the scan file's `import` lines transitively through `Risch.*` modules, and fails, naming each file, if
some `ROOT/Risch/**/*.lean` whose module is in scope is not reached. Text only: no build needed.
Exit 0 if every in-scope module is reached, 1 if not, 2 on a setup error (no scan file, or not
exactly the expected `isPrefixOf` scope clauses).
Self-test with negative controls: scripts/test_preflight.sh (cases t8-scope-*).
"""

import re
import sys
from pathlib import Path

SCAN = Path("Test/Adr57K03Binders.lean")
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(.*)$")
PREFIX = re.compile(r"\(`([A-Za-z0-9_.]+)\)\.isPrefixOf env\.header\.moduleNames")


def imports(path):
    mods = []
    for line in path.read_text(encoding="utf-8").splitlines():
        m = IMPORT.match(line)
        if m:
            mods.extend(m.group(1).split("--")[0].split())
    return mods


def in_scope(mod, prefixes):
    """Lean's `Name.isPrefixOf`: component-wise, so `Risch.G5.K` covers `Risch.G5.K` and
    `Risch.G5.K.X`, not `Risch.G5.Kfoo`."""
    return any(mod == p or mod.startswith(p + ".") for p in prefixes)


def main(argv):
    root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent.parent
    scan = root / SCAN
    if not scan.is_file():
        print(f"check_t8_scope: setup error: {SCAN} not found under {root}")
        return 2
    prefixes = PREFIX.findall(scan.read_text(encoding="utf-8"))
    base = ["Risch.AlgC.M2", "Risch.AlgC.M3", "Risch.AlgC.M4", "Risch.G5.K"]
    # the generic move (lead, 2026-12-24): each folder's moved part under Risch.Algebraic.Generic is in scope too
    if sorted(prefixes) != sorted(base + ["Risch.Algebraic.Generic." + b[len("Risch."):] for b in base]):
        print(f"check_t8_scope: setup error: the scan's inScope prefixes are {prefixes}, expected "
              "Risch.G5.K, Risch.AlgC.M2, Risch.AlgC.M3 and Risch.AlgC.M4, and each under Risch.Algebraic.Generic "
              "(update this check with the scan, for sign-off)")
        return 2
    seen, todo = set(), list(imports(scan))
    while todo:
        mod = todo.pop()
        if mod in seen or not mod.startswith("Risch."):
            continue
        seen.add(mod)
        p = root.joinpath(*mod.split(".")).with_suffix(".lean")
        if p.is_file():
            todo.extend(imports(p))
    missing = []
    for p in sorted((root / "Risch").rglob("*.lean")):
        mod = ".".join(p.relative_to(root).with_suffix("").parts)
        if in_scope(mod, prefixes) and mod not in seen:
            missing.append(p.relative_to(root))
    if missing:
        print(f"check_t8_scope: {len(missing)} module(s) in the binder scan's scope "
              f"({', '.join(prefixes)}) not imported by {SCAN}:")
        for m in missing:
            print(f"  {m}")
        return 1
    n = sum(1 for m in seen if in_scope(m, prefixes))
    print(f"check_t8_scope: passed ({n} in-scope modules, all imported by {SCAN})")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
