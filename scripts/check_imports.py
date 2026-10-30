"""Check that every Lean file under Risch/ is imported from Risch.lean.

Run: python3 scripts/check_imports.py [ROOT]

Follows `import` lines transitively from ROOT/Risch.lean (default ROOT: the
repository) through modules `Risch.*` and fails, naming each file, if some
ROOT/Risch/**/*.lean is not reached. Such a file is neither built by
`lake build` nor seen by the axiom audit (CLAUDE.md, "Commands").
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
    if missing:
        return 1
    print(f"import check passed ({total} files under Risch/, all imported)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
