#!/usr/bin/env python3
"""No declaration in Risch/ carries `@[implemented_by]` or `@[extern]` (ADR 0052 v3, rule R2;
re-review M-1 (a); trust-base change signed off by the lead, 2026-11-21).

Why: either attribute makes the compiler run other code than the logical definition. A run's
`#guard` (rule R2's enforcement) then evaluates the replacement while `CompleteOn` is proved about
the body, and the axiom audit sees nothing (re-review M-1: `runIB`, a classical body behind
`@[implemented_by fakeImpl]`). Speed-ups go through `@[csimp]`, which needs a proof.

    python3 scripts/check_no_implemented_by.py [ROOT]

Scans every `.lean` file under ROOT/Risch (default: this checkout) with comments (`--`, nested
`/- -/`, docstrings) and string literals removed, for the attribute names `implemented_by` and
`extern` inside `@[ ... ]` or `attribute [ ... ]`. Exits 1 listing each hit, 0 if none.
Run by scripts/ci_local/preflight.sh and by ci.yml's step "Trust-base self-tests" (every CI run;
lead, 2026-11-21). Self-test: scripts/test_preflight.sh (cases 10-12).
"""
import re
import sys
from pathlib import Path


def strip(src: str) -> str:
    """Blank out comments and string/char literals, keeping newlines (line numbers survive)."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        c = src[i]
        if depth:
            if src.startswith("/-", i):
                depth += 1; out.append("  "); i += 2
            elif src.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif src.startswith("/-", i):
            depth = 1; out.append("  "); i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            out.append("".join("\n" if ch == "\n" else " " for ch in src[i:j])); i = j
        else:
            out.append(c); i += 1
    return "".join(out)


ATTR = re.compile(r"(@\[|\battribute\s*\[)([^\]]*)\]", re.S)
NAME = re.compile(r"\b(implemented_by|extern)\b")


def hits(path: Path):
    text = strip(path.read_text(encoding="utf-8"))
    for m in ATTR.finditer(text):
        for k in NAME.finditer(m.group(2)):
            line = text.count("\n", 0, m.start(2) + k.start()) + 1
            yield line, k.group(1)


def main() -> int:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
    if len(sys.argv) > 2 or not (root / "Risch").is_dir():
        print(f"usage: {sys.argv[0]} [ROOT]  (ROOT/Risch must exist)", file=sys.stderr)
        return 2
    bad = [(p, ln, a) for p in sorted((root / "Risch").rglob("*.lean")) for ln, a in hits(p)]
    for p, ln, a in bad:
        print(f"error: {p.relative_to(root)}:{ln}: @[{a}] (rule R2: no implemented_by/extern in Risch/)")
    if bad:
        return 1
    print("no implemented_by/extern in Risch/")
    return 0


if __name__ == "__main__":
    sys.exit(main())
