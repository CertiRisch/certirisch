#!/usr/bin/env python3
"""No declaration in Risch/ carries `@[implemented_by]` or `@[extern]` (ADR 0052 v3, rule R2;
re-review M-1 (a); trust-base change signed off by the lead, 2026-11-21).

Why: either attribute makes the compiler run other code than the logical definition. A run's
`#guard` (rule R2's enforcement) then evaluates the replacement while `CompleteOn` is proved about
the body, and the axiom audit sees nothing (re-review M-1: `runIB`, a classical body behind
`@[implemented_by fakeImpl]`). Speed-ups go through `@[csimp]`, which needs a proof.

    python3 scripts/check_no_implemented_by.py [ROOT]

Scans every `.lean` file under ROOT/Risch (default: this checkout) with comments (`--`, nested
`/- -/`, docstrings), string literals (with `s!`-style interpolation), raw strings (`r"…"`,
`r#"…"#`) and char literals (`'"'`, `'\''`) removed, for the attribute names `implemented_by` and
`extern` inside `@[ ... ]` or `attribute [ ... ]`. Exits 1 listing each hit, 0 if none.

This is the fast pre-flight tier only, best effort: a text scan cannot see an attribute macro
(`macro "fast" : attr => `(attr| implemented_by f)`), meta code that sets the attribute, or an
interpolated string in a position without `!` (`throwError "…{…}…"`). The check of record reads
the environment after `import Risch`: scripts/check_no_implemented_by_lean.py with
Test/NoImplementedBy.lean (lead, 2026-11-21, after the ADR 0052 targeted check's cases D-F).
Run by scripts/ci_local/preflight.sh and by ci.yml's step "Trust-base self-tests" (every CI run;
lead, 2026-11-21). Self-test: scripts/test_preflight.sh (cases 10-16, and the prefilter's case 16b).
"""
import re
import sys
from pathlib import Path


# Lexing, approximately: enough of Lean's to keep a quote inside a literal from hiding code (the
# ADR 0052 targeted check's cases D and E) or exposing a string's text as code (its case G).
CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW_OPEN = re.compile(r'r(#*)"')


def _ident_char(c: str) -> bool:
    """Can `c` end an identifier (so a following `'` is a prime, a following `r` a letter)?"""
    return c.isalnum() or c in "_'!?»"


def strip(src: str) -> str:
    """Blank out comments and string, raw-string and char literals, keeping newlines (so line
    numbers survive). Strings after `!` (`s!"…"`, `m!"…"`, `f!"…"`) are interpolated: code inside
    their `{ }` stays, scanned the same way."""
    n, out = len(src), []

    def blank(i: int, j: int) -> None:
        out.append("".join("\n" if ch == "\n" else " " for ch in src[i:j]))

    def block_comment_end(i: int) -> int:
        depth, i = 1, i + 2
        while i < n and depth:
            if src.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif src.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
        return i

    def string(i: int) -> int:
        """Blank the string opening at src[i] == '"'; return the index after it."""
        interp = i > 0 and src[i - 1] == "!"
        blank(i, i + 1)
        j = i + 1
        while j < n and src[j] != '"':
            if src[j] == "\\":
                blank(j, j + 2); j += 2
            elif interp and src[j] == "{":
                blank(j, j + 1)
                j = code(j + 1, True)  # at the closing '}', or n
                blank(j, j + 1); j += 1
            else:
                blank(j, j + 1); j += 1
        blank(j, j + 1)
        return min(j + 1, n)

    def code(i: int, interp: bool) -> int:
        """Copy code from src[i]; in an interpolant, stop at its closing '}' (returned)."""
        depth = 0
        while i < n:
            c = src[i]
            prev_ident = i > 0 and _ident_char(src[i - 1])
            if src.startswith("/-", i):
                j = block_comment_end(i); blank(i, j); i = j
            elif src.startswith("--", i):
                j = src.find("\n", i)
                j = n if j < 0 else j
                blank(i, j); i = j
            elif c == '"':
                i = string(i)
            elif c == "r" and not prev_ident and (m := RAW_OPEN.match(src, i)):
                k = src.find('"' + m.group(1), m.end())
                j = n if k < 0 else k + 1 + len(m.group(1))
                blank(i, j); i = j
            elif c == "'" and not prev_ident and (m := CHAR_LIT.match(src, i)):
                blank(i, m.end()); i = m.end()
            else:
                if interp and c == "{":
                    depth += 1
                elif interp and c == "}":
                    if depth == 0:
                        return i
                    depth -= 1
                out.append(c); i += 1
        return n

    code(0, False)
    return "".join(out)


ATTR = re.compile(r"(@\[|\battribute\s*\[)([^\]]*)\]", re.S)
# The attribute names the scan flags. NAME is built from WORDS, and so is `hits`'s prefilter, so the two
# cannot drift apart (the lead, 2026-12-21).
WORDS = ("implemented_by", "extern")
NAME = re.compile(r"\b(" + "|".join(map(re.escape, WORDS)) + r")\b")


def hits(path: Path):
    raw = path.read_text(encoding="utf-8")
    # Prefilter (the lead, 2026-12-21: the character loop of `strip` was 13 s of a 24 s pre-flight; 6 of 2,545
    # files contain a word of WORDS). `strip` keeps the length and only blanks: each character of its output is
    # the input's character at the same index, a space or a newline. So every NAME match in the stripped text is
    # a literal substring of `raw`, and a file containing no word of WORDS has no hit.
    if not any(w in raw for w in WORDS):
        return
    text = strip(raw)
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
