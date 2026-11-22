"""Lean 4 identifier syntax for the checker scripts (lead, 2026-11-22: accept Lean's full identifier
syntax in every checker that reads Lean names; ADR 0053's `inTanClass?_iff` and `ratOf?_spec` were
skipped by `[\\w.']` and by check_failure_sites.py's IDENT).

The character classes are the pinned toolchain's (Lean v4.35.0, `Init/Meta/Defs.lean`):

* `isIdFirst c  = c.isAlpha (ASCII) || c = '_' || isLetterLike c`
* `isIdRest c   = c.isAlphanum (ASCII) || c = '_' || c = '\\'' || c = '!' || c = '?'
                  || isLetterLike c || isSubScriptAlnum c`
* `isLetterLike`: Greek α-ω except λ, Α-Ω except Π and Σ, Coptic U+03CA-03FB, Greek Extended
  U+1F00-1FFE, Letterlike Symbols U+2100-214F, mathematical letters U+1D49C-1D59F, Latin-1
  letters U+00C0-00FF except × and ÷, Latin Extended-A U+0100-017F;
* `isSubScriptAlnum`: U+2080-2089, U+2090-209C, U+1D62-1D6A, U+2C7C;

and an atomic component is either `idFirst idRest*` or an escaped `«…»` (any text without `»`).
A name is atomic components separated by `.`. Self-test: scripts/test_lean_ident.py.
"""
import re

LETTER = ("A-Za-z_"
          "α-κμ-ω"                    # α-ω except λ (U+03BB)
          "Α-ΟΡ-΢Τ-Ω"       # Α-Ω except Π (U+03A0), Σ (U+03A3)
          "ϊ-ϻ"                                 # Coptic
          "ἀ-῾"                                 # Greek Extended
          "℀-⅏"                                 # Letterlike Symbols
          "\U0001d49c-\U0001d59f"                         # script, double-struck, fraktur
          "À-ÖØ-öø-ÿ"       # Latin-1 letters except × ÷
          "Ā-ſ")                                # Latin Extended-A
SUBSCRIPT = "₀-₉ₐ-ₜᵢ-ᵪⱼ"
REST = LETTER + "0-9'!?" + SUBSCRIPT

ATOM = rf"(?:«[^»]+»|[{LETTER}][{REST}]*)"
# a Lean name; no capturing groups, so it can sit inside other patterns used with re.findall
NAME = rf"{ATOM}(?:\.{ATOM})*"
# the end of an identifier: the next character cannot continue it (use instead of \b, which
# fails after a final `?`, `!` or `'`)
END = rf"(?![{REST}])"

NAME_RE = re.compile(rf"{NAME}")
_ATOM_RE = re.compile(ATOM)
_SIMPLE_RE = re.compile(rf"[{LETTER}][{REST}]*")


def is_name(s: str) -> bool:
    """Is `s` exactly one Lean name (`Foo.bar?`, `h₁'`, `«a b».c`)?"""
    return NAME_RE.fullmatch(s) is not None


def components(name: str) -> list[str]:
    """The name's components, `«»` escapes removed (`«a.b».c` -> ['a.b', 'c']). `name` must be a
    name (`is_name`)."""
    out, i = [], 0
    while True:
        m = _ATOM_RE.match(name, i)
        if not m:
            raise ValueError(f"not a Lean name: {name!r}")
        a = m.group(0)
        out.append(a[1:-1] if a.startswith("«") else a)
        if m.end() == len(name):
            return out
        if name[m.end()] != ".":
            raise ValueError(f"not a Lean name: {name!r}")
        i = m.end() + 1


def join(parts: list[str]) -> str:
    """The name with these components, each escaped with `«»` only if it is not a simple
    identifier (as Lean prints names)."""
    return ".".join(c if _SIMPLE_RE.fullmatch(c) else f"«{c}»" for c in parts)


def canon(name: str) -> str:
    """The name as Lean prints it (`«foo».«a b»` -> `foo.«a b»`)."""
    return join(components(name))
