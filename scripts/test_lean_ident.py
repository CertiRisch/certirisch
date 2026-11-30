#!/usr/bin/env python3
"""Self-test of scripts/lean_ident.py, Lean's identifier syntax for the checkers (lead, 2026-11-22).

Positive: `?`, `!`, primes, subscripts, Greek and letterlike letters, Latin-1, `«…»` names (with a
space, with a dot inside), `_root_`, hierarchical names. Negative (each must be rejected): λ, Π and
Σ (excluded by Lean), the math prime `′`, superscripts, a leading digit or prime, a numeric
component (`h.1`), empty components, `«»`, spaces outside `«»`, operators. Components, canonical
printing, and END (the identifier boundary after a final `?`/`!`/`'`, where \\b fails).

    python3 scripts/test_lean_ident.py
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_ident as li  # noqa: E402

GOOD = ["inTanClass?_iff", "ratOf?_spec", "ratOf?", "toTan!", "get!", "x'", "h₁'", "h₁'_le",
        "a₀", "xᵢ", "vⱼ", "αβ", "ℓ", "𝔽", "αβ_ℓ𝔽", "Ω", "é", "ā", "_root_.Risch.foo",
        "Risch.TanP.inTanClass?_iff", "«odd name»", "Risch.Ns.«odd name»", "«a.b».c", "«Risch».good",
        "Polynomial.eval₂", "Nat.succ_le_of_lt", "foo'.bar?.baz!"]
BAD = ["λx", "Πx", "Σx", "f′", "x²", "tⁿ", "aᶜ", "1abc", "'x", "?x", "!x", "h.1", "A.1", "a..b",
       "a.", ".a", "«»", "a b", "a+b", "f(x)", "x:y", "", "NOTE-K.txt", "v4.35.0", "×", "a×b"]


def main() -> int:
    fails = 0

    def check(label: str, ok: bool) -> None:
        nonlocal fails
        if not ok:
            print(f"FAIL {label}")
            fails += 1

    for g in GOOD:
        check(f"accepts {g!r}", li.is_name(g))
    for b in BAD:
        check(f"rejects {b!r}", not li.is_name(b))
    check("components «a.b».c", li.components("«a.b».c") == ["a.b", "c"])
    check("components Risch.Ns.«odd name»", li.components("Risch.Ns.«odd name»") == ["Risch", "Ns", "odd name"])
    check("components inTanClass?_iff", li.components("X.inTanClass?_iff") == ["X", "inTanClass?_iff"])
    check("canon «Risch».good", li.canon("«Risch».good") == "Risch.good")
    check("canon keeps «odd name»", li.canon("«Risch».«odd name»") == "Risch.«odd name»")
    check("canon keeps «a.b»", li.canon("«a.b».c") == "«a.b».c")
    try:
        li.components("h.1")
        check("components rejects h.1", False)
    except ValueError:
        pass
    # END: a name followed by a space, `:` or `(` ends there; followed by an identifier char it does not
    for name, text, want in [("ratOf?", "theorem ratOf? (x : Nat)", True),
                             ("toTan!", "theorem toTan! : True", True),
                             ("h₁'", "lemma h₁'(n)", True),
                             ("ratOf?", "theorem ratOf?_spec : True", False),
                             ("foo", "theorem foo' : True", False),
                             ("foo", "theorem foo₁ : True", False)]:
        hit = re.search(r"^(theorem|lemma) " + re.escape(name) + li.END, text) is not None
        check(f"END: {name!r} in {text!r} -> {want}", hit == want)
    # the \b this replaces fails after a final `?` (the regression this module fixes)
    check("control: \\b misses `theorem ratOf? (`",
          re.search(r"^theorem " + re.escape("ratOf?") + r"\b", "theorem ratOf? (x)") is None)
    # NAME inside other patterns: findall returns whole names (no inner groups)
    check("findall _root_ ?-names",
          re.findall(r"_root_\.(Risch\." + li.NAME + ")", "(_root_.Risch.ratOf?_spec) _root_.Risch.a.b!")
          == ["Risch.ratOf?_spec", "Risch.a.b!"])
    # mutate_common.sorry_helper finds a ?-named helper (it used \b, which never matched there)
    import mutate_common  # noqa: E402
    src = ("theorem ratOf?_spec : True := by\n  trivial\n\n"
           "theorem ratOf? (n : Nat) : True := by\n  trivial\n\ntheorem z : True := trivial\n")
    out = mutate_common.sorry_helper(src, "ratOf?")
    check("sorry_helper: ratOf? sorried, ratOf?_spec kept",
          "theorem ratOf? (n : Nat) : True := by\n  sorry" in out
          and out.startswith("theorem ratOf?_spec : True := by\n  trivial\n"))
    try:
        mutate_common.sorry_helper(src, "ghost?")
        check("sorry_helper: a nonexistent ?-name is reported", False)
    except SystemExit:
        pass
    print(f"test_lean_ident: {'all cases ok' if not fails else f'{fails} failure(s)'} "
          f"({len(GOOD)} accepted, {len(BAD)} rejected, components/canon/END cases)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
