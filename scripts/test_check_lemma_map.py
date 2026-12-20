"""Self-test of scripts/check_lemma_map.py (run: python3 scripts/test_check_lemma_map.py).

Fixture lemma maps, a fixture axiom audit and a fixture `Examples/` directory under ~/scratch
(CLAUDE.md rule 8). One positive control (qualified, relative and external names; headlines and
example theorems covered; a `superseded` row pointing to a `proved` row; a `todo` row naming a
missing declaration draws no warning; a `lemma` in `Examples/` is not required) and the negative
controls below, each of which must be rejected (each fixture covers every headline except where
the control removes one, so no headline error masks its own):

1. a `proved` row naming a `Risch.` declaration that does not exist;
2. a `proved` row naming a declaration that depends on `sorryAx`;
3. a relative `.name` that resolves to nothing;
4. a relative name that resolves to a `sorryAx` declaration;
5. a `proved` row that names no `Risch.` declaration;
6. an external (Mathlib-style) name that does not exist (`#check` fails);
7. the native_decide auxiliary axiom;
8. a headline (`risch_correct_logTower`) with no row;
9. a headline named only by a `todo` row;
9b. the Phase 3 exit headline (`risch_correct`) with no row;
10. an example theorem (a `theorem` in a nested namespace of `Examples/`) with no row;
11. a `superseded` row naming nothing;
12. a `superseded` row pointing to an ID that is not a row;
13. a `superseded` row pointing only to a `todo` row.
14–19. signed-off statements (check 3b): a statement's lemma with no row, or only a `todo` row;
    a statement citing no lemma; a forgery citing a covered lemma of another name; a statement
    citing two same-named lemmas; a stale exemption. A second positive control shows P11b's two
    exemptions are honoured.
31–32. check 7's reservations (lead, 2026-11-16): `RISCH-0040-1` and `RISCH-0099-1`, ADRs
    neither filed nor reserved, though the fixture RESERVED.md names both inside a topic cell (an
    adversarial near-miss: only the first column reserves). A positive control: `RISCH-0041-1`
    with 0041 reserved, and `RISCH-0002-1` inside a reserved range `0001–0003`.
23–30. check 7 (lead, 2026-11-16): a new plain `RISCH-<LEGACY_MAX + 1>`; `RISCH-0099-1` with no
    ADR 0099; malformed `RISCH-30-1`, `RISCH-0030-01`, `RISCH-0030-0`; a prose line in the map; a
    repeated heading. Each also in `--text-only` mode. A positive control: an ADR-scoped
    `RISCH-0030-1` row (fixture ADR `0030-x.md`), a legacy `RISCH-12` and a superseded row
    `→ RISCH-0030-1`, with headings and blank lines.
20–22. check 6, duplicate IDs: two `proved` rows with one ID; a `todo` row reusing a `proved` row's
    ID; an adversarial copy padded with spaces (`|  INF-D3  |`). Each also in `--text-only` mode.
33–35. Lean's full identifier syntax (lead, 2026-11-22; ADR 0053's `inTanClass?_iff` and
    `ratOf?_spec` were cut at the `?`): a `proved` row naming a nonexistent `Risch.ghost?_spec`; a
    signed-off statement `ratOf?_spec` whose lemma has no row; a forgery citing `Risch.ratOf?`, a
    ?-name that is a prefix of the statement's name. A positive control: the main positive map also
    names `Risch.ratOf?_spec`, `Risch.toTan!`, `Risch.h₁'_le`, `Risch.αβ_ℓ𝔽`, the `«…»` name
    `Risch.Ns.«odd name»` and the escaped `«Risch».good`, and a statements file citing
    `_root_.Risch.ratOf?_spec` and `_root_.Risch.Ns.«odd name»` passes, in full and `--text-only`.

36–37. check 1t (`--text-only`'s build-free existence check; signed off 2026-12-10): a `proved` row
    citing `Risch.Ns.gone_spec`, whose final component is in no fixture code; and an adversarial
    forgery where it occurs only in comments (a line comment, a docstring, a nested block comment, a
    trailing comment). Each must give exactly that one error. Positive controls: the same row passes
    once `gone_spec` is declared after a nested comment closes, and the fixture map passes
    `--text-only` against a fixture source declaring the audited names (generated from the audit).

Warning controls (exit 0, warning printed): a `todo` row whose planned name exists; a `todo` row
whose planned name's final component exists in another namespace. And no warning for a `todo`
row naming a missing declaration.

The real repository must pass, in full and `--text-only`.
"""

import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "check_lemma_map.py"
sys.path.insert(0, str(HERE))
import lean_ident  # noqa: E402

AUDIT = """'Risch.good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Ns.first' depends on axioms: [propext]
'Risch.Ns.second_spec' depends on axioms: []
'Risch.Ns.bad_spec' depends on axioms: [propext, sorryAx]
'Risch.bogus' depends on axioms: [sorryAx]
'Risch.nd' depends on axioms: [Risch.nd._native.native_decide.ax_1_1]
'Risch.risch_sound' depends on axioms: [propext]
'Risch.risch_correct_logTower' depends on axioms: [propext]
'Risch.risch_ne_unknown_of_logTower' depends on axioms: [propext]
'Risch.risch_correct' depends on axioms: [propext]
'Risch.ex_good' depends on axioms: [propext]
'Risch.ex_helper' depends on axioms: [propext]
'Risch.Sub.sub_ex' depends on axioms: [propext]
'Risch.Ns.twin' depends on axioms: [propext]
'Risch.Alt.twin' depends on axioms: [propext]
'Risch.ratOf?_spec' depends on axioms: [propext]
'Risch.ratOf?' depends on axioms: [propext]
'Risch.toTan!' depends on axioms: [propext]
'Risch.h₁'_le' depends on axioms: [propext]
'Risch.αβ_ℓ𝔽' depends on axioms: [propext]
'Risch.Ns.«odd name»' depends on axioms: [propext]
audited 21 declarations
"""

EXAMPLES = {
    "Ex.lean": "namespace Risch\n\ntheorem ex_good : True := trivial\n\nlemma ex_helper : True := "
               "trivial\n\nend Risch\n",
    "Sub.lean": "namespace Risch.Sub\n\ntheorem sub_ex : True := trivial\n\nend Risch.Sub\n",
}

HL = ("| INF-H1 | x | y | `Risch.risch_sound`, `Risch.risch_correct_logTower`, "
      "`Risch.risch_ne_unknown_of_logTower`, `Risch.risch_correct` | `proved` |\n")
HLX = "| INF-H2 | x | y | `Risch.ex_good`, `Risch.Sub.sub_ex` | `proved` |\n"

HEAD = "| ID | Paper | Source | Lean name | Status |\n|---|---|---|---|---|\n"

GOOD = HEAD + HL + HLX + (
    "| INF-A1 | x | y | `Risch.good`; `Risch.Ns.first` (`second_spec`, `.second_spec`); via "
    "Mathlib `mul_comm`; prose `K = ℚ`, `Test/X.lean`, `todo` | `proved` |\n"
    "| INF-A2 | x | y | `Risch.missing` | `todo` |\n"
    "| INF-A3 | x | y | planned name old, replaced | `superseded` → INF-A1 |\n"
    "| INF-A4 | x | y | replaced by `Risch.good` | `superseded` |\n"
    "| INF-A5 | x | y | `Risch.ratOf?_spec`, `Risch.toTan!`, `Risch.h₁'_le`, `Risch.αβ_ℓ𝔽`; "
    "`Risch.Ns.«odd name»`; `«Risch».good` | `proved` |\n"
)

BAD = {
    "missing decl": ("| INF-B1 | x | y | `Risch.good`, `Risch.missing` | `proved` |\n",
                     "is not a declaration"),
    "sorryAx decl": ("| INF-B2 | x | y | `Risch.bogus` | `proved` |\n", "sorryAx"),
    "unresolved relative": ("| INF-B3 | x | y | `Risch.Ns.first`, `.nope` | `proved` |\n",
                            "does not resolve"),
    "relative to sorryAx": ("| INF-B4 | x | y | `Risch.Ns.first` (`bad_spec`) | `proved` |\n",
                            "sorryAx"),
    "no Risch name": ("| INF-B5 | x | y | Mathlib `mul_comm` | `proved` (definitions) |\n",
                      "names no Risch."),
    "external missing": ("| INF-B6 | x | y | `Risch.good`; `Mathlib.noSuchLemma_xyz` | `proved` |\n",
                         "#check failed"),
    "native_decide axiom": ("| INF-B7 | x | y | `Risch.nd` | `proved` |\n", "native_decide"),
    "headline missing": ("| INF-B8 | x | y | `Risch.risch_sound`, `Risch.risch_ne_unknown_of_logTower`"
                         ", `Risch.risch_correct` | `proved` |\n" + HLX,
                         "headline `Risch.risch_correct_logTower` has no `proved` row"),
    "headline only todo": ("| INF-B9 | x | y | `Risch.risch_sound`, `Risch.risch_ne_unknown_of_logTower`"
                           ", `Risch.risch_correct` | `proved` |\n| INF-B9b | x | y | `Risch.risch_correct_logTower` | `todo` |\n"
                           + HLX, "headline `Risch.risch_correct_logTower` has no `proved` row"),
    "headline (exit) missing": ("| INF-B8c | x | y | `Risch.risch_sound`, `Risch.risch_correct_logTower`, "
                              "`Risch.risch_ne_unknown_of_logTower` | `proved` |\n" + HLX,
                              "headline `Risch.risch_correct` has no `proved` row"),
    "example theorem missing": (HL + "| INF-B10 | x | y | `Risch.ex_good` | `proved` |\n",
                                "headline `Risch.Sub.sub_ex` has no `proved` row"),
    "superseded names nothing": (HL + HLX + "| INF-B11 | x | y | replaced, see ADR | `superseded` |\n",
                                 "names no `proved` row"),
    "superseded to non-row": (HL + HLX + "| INF-B12 | x | y | `Risch.good` | `superseded` → INF-ZZ9 |\n",
                              "which is not a row"),
    "superseded to todo row": (HL + HLX + "| INF-B13a | x | y | `Risch.missing` | `todo` |\n"
                               "| INF-B13 | x | y | old | `superseded` → INF-B13a |\n",
                               "names no `proved` row"),
    # check 6 (lead, 2026-11-15): each also run with --text-only below
    "duplicate ID, two proved rows": ("| INF-D1 | x | y | `Risch.good` | `proved` |\n"
                                      "| INF-D1 | x | y | `Risch.Ns.first` | `proved` |\n",
                                      "duplicate ID `INF-D1`"),
    "duplicate ID, todo reuses proved": ("| INF-D2 | x | y | `Risch.good` | `proved` |\n"
                                         "| INF-D2 | x | y | `Risch.missing` | `todo` |\n",
                                         "duplicate ID `INF-D2`"),
    "nonexistent ?-name": ("| INF-B14 | x | y | `Risch.good`, `Risch.ghost?_spec` | `proved` |\n",
                           "`Risch.ghost?_spec` is not a declaration"),
    "duplicate ID, padded copy": ("| INF-D3 | x | y | `Risch.good` | `proved` |\n"
                                  "|  INF-D3  | x | y | `Risch.Ns.first` | `proved` |\n",
                                  "duplicate ID `INF-D3`"),
}

# Signed-off statements files (check 3b). The default fixture's one statement cites
# `Risch.risch_sound`, which HL names, so the controls above are not affected by it.
STMT_OK = "namespace Risch.Test.X\n\ntheorem risch_sound : True := (_root_.Risch.risch_sound)\n\nend Risch.Test.X\n"
# name -> (map body after HEAD, statements file name, its text, expected message)
STMT_BAD = {
    "statement lemma without row": (
        HL + HLX, "XStatements.lean",
        "theorem good : True := (_root_.Risch.good)\n",
        "signed-off statement `good`: its lemma `Risch.good` has no `proved` row"),
    "statement lemma only in a todo row": (
        HL + HLX + "| INF-S2 | x | y | `Risch.good` | `todo` |\n", "XStatements.lean",
        "theorem good : True := (_root_.Risch.good)\n",
        "its lemma `Risch.good` has no `proved` row"),
    "statement cites no lemma": (
        HL + HLX, "XStatements.lean", "theorem foo : True := trivial\n",
        "signed-off statement `foo` cites no repository lemma"),
    # forgery: proved by a covered lemma of another name (the signed-off text is not that lemma's)
    "statement cites a covered lemma of another name": (
        HL + HLX, "XStatements.lean", "theorem foo : True := (_root_.Risch.risch_sound)\n",
        "signed-off statement `foo` cites no repository lemma"),
    "statement cites two same-named lemmas": (
        HL + HLX + "| INF-S5 | x | y | `Risch.Ns.twin`, `Risch.Alt.twin` | `proved` |\n",
        "XStatements.lean",
        "theorem twin : True :=\n  (fun _ => _root_.Risch.Ns.twin) (_root_.Risch.Alt.twin)\n",
        "cites more than one repository lemma"),
    "?-statement lemma without row": (
        HL + HLX, "XStatements.lean",
        "theorem ratOf?_spec : True := (_root_.Risch.ratOf?_spec)\n",
        "signed-off statement `ratOf?_spec`: its lemma `Risch.ratOf?_spec` has no `proved` row"),
    # forgery: `Risch.ratOf?` is a prefix of the statement's name, not its lemma
    "?-statement cites a ?-prefix": (
        HL + HLX + "| INF-S7 | x | y | `Risch.ratOf?` | `proved` |\n", "XStatements.lean",
        "theorem ratOf?_spec : True := (_root_.Risch.ratOf?)\n",
        "signed-off statement `ratOf?_spec` cites no repository lemma"),
    "stale exemption": (
        HL + HLX, "P11bStatements.lean", STMT_OK, "matches no statement (stale)"),
}
# The exemptions are honoured: P11b's two exempt statements, with nothing else missing.
STMT_EXEMPT_OK = (STMT_OK + "theorem paramExpX_eq : True := rfl\n"
                  "theorem OracleCorrectAll.toOracleCorrect : True := trivial\n")

WARN = {
    "todo name exists": ("| INF-W1 | x | y | `Risch.good` | `todo` |\n",
                         "`todo` row's planned name `Risch.good` exists"),
    "todo final name exists": ("| INF-W2 | x | y | `Risch.Other.first` | `todo` |\n",
                               "same final name exists (Risch.Ns.first)"),
}


_spec = importlib.util.spec_from_file_location("check_lemma_map", HERE / "check_lemma_map.py")
_clm = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_clm)
NEXT_PLAIN = f"RISCH-{_clm.LEGACY_MAX + 1}"

# check 7 (lead, 2026-11-16): each also run with --text-only
BAD7 = {
    "check 7, new plain RISCH-n": (f"| {NEXT_PLAIN} | x | y | `Risch.good` | `proved` |\n",
                                   f"({NEXT_PLAIN}): a new plain RISCH-n"),
    "check 7, ADR without a file": ("| RISCH-0099-1 | x | y | `Risch.good` | `proved` |\n",
                                    "ADR 0099 has no file"),
    "check 7, ADR neither filed nor reserved": ("| RISCH-0040-1 | x | y | `Risch.good` | `proved` |\n",
                                                "ADR 0040 has no file"),
    "check 7, ADR not four digits": ("| RISCH-30-1 | x | y | `Risch.good` | `proved` |\n",
                                     "(RISCH-30-1): malformed ID"),
    "check 7, k with a leading zero": ("| RISCH-0030-01 | x | y | `Risch.good` | `proved` |\n",
                                       "(RISCH-0030-01): malformed ID"),
    "check 7, k zero": ("| RISCH-0030-0 | x | y | `Risch.good` | `proved` |\n",
                        "(RISCH-0030-0): malformed ID"),
    "check 7, prose in the map": ("A note in the map, which belongs in the README.\n",
                                  "not a heading, table line or blank line"),
    "check 7, repeated heading": ("\n## 1. Section\n\n| INF-Q1 | x | y | `Risch.good` | `proved` |\n"
                                  "\n## 1. Section\n", "heading '## 1. Section' repeated"),
}
GOOD7 = ("## 1. Section\n\n" + GOOD + "| RISCH-0030-1 | x | y | `Risch.Ns.first` | `proved` |\n"
         "| RISCH-12 | x | y | `Risch.good` | `proved` |\n"
         "| RISCH-0041-1 | x | y | `Risch.good` | `proved` |\n"
         "| RISCH-0002-1 | x | y | `Risch.good` | `proved` |\n"
         "| INF-R1 | x | y | old, replaced | `superseded` → RISCH-0030-1 |\n\n## 2. Another\n")


BAD.update(BAD7)


def fix_source():
    """Lean-like text declaring the final component of every audited fixture name."""
    out = []
    for line in AUDIT.splitlines():
        m = re.match(r"^'(.*)' depends on axioms", line)
        if m:
            last = lean_ident.components(m.group(1))[-1]
            out.append(f"theorem {lean_ident.join([last])} : True := trivial\n")
    return "".join(out)


FIX_SOURCE = fix_source()


# check 1t (--text-only's build-free existence check; lead, 2026-12-09, after the gate of 81f886b3,
# whose lemma map cited six declarations its branch had deleted). The cited name `Risch.Ns.gone_spec`
# is in no audit and in no fixture code; the forgery puts it everywhere a comment can.
GONE_ROW = "| INF-G1 | x | y | `Risch.good`, `Risch.Ns.gone_spec` | `proved` |\n"
GONE_COMMENTS = ("-- gone_spec was deleted\n"
                 "/-- docstring: see `gone_spec` -/\n"
                 "/- outer /- nested -/ gone_spec still in the outer comment -/\n"
                 "theorem kept : True := trivial -- gone_spec\n")
# an honest control for the stripper: code after a nested comment closes is code
AFTER_NEST = "/- outer /- nested -/ still comment -/ theorem gone_spec : True := trivial\n"


def check_1t(d, src, ex, stmts, decisions):
    fail = 0
    base = ["--text-only", "--examples-dir", str(ex), "--statements",
            str(stmts / "XStatements.lean"), "--decisions-dir", str(decisions)]
    p = d / "gone_map.txt"
    p.write_text(GOOD + GONE_ROW, encoding="utf-8")
    msg = "`Risch.Ns.gone_spec`: `gone_spec` occurs nowhere in the code"
    for name, extra in (("deleted", ""), ("comment forgery", GONE_COMMENTS)):
        sd = d / ("Src-" + name.replace(" ", "-"))
        sd.mkdir()
        (sd / "Fix.lean").write_text(FIX_SOURCE + extra, encoding="utf-8")
        code, out = run(["--map", str(p), "--source-dir", str(sd)] + base)
        errs = [l for l in out.splitlines() if l.startswith("error")]
        if code == 0 or msg not in out or len(errs) != 1:
            print(f"FAIL check 1t negative control '{name}' not rejected (or other errors):\n{out}")
            fail = 1
    sd = d / "Src-after-nest"
    sd.mkdir()
    (sd / "Fix.lean").write_text(FIX_SOURCE + AFTER_NEST, encoding="utf-8")
    code, out = run(["--map", str(p), "--source-dir", str(sd)] + base)
    if code != 0:
        print(f"FAIL check 1t positive control (a declaration after a nested comment) rejected:\n{out}")
        fail = 1
    code, out = run(["--map", str(d / "good.md"), "--source-dir", str(src)] + base)
    if code != 0:
        print(f"FAIL check 1t positive control (the fixture map, --text-only) rejected:\n{out}")
        fail = 1
    return fail


def glob_misses(pattern):
    """Statements files under Test/ (a name containing `Statements`, ending `.lean`) that
    `pattern` does not match: check 3b reads only the files its glob matches."""
    root = SCRIPT.resolve().parent.parent
    files = {f for f in (root / "Test").glob("*.lean") if "Statements" in f.name}
    return sorted(str(f.relative_to(root)) for f in files - set(root.glob(pattern)))


def check_glob():
    """Check 3b's default glob covers every statements file (lead, 2026-12-20: the old
    `Test/*Statements.lean` missed `Test/Adr69StatementsB.lean` and `Adr69StatementsC.lean`)."""
    m = re.search(r'^STATEMENTS_GLOB = "([^"]+)"', SCRIPT.read_text(encoding="utf-8"), re.M)
    if not m:
        print("FAIL STATEMENTS_GLOB not found in check_lemma_map.py")
        return 1
    missed = glob_misses(m.group(1))
    if missed:
        print(f"FAIL check 3b's glob {m.group(1)} misses statements files: {missed}")
        return 1
    # negative control: the old glob is reported as missing the Adr69 pieces
    if "Test/Adr69StatementsB.lean" not in glob_misses("Test/*Statements.lean"):
        print("FAIL glob control: the old glob Test/*Statements.lean is not reported as missing "
              "Test/Adr69StatementsB.lean")
        return 1
    return 0


def run(args):
    r = subprocess.run([sys.executable, "-I", str(SCRIPT)] + args, capture_output=True,
                       text=True)
    return r.returncode, r.stdout + r.stderr


def main():
    scratch = Path(os.path.expanduser("~/scratch"))
    scratch.mkdir(exist_ok=True)
    d = Path(tempfile.mkdtemp(prefix="test_lemma_map.", dir=scratch))
    fail = 0
    try:
        audit = d / "audit.txt"
        audit.write_text(AUDIT, encoding="utf-8")
        # check 1t's fixture source: one declaration per audited name's final component
        src = d / "Src"
        src.mkdir()
        (src / "Fix.lean").write_text(FIX_SOURCE, encoding="utf-8")
        ex = d / "Examples"
        ex.mkdir()
        for fn, text in EXAMPLES.items():
            (ex / fn).write_text(text, encoding="utf-8")
        stmts = d / "Stmts"
        stmts.mkdir()
        (stmts / "XStatements.lean").write_text(STMT_OK, encoding="utf-8")
        decisions = d / "decisions"
        decisions.mkdir()
        (decisions / "0030-x.md").write_text("fixture ADR\n", encoding="utf-8")
        # RESERVED.md: 0001–0003 as a range, 0041 alone; 0099 and 0040 only inside other cells
        (decisions / "RESERVED.md").write_text(
            "# Reserved\n\n| number | topic | status |\n|---|---|---|\n| 0001–0003 | (on main) | landed |\n"
            "| 0041 | a topic citing ADR 0099 and 0040 | drafting |\n", encoding="utf-8")
        common = ["--audit", str(audit), "--examples-dir", str(ex),
                  "--statements", str(stmts / "XStatements.lean"), "--decisions-dir", str(decisions)]
        good = d / "good.md"
        good.write_text(GOOD, encoding="utf-8")
        code, out = run(["--map", str(good)] + common)
        if code != 0 or "warning:" in out:
            print("FAIL positive control rejected (or warned):\n" + out)
            fail = 1
        for name, (row, msg) in BAD.items():
            p = d / "bad.md"
            body = row if name.startswith(("headline", "example", "superseded")) else HL + HLX + row
            p.write_text(HEAD + body, encoding="utf-8")
            code, out = run(["--map", str(p)] + common)
            if code == 0 or msg not in out:
                print(f"FAIL negative control '{name}' not rejected (or wrong message):\n{out}")
                fail = 1
            elif not name.startswith(("headline", "example")) and "error: headline" in out:
                print(f"FAIL negative control '{name}': fixture misses a headline:\n{out}")
                fail = 1
            if name.startswith(("duplicate ID", "check 7")):  # no audit needed: pre-flight runs it
                code, out = run(["--map", str(p), "--text-only", "--source-dir", str(src), "--examples-dir", str(ex),
                                 "--statements", str(stmts / "XStatements.lean"),
                                 "--decisions-dir", str(decisions)])
                if code == 0 or msg not in out:
                    print(f"FAIL negative control '{name}' not rejected by --text-only:\n{out}")
                    fail = 1
        for name, (body, fname, text, msg) in STMT_BAD.items():
            sd = d / ("S-" + str(abs(hash(name))))
            sd.mkdir()
            (sd / fname).write_text(text, encoding="utf-8")
            p = d / "stmt.md"
            p.write_text(HEAD + body, encoding="utf-8")
            code, out = run(["--map", str(p), "--audit", str(audit), "--examples-dir", str(ex),
                             "--statements", str(sd / fname)])
            if code == 0 or msg not in out:
                print(f"FAIL negative control '{name}' not rejected (or wrong message):\n{out}")
                fail = 1
            elif "error: headline" in out:
                print(f"FAIL negative control '{name}': fixture misses a headline:\n{out}")
                fail = 1
        g7 = d / "good7.md"
        g7.write_text(GOOD7, encoding="utf-8")
        for mode in ([], ["--text-only"]):
            args = ["--map", str(g7)] + (common if not mode else
                                         ["--text-only", "--source-dir", str(src), "--examples-dir", str(ex), "--statements",
                                          str(stmts / "XStatements.lean"), "--decisions-dir", str(decisions)])
            code, out = run(args)
            if code != 0 or "warning:" in out:
                print(f"FAIL check 7 positive control rejected {mode}:\n{out}")
                fail = 1
        # Lean identifier syntax in a statements file (ADR 0053's pre-flight blocker): full and
        # --text-only
        sq = d / "S-qname"
        sq.mkdir()
        (sq / "XStatements.lean").write_text(
            STMT_OK + "theorem ratOf?_spec : True := (_root_.Risch.ratOf?_spec)\n"
            "theorem «odd name» : True := (_root_.Risch.Ns.«odd name»)\n", encoding="utf-8")
        for mode in (["--audit", str(audit)], ["--text-only", "--source-dir", str(src)]):
            code, out = run(["--map", str(good), "--examples-dir", str(ex), "--statements",
                             str(sq / "XStatements.lean"), "--decisions-dir", str(decisions)] + mode)
            if code != 0 or "warning:" in out:
                print(f"FAIL positive control: ?- and «»-names in a statements file {mode}:\n{out}")
                fail = 1
        sd = d / "S-exempt"
        sd.mkdir()
        (sd / "P11bStatements.lean").write_text(STMT_EXEMPT_OK, encoding="utf-8")
        code, out = run(["--map", str(good), "--audit", str(audit), "--examples-dir", str(ex),
                         "--statements", str(sd / "P11bStatements.lean")])
        if code != 0 or "(2 exempt)" not in out:
            print("FAIL positive control: the exemptions are not honoured:\n" + out)
            fail = 1
        for name, (row, msg) in WARN.items():
            p = d / "warn.md"
            p.write_text(GOOD + row, encoding="utf-8")
            code, out = run(["--map", str(p)] + common)
            if code != 0 or msg not in out:
                print(f"FAIL warning control '{name}' (exit {code}, or no warning):\n{out}")
                fail = 1
        fail |= check_1t(d, src, ex, stmts, decisions)
        fail |= check_glob()
        code, out = run([])
        if code != 0:
            print("FAIL the repository's lemma map does not pass:\n" + out)
            fail = 1
        code, out = run(["--text-only"])
        if code != 0 or "final components found" not in out:
            print("FAIL the repository's lemma map does not pass --text-only:\n" + out)
            fail = 1
    finally:
        shutil.rmtree(d)
    if fail:
        sys.exit(1)
    print(f"check_lemma_map.py self-test passed (3 positive, {len(BAD) + len(STMT_BAD)} "
          "negative controls, "
          f"{len(WARN)} warning controls, check 1t: 2 negative and 2 positive controls, "
          "repository map passes in full and --text-only; check 3b's glob covers every statements "
          "file, 1 negative control)")


if __name__ == "__main__":
    main()
