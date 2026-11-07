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
    exemptions are honoured. The rename (ADR 0007 P2): a `rischN_*` statement citing the old name,
    or a covered lemma of an unrelated name (forgery), or a renamed lemma with no `proved` row, and
    a stale rename are rejected; a third positive control shows an honest rename passes.

Warning controls (exit 0, warning printed): a `todo` row whose planned name exists; a `todo` row
whose planned name's final component exists in another namespace. And no warning for a `todo`
row naming a missing declaration.

The real repository must pass.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "check_lemma_map.py"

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
'Risch.rischW_good' depends on axioms: [propext]
audited 16 declarations
"""

EXAMPLES = {
    "Ex.lean": "namespace Risch\n\ntheorem ex_good : True := trivial\n\nlemma ex_helper : True := "
               "trivial\n\nend Risch\n",
    "Sub.lean": "namespace Risch.Sub\n\ntheorem sub_ex : True := trivial\n\nend Risch.Sub\n",
}

HL = ("| H-1 | x | y | `Risch.risch_sound`, `Risch.risch_correct_logTower`, "
      "`Risch.risch_ne_unknown_of_logTower`, `Risch.risch_correct` | `proved` |\n")
HLX = "| H-2 | x | y | `Risch.ex_good`, `Risch.Sub.sub_ex` | `proved` |\n"

HEAD = "| ID | Paper | Source | Lean name | Status |\n|---|---|---|---|---|\n"

GOOD = HEAD + HL + HLX + (
    "| A-1 | x | y | `Risch.good`; `Risch.Ns.first` (`second_spec`, `.second_spec`); via "
    "Mathlib `mul_comm`; prose `K = ℚ`, `Test/X.lean`, `todo` | `proved` |\n"
    "| A-2 | x | y | `Risch.missing` | `todo` |\n"
    "| A-3 | x | y | planned name old, replaced | `superseded` → A-1 |\n"
    "| A-4 | x | y | replaced by `Risch.good` | `superseded` |\n"
)

BAD = {
    "missing decl": ("| B-1 | x | y | `Risch.good`, `Risch.missing` | `proved` |\n",
                     "is not a declaration"),
    "sorryAx decl": ("| B-2 | x | y | `Risch.bogus` | `proved` |\n", "sorryAx"),
    "unresolved relative": ("| B-3 | x | y | `Risch.Ns.first`, `.nope` | `proved` |\n",
                            "does not resolve"),
    "relative to sorryAx": ("| B-4 | x | y | `Risch.Ns.first` (`bad_spec`) | `proved` |\n",
                            "sorryAx"),
    "no Risch name": ("| B-5 | x | y | Mathlib `mul_comm` | `proved` (definitions) |\n",
                      "names no Risch."),
    "external missing": ("| B-6 | x | y | `Risch.good`; `Mathlib.noSuchLemma_xyz` | `proved` |\n",
                         "#check failed"),
    "native_decide axiom": ("| B-7 | x | y | `Risch.nd` | `proved` |\n", "native_decide"),
    "headline missing": ("| B-8 | x | y | `Risch.risch_sound`, `Risch.risch_ne_unknown_of_logTower`"
                         ", `Risch.risch_correct` | `proved` |\n" + HLX,
                         "headline `Risch.risch_correct_logTower` has no `proved` row"),
    "headline only todo": ("| B-9 | x | y | `Risch.risch_sound`, `Risch.risch_ne_unknown_of_logTower`"
                           ", `Risch.risch_correct` | `proved` |\n| B-9b | x | y | `Risch.risch_correct_logTower` | `todo` |\n"
                           + HLX, "headline `Risch.risch_correct_logTower` has no `proved` row"),
    "headline (exit) missing": ("| B-8c | x | y | `Risch.risch_sound`, `Risch.risch_correct_logTower`, "
                              "`Risch.risch_ne_unknown_of_logTower` | `proved` |\n" + HLX,
                              "headline `Risch.risch_correct` has no `proved` row"),
    "example theorem missing": (HL + "| B-10 | x | y | `Risch.ex_good` | `proved` |\n",
                                "headline `Risch.Sub.sub_ex` has no `proved` row"),
    "superseded names nothing": (HL + HLX + "| B-11 | x | y | replaced, see ADR | `superseded` |\n",
                                 "names no `proved` row"),
    "superseded to non-row": (HL + HLX + "| B-12 | x | y | `Risch.good` | `superseded` → ZZ-9 |\n",
                              "which is not a row"),
    "superseded to todo row": (HL + HLX + "| B-13a | x | y | `Risch.missing` | `todo` |\n"
                               "| B-13 | x | y | old | `superseded` → B-13a |\n",
                               "names no `proved` row"),
}

# Signed-off statements files (check 3b). The default fixture's one statement cites
# `Risch.risch_sound`, which HL names, so the controls above are not affected by it.
STMT_OK = "namespace Risch.Test.X\n\ntheorem risch_sound : True := (_root_.Risch.risch_sound)\n\nend Risch.Test.X\n"
# The rename (check 3b, STATEMENT_RENAMED): a `rischN_*` statement of Adr7Statements.lean cites `rischW_*`.
RW_ROW = "| S-6 | x | y | `Risch.rischW_good` | `proved` |\n"
STMT_RENAME_OK = "theorem rischN_good : True := (_root_.Risch.rischW_good)\n"
# name -> (map body after HEAD, statements file name, its text, expected message)
STMT_BAD = {
    "statement lemma without row": (
        HL + HLX, "XStatements.lean",
        "theorem good : True := (_root_.Risch.good)\n",
        "signed-off statement `good`: its lemma `Risch.good` has no `proved` row"),
    "statement lemma only in a todo row": (
        HL + HLX + "| S-2 | x | y | `Risch.good` | `todo` |\n", "XStatements.lean",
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
        HL + HLX + "| S-5 | x | y | `Risch.Ns.twin`, `Risch.Alt.twin` | `proved` |\n",
        "XStatements.lean",
        "theorem twin : True :=\n  (fun _ => _root_.Risch.Ns.twin) (_root_.Risch.Alt.twin)\n",
        "cites more than one repository lemma"),
    "stale exemption": (
        HL + HLX, "P11bStatements.lean", STMT_OK, "matches no statement (stale)"),
    # the rename (ADR 0007 P2): `rischN_*` texts must cite `rischW_*`
    "renamed statement cites the old name": (
        HL + HLX + RW_ROW, "Adr7Statements.lean",
        "theorem rischN_good : True := (_root_.Risch.rischN_good)\n",
        "signed-off statement `rischN_good` cites no repository lemma"),
    # forgery: a renamed statement proved by a covered lemma of an unrelated name
    "renamed statement cites a covered lemma of another name": (
        HL + HLX + RW_ROW, "Adr7Statements.lean",
        "theorem rischN_good : True := (_root_.Risch.risch_sound)\n",
        "signed-off statement `rischN_good` cites no repository lemma"),
    "renamed lemma without a proved row": (
        HL + HLX, "Adr7Statements.lean", STMT_RENAME_OK,
        "its lemma `Risch.rischW_good` has no `proved` row"),
    "stale rename": (
        HL + HLX, "Adr7Statements.lean", STMT_OK, "matches no statement (stale)"),
}
# The exemptions are honoured: P11b's two exempt statements, with nothing else missing.
STMT_EXEMPT_OK = (STMT_OK + "theorem paramExpX_eq : True := rfl\n"
                  "theorem OracleCorrectAll.toOracleCorrect : True := trivial\n")

WARN = {
    "todo name exists": ("| W-1 | x | y | `Risch.good` | `todo` |\n",
                         "`todo` row's planned name `Risch.good` exists"),
    "todo final name exists": ("| W-2 | x | y | `Risch.Other.first` | `todo` |\n",
                               "same final name exists (Risch.Ns.first)"),
}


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
        ex = d / "Examples"
        ex.mkdir()
        for fn, text in EXAMPLES.items():
            (ex / fn).write_text(text, encoding="utf-8")
        stmts = d / "Stmts"
        stmts.mkdir()
        (stmts / "XStatements.lean").write_text(STMT_OK, encoding="utf-8")
        common = ["--audit", str(audit), "--examples-dir", str(ex),
                  "--statements", str(stmts / "XStatements.lean")]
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
        sd = d / "S-exempt"
        sd.mkdir()
        (sd / "P11bStatements.lean").write_text(STMT_EXEMPT_OK, encoding="utf-8")
        code, out = run(["--map", str(good), "--audit", str(audit), "--examples-dir", str(ex),
                         "--statements", str(sd / "P11bStatements.lean")])
        if code != 0 or "(2 exempt)" not in out:
            print("FAIL positive control: the exemptions are not honoured:\n" + out)
            fail = 1
        sd = d / "S-rename"
        sd.mkdir()
        (sd / "Adr7Statements.lean").write_text(STMT_RENAME_OK, encoding="utf-8")
        p = d / "rename.md"
        p.write_text(GOOD + RW_ROW, encoding="utf-8")
        code, out = run(["--map", str(p), "--audit", str(audit), "--examples-dir", str(ex),
                         "--statements", str(sd / "Adr7Statements.lean")])
        if code != 0 or "error" in out:
            print("FAIL positive control: the rename is not honoured:\n" + out)
            fail = 1
        for name, (row, msg) in WARN.items():
            p = d / "warn.md"
            p.write_text(GOOD + row, encoding="utf-8")
            code, out = run(["--map", str(p)] + common)
            if code != 0 or msg not in out:
                print(f"FAIL warning control '{name}' (exit {code}, or no warning):\n{out}")
                fail = 1
        code, out = run([])
        if code != 0:
            print("FAIL the repository's lemma map does not pass:\n" + out)
            fail = 1
    finally:
        shutil.rmtree(d)
    if fail:
        sys.exit(1)
    print(f"check_lemma_map.py self-test passed (3 positive, {len(BAD) + len(STMT_BAD)} "
          "negative controls, "
          f"{len(WARN)} warning controls, repository map passes)")


if __name__ == "__main__":
    main()
