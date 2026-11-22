"""Self-test of scripts/check_failure_sites.py (run: python3 scripts/test_check_failure_sites.py).

Positive controls and adversarial negative controls (CLAUDE.md rules 9, 9b), on fixtures in
~/scratch/test_check_failure_sites/ (rule 8): a fake repo with Risch/Lib.lean, a draft, and an
ADR per case. Lean's full identifier syntax (lead, 2026-11-22; ADR 0053's `inTanClass?_iff` was
skipped by the old pattern): `?`, `!`, primes, subscripts, Greek/letterlike letters and `«…»` names
are read; a nonexistent ?-name, a ?-name prefix of a lemma and math notation (`f′`) are not
accepted.
"""

import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = Path(os.path.expanduser("~/scratch/test_check_failure_sites"))

REPO_LIB = """namespace Risch
theorem repo_lemma : True := trivial
def repoDef : Nat := 0
def ratOf? : Nat := 0
end Risch
"""

DRAFT = """import Risch
/-! The draft. `ghost_lemma` is mentioned here only. -/
namespace Risch.Draft
theorem stage_ne_err : True := sorry
/-- docstring naming comment_lemma -/
lemma other_lemma : True := sorry
def draftDef : Nat := 0
-- theorem commented_out : True := sorry
/- theorem block_commented : True := sorry -/
theorem _root_.Risch.rooted_lemma : True := sorry
theorem foo_bar : True := sorry
theorem inTanClass?_iff : True := sorry
lemma toTan!_ok : True := sorry
theorem h₁'_le : True := sorry
theorem «odd name» : True := sorry
theorem αβ_ℓ𝔽 : True := sorry
end Risch.Draft
"""

HEAD = "| # | failure site | excluded by | status |\n|---|---|---|---|\n"


def adr(rows, section="Status 7", extra=""):
    return f"# ADR\n\n## Status 6\n\n{HEAD}| 1 | old | `nothing_here` | owed |\n\n" \
           f"## {section}\n\nText.\n\n{HEAD}{rows}\n## Later\n\n{extra}"


CASES = [
    # (name, adr text, expected exit code)
    ("honest", adr("| 1 | a | `stage_ne_err` and `repo_lemma`, `Risch.repoDef` | owed |\n"
                   "| 2 | b | `other_lemma` (from `draftDef`); prose `deg R ≥ 1` | owed |\n"
                   "| 3 | c | `rooted_lemma` | owed |\n"), 0),
    ("invented name", adr("| 1 | a | `stage_ne_err`, `invented_lemma` | owed |\n"), 1),
    ("no name at all", adr("| 1 | a | stage_ne_err without backticks | owed |\n"), 1),
    ("only prose spans", adr("| 1 | a | `deg R ≥ 1`, `R(0) ≠ 0` | owed |\n"), 1),
    ("name only in a comment", adr("| 1 | a | `ghost_lemma` | owed |\n"), 1),
    ("name only in a docstring", adr("| 1 | a | `comment_lemma` | owed |\n"), 1),
    ("line-commented theorem", adr("| 1 | a | `commented_out` | owed |\n"), 1),
    ("block-commented theorem", adr("| 1 | a | `block_commented` | owed |\n"), 1),
    ("prefix of a lemma", adr("| 1 | a | `foo` | owed |\n"), 1),
    ("draft def only", adr("| 1 | a | `draftDef` | owed |\n"), 1),
    ("repo lemma only", adr("| 1 | a | `repo_lemma` | owed |\n"), 1),
    ("one bad row among good", adr("| 1 | a | `stage_ne_err` | owed |\n"
                                   "| 2 | b | `test added` | done |\n"), 1),
    ("empty table", adr(""), 1),
    ("good table outside the section", adr("| 1 | a | `nope_lemma` | owed |\n",
                                           extra=HEAD + "| 1 | a | `stage_ne_err` | owed |\n"), 1),
    ("Lean identifier syntax", adr("| 1 | a | `inTanClass?_iff` and `ratOf?` | owed |\n"
                                   "| 2 | b | `toTan!_ok`, `Risch.Draft.h₁'_le` | owed |\n"
                                   "| 3 | c | `«odd name»`, `αβ_ℓ𝔽` | owed |\n"
                                   "| 4 | d | `«stage_ne_err»` (escaped, same name) | owed |\n"), 0),
    ("nonexistent ?-name", adr("| 1 | a | `stage_ne_err`, `ghost?_spec` | owed |\n"), 1),
    ("?-name only a prefix", adr("| 1 | a | `inTanClass?` | owed |\n"), 1),
    ("?-name of a repo def only", adr("| 1 | a | `ratOf?`, `repoDef` | owed |\n"), 1),
    ("math prime not a name", adr("| 1 | a | `stage_ne_err′` | owed |\n"), 1),
    ("missing section", adr("| 1 | a | `stage_ne_err` | owed |\n", section="Status 8"), 2),
    ("no failure-site table", "# ADR\n\n## Status 7\n\n| a | b |\n|---|---|\n| 1 | 2 |\n", 2),
]


def main():
    shutil.rmtree(WORK, ignore_errors=True)
    (WORK / "repo" / "Risch").mkdir(parents=True)
    (WORK / "repo" / "Risch" / "Lib.lean").write_text(REPO_LIB)
    (WORK / "Draft.lean").write_text(DRAFT)
    fail = 0
    for name, text, want in CASES:
        path = WORK / (name.replace(" ", "_") + ".md")
        path.write_text(text)
        r = subprocess.run([sys.executable, str(HERE / "check_failure_sites.py"), str(path),
                            "--section", "Status 7", "--draft", str(WORK / "Draft.lean"),
                            "--root", str(WORK / "repo")], capture_output=True, text=True)
        if r.returncode != want:
            print(f"FAIL {name}: expected exit {want}, got {r.returncode}\n{r.stdout}{r.stderr}")
            fail = 1
        else:
            print(f"ok   {name} (exit {r.returncode})")
    if fail:
        sys.exit(1)
    neg = sum(1 for _, _, w in CASES if w != 0)
    print(f"check_failure_sites.py self-test passed ({len(CASES) - neg} positive, "
          f"{neg} negative controls)")


if __name__ == "__main__":
    main()
