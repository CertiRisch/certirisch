"""Self-test of scripts/mutate_common.py, with negative controls (rule 9).

Usage: python3 scripts/test_mutate_common.py   (from the repository root; needs `lake env lean`)

A toy draft `def f (n : Nat) : Bool := n % 2 == 0` with a proved helper whose proof depends on
`f`'s exact form, and tests with `#guard`s. The checks:
- a mutant caught by a guard is reported `caught`;
- a mutant that only breaks the helper's proof is reported as a survivor (the re-review M-1
  failure mode), so the harness's `sorry` of helpers is doing its job;
- a pattern occurring twice is a harness error (exit 2);
- a BASE with a failing guard stops before any mutant (exit 2);
- an equivalent mutant listed in the spec gives exit 0; unlisted, exit 1;
- (rule 7, 2026-11-12) a survivor listed under `required` with a declared statement and a
  hypothesis gives exit 0 and is printed as required; spec errors give exit 2 before any compile:
  an undeclared statement, a statement named only in a comment, an empty hypothesis, a key in both
  `equivalent` and `required`;
- the summary counts a caught mutant as caught even when it is also listed as equivalent;
- (rule 8, proofs-on mode, 2026-11-16) a Prop mutant whose only effect is to break a proof is
  `caught (proofs on)` (proofs are kept in this mode, the helper included); a Prop mutant that
  breaks nothing is a survivor (exit 1), or a listed one (exit 0); a proofs-on BASE with a broken
  proof stops (exit 2), even when the executable BASE (helpers `sorry`'d) is clean; a pattern twice
  is a harness error (exit 2); without `prop_mutants` no proofs-on table is printed.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

DRAFT = """def f (n : Nat) : Bool := n % 2 == 0

theorem f_helper : f 4 = true := by
  rfl

-- theorem only_in_comment : True := trivial
/-- a docstring naming theorem in_docstring -/
theorem f_spec : f 2 = true := by
  rfl
"""
DRAFT_P = DRAFT + """
def Even' (n : Nat) : Prop := n % 2 = 0

theorem even_two : Even' 2 := by
  rfl

def Unused (n : Nat) : Prop := n = n
"""
TESTS = """#guard f 2
#guard !f 3
"""


def run(spec, files):
    scratch = Path(os.path.expanduser("~/scratch"))  # rule 8: not /tmp
    scratch.mkdir(parents=True, exist_ok=True)
    d = Path(tempfile.mkdtemp(prefix="test-mutate-", dir=scratch))
    try:
        for name, text in files.items():
            (d / name).write_text(text)
        (d / "spec.json").write_text(json.dumps(spec))
        p = subprocess.run([sys.executable, "scripts/mutate_common.py", str(d / "spec.json")],
                           capture_output=True, text=True)
        return p.returncode, p.stdout
    finally:
        shutil.rmtree(d, ignore_errors=True)


def main():
    bad = 0

    def chk(name, got, want):
        nonlocal bad
        ok = got == want
        print(("ok   " if ok else "FAIL ") + f"{name}: {got!r} (want {want!r})")
        bad += not ok

    base = {"draft": "D.lean", "tests": ["T.lean"], "helpers": ["f_helper"]}
    files = {"D.lean": DRAFT, "T.lean": TESTS}
    # caught by a guard: n % 2 == 1 flips every guard
    rc, out = run({**base, "mutants": [{"name": "A parity flipped", "old": "n % 2 == 0",
                                         "new": "n % 2 == 1"}]}, files)
    chk("guard-caught mutant", ("A parity flipped: 2 #guard failures" in out, rc), (True, 0))
    # only the helper would break (f 4 = false), no guard sees n = 4 vs 6: `n % 4 == 2` breaks
    # f 4 but keeps f 2 = true, f 3 = false
    rc, out = run({**base, "mutants": [{"name": "B helper-only", "old": "n % 2 == 0",
                                         "new": "n % 4 == 2"}]}, files)
    chk("helper-only mutant is a survivor (helper sorry'd)", ("-> SURVIVES" in out, rc), (True, 1))
    # the same, listed as equivalent: exit 0
    rc, out = run({**base, "equivalent": {"B": "test"},
                   "mutants": [{"name": "B helper-only", "old": "n % 2 == 0",
                                "new": "n % 4 == 2"}]}, files)
    chk("listed equivalent survivor", ("survives (equivalent" in out, rc), (True, 0))
    # negative control: without the helper sorry'd, the old harness counted it as caught; here
    # the error is reported as "other", never as a guard failure
    rc, out = run({"draft": "D.lean", "tests": ["T.lean"],
                   "mutants": [{"name": "B helper-only", "old": "n % 2 == 0",
                                "new": "n % 4 == 2"}]}, files)
    chk("broken proof is not a guard failure", ("0 #guard failures, 1 other errors -> SURVIVES" in out,
                                                rc), (True, 1))
    # a pattern twice: harness error
    rc, out = run({**base, "mutants": [{"name": "C twice", "old": "n", "new": "m"}]}, files)
    chk("pattern count error", ("PATTERN COUNT" in out, rc), (True, 2))
    # BASE not clean: stop before mutants
    rc, out = run({**base, "mutants": [{"name": "A x", "old": "n % 2 == 0", "new": "true"}]},
                  {"D.lean": DRAFT, "T.lean": TESTS + "#guard f 5\n"})
    chk("unclean BASE stops", ("BASE is not clean" in out and "A x" not in out, rc), (True, 2))
    # rule 7: required by a statement
    req = {"B": {"statements": ["f_spec"], "hypothesis": "f's parity form"}}
    mB = [{"name": "B helper-only", "old": "n % 2 == 0", "new": "n % 4 == 2"}]
    rc, out = run({**base, "required": req, "mutants": mB}, files)
    chk("listed required survivor", ("survives (required by f_spec: f's parity form)" in out
                                     and "1 required by a statement" in out, rc), (True, 0))
    rc, out = run({**base, "required": {"B": {"statements": ["no_such"], "hypothesis": "h"}},
                   "mutants": mB}, files)
    chk("required: undeclared statement", ("spec error" in out and "BASE" not in out, rc), (True, 2))
    rc, out = run({**base, "required": {"B": {"statements": ["only_in_comment"], "hypothesis": "h"}},
                   "mutants": mB}, files)
    chk("required: statement only in a comment", ("spec error" in out, rc), (True, 2))
    rc, out = run({**base, "required": {"B": {"statements": ["in_docstring"], "hypothesis": "h"}},
                   "mutants": mB}, files)
    chk("required: statement only in a docstring", ("spec error" in out, rc), (True, 2))
    rc, out = run({**base, "required": {"B": {"statements": [], "hypothesis": "h"}},
                   "mutants": mB}, files)
    chk("required: no statements", ("spec error" in out, rc), (True, 2))
    rc, out = run({**base, "required": {"B": {"statements": ["f_spec"], "hypothesis": "  "}},
                   "mutants": mB}, files)
    chk("required: empty hypothesis", ("spec error" in out, rc), (True, 2))
    rc, out = run({**base, "required": req, "equivalent": {"B": "x"}, "mutants": mB}, files)
    chk("required and equivalent both", ("spec error" in out, rc), (True, 2))
    # the summary counts what was caught, not what was listed
    rc, out = run({**base, "equivalent": {"A": "listed but caught"},
                   "mutants": [{"name": "A parity flipped", "old": "n % 2 == 0",
                                "new": "n % 2 == 1"}]}, files)
    chk("caught-but-listed counts as caught", ("summary: 1 caught, 0 equivalent" in out, rc),
        (True, 0))
    # rule 8: the proofs-on mode
    pfiles = {"D.lean": DRAFT_P, "T.lean": TESTS}
    pm_caught = [{"name": "P1 meaning flipped", "old": "n % 2 = 0", "new": "n % 2 = 1"}]
    rc, out = run({**base, "mutants": [], "prop_mutants": pm_caught}, pfiles)
    chk("proofs-on: a broken proof is caught", ("P1 meaning flipped" in out
        and "-> caught (proofs on)" in out and "proofs-on summary: 1 caught" in out, rc), (True, 0))
    # negative control: the same Prop mutant in the executable mode (helpers sorry'd) is not caught,
    # which is why the mode exists
    rc, out = run({**base, "helpers": ["f_helper", "even_two"],
                   "mutants": [{"name": "P1 meaning flipped", "old": "n % 2 = 0",
                                "new": "n % 2 = 1"}]}, pfiles)
    chk("executable mode misses the meaning", ("-> SURVIVES" in out, rc), (True, 1))
    pm_surv = [{"name": "P2 unused meaning", "old": "n = n", "new": "False"}]
    rc, out = run({**base, "mutants": [], "prop_mutants": pm_surv}, pfiles)
    chk("proofs-on: an unexplained survivor", ("P2 unused meaning" in out and "-> SURVIVES" in out
        and "1 unexplained survivors" in out, rc), (True, 1))
    rc, out = run({**base, "mutants": [], "prop_mutants": pm_surv,
                   "prop_survivors": {"P2": "nothing uses it"}}, pfiles)
    chk("proofs-on: a listed survivor", ("survives (listed: nothing uses it)" in out, rc), (True, 0))
    # a listed key that is in fact caught counts as caught
    rc, out = run({**base, "mutants": [], "prop_mutants": pm_caught,
                   "prop_survivors": {"P1": "listed but caught"}}, pfiles)
    chk("proofs-on: listed but caught counts as caught", ("proofs-on summary: 1 caught, 0 listed" in out,
        rc), (True, 0))
    # BASE with proofs must be clean, even if the helpers-sorry'd BASE is
    broken = DRAFT_P.replace("theorem even_two : Even' 2 := by\n  rfl",
                             "theorem even_two : Even' 3 := by\n  rfl")
    chk("proofs-on: the broken BASE differs from the draft (self-check)", broken != DRAFT_P, True)
    rc, out = run({**base, "helpers": ["f_helper", "even_two"], "mutants": [],
                   "prop_mutants": pm_caught}, {"D.lean": broken, "T.lean": TESTS})
    chk("proofs-on: unclean BASE stops", ("BASE (proofs on) is not clean" in out
        and "P1" not in out.split("BASE (proofs on)")[1], rc), (True, 2))
    rc, out = run({**base, "mutants": [], "prop_mutants": [{"name": "P3 twice", "old": "n",
                                                           "new": "m"}]}, pfiles)
    chk("proofs-on: pattern count error", ("PATTERN COUNT" in out, rc), (True, 2))
    rc, out = run({**base, "mutants": [{"name": "A parity flipped", "old": "n % 2 == 0",
                                         "new": "n % 2 == 1"}]}, files)
    chk("no prop_mutants: no proofs-on table", ("proofs-on" not in out, rc), (True, 0))
    print(f"{bad} failures")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
