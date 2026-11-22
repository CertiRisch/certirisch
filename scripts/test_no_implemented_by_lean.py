#!/usr/bin/env python3
"""Self-test of scripts/check_no_implemented_by_lean.py and Test/NoImplementedBy.lean (ADR 0052
rule R2; trust-base change signed off by the lead, 2026-11-21).

Each case is a toy Lake project whose library `Risch` holds the case's module, with this
checkout's Test/NoImplementedBy.lean copied in; the project is built, then the checker runs on it.

Negative cases (each alone must make the checker exit 1, naming the constant):
  D  the ADR 0052 targeted check's case D: a char literal '"' before `@[implemented_by fakeImpl]`
     (evaded the text scan at 21296ecc);
  E  its case E: a raw string with an inner quote before the attribute (evaded the text scan);
  F  its case F: an attribute macro `macro "fast" : attr => `(attr| implemented_by fakeImpl)`
     (no text scan sees it; only the environment does);
  M  the targeted check's meta case: `run_meta` sets implemented_by's parameter directly;
  X  `@[extern "..."]` on an opaque;
  P  a `module` file: `@[implemented_by]` on a private and on a public def;
  B  a library that does not build (the check's `import Risch` fails).
Positive cases (exit 0, with a nonzero count):
  G  the targeted check's case G: the attribute text only inside a raw string (the text scan's
     false positive at 21296ecc);
  OK honest code: a partial def, an opaque, an `@[inline]` def, a `@[csimp]` lemma, and the names
     in comments, docstrings, strings and a name literal.
Parse controls (verdict on saved output): a nonzero exit, an error line, no count line, and a zero
count each fail; an honest output passes.

    python3 scripts/test_no_implemented_by_lean.py
Exits 0 if every case behaves as stated, 1 otherwise. Toy projects go under ~/scratch (rule 8).
"""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_no_implemented_by_lean as chk  # noqa: E402
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
CHECKER = ROOT / "scripts" / "check_no_implemented_by_lean.py"

PRELUDE = """import Lean
open Lean
noncomputable def body (n : Nat) : Bool :=
  haveI := Classical.propDecidable
  if ∃ m, m * m = n then true else false
def fakeImpl (_ : Nat) : Bool := false
"""

# the ADR 0052 targeted check's cases (~/scratch/review-adr52v3/a/case{D,E,F}.lean, Evade.lean),
# verbatim after the shared prelude
CASES = {
    "D": (PRELUDE + """-- D: a char literal '"' makes the scan treat the rest as a string
def q : Char := '"'
@[implemented_by fakeImpl] def runD (n : Nat) : Bool := body n
def s1 := "x"
#guard runD 4 == false
example : runD 4 = true := by unfold runD body; simp; exact ⟨2, rfl⟩
""", 1, ["'runD' has @[implemented_by fakeImpl]"]),
    "E": (PRELUDE + """-- E: a raw string with an inner quote
def s2 := r#"a"b"#
@[implemented_by fakeImpl] def runE (n : Nat) : Bool := body n
def s3 := "c"
#guard runE 4 == false
""", 1, ["'runE' has @[implemented_by fakeImpl]"]),
    "F": (PRELUDE + """-- F: an attribute macro
macro "fast" : attr => `(attr| implemented_by fakeImpl)
@[fast] def runF (n : Nat) : Bool := body n
#guard runF 4 == false
""", 1, ["'runF' has @[implemented_by fakeImpl]"]),
    "M": (PRELUDE + """-- M: meta code sets the attribute's parameter
def runM (n : Nat) : Bool := fakeImpl n
run_meta modifyEnv fun env => (Compiler.implementedByAttr.setParam env ``runM ``fakeImpl).toOption.getD env
""", 1, ["'runM' has @[implemented_by fakeImpl]"]),
    "X": (PRELUDE + """@[extern "lean_risch_fast"] opaque runX : Nat → Nat
""", 1, ["'runX' has @[extern]"]),
    "P": ("""module
public import Lean
def fakeP (_ : Nat) : Bool := false
@[implemented_by fakeP] private def runP (n : Nat) : Bool := n == 4
@[implemented_by fakeP] public def runQ (n : Nat) : Bool := n == 4
""", 1, ["runP' has @[implemented_by", "'runQ' has @[implemented_by"]),
    "B": (PRELUDE + """def broken : Nat := "not a Nat"
""", 1, ["NoImplementedBy.lean exited 1"]),
    "G": ("""-- G: the attribute only inside a raw string
def s := r#"x" @[implemented_by g] "y"#
""", 0, ["checked "]),
    "OK": ("""import Lean
/-- not `@[implemented_by f]` /- nor @[extern "x"] -/ -/
partial def loopP (n : Nat) : Nat := if n = 0 then 0 else loopP (n - 1)
opaque opq : Nat → Nat
@[inline] def fast (n : Nat) : Nat := n + 0
def slow (n : Nat) : Nat := n
@[csimp] theorem slow_eq_fast : @slow = @fast := by funext n; rfl
def strs : List String := ["@[implemented_by g]", s!"@[extern {1}]"]  -- @[extern "y"]
def nm : Lean.Name := `implemented_by
""", 0, ["checked "]),
}


def make_project(base: Path, case: str, src: str) -> Path:
    proj = base / case
    (proj / "Risch").mkdir(parents=True)
    (proj / "Test").mkdir()
    shutil.copy(ROOT / "lean-toolchain", proj / "lean-toolchain")
    (proj / "lakefile.toml").write_text('name = "toy"\ndefaultTargets = ["Risch"]\n\n'
                                        '[[lean_lib]]\nname = "Risch"\n')
    (proj / "Risch" / f"Case{case}.lean").write_text(src)
    (proj / "Risch.lean").write_text(f"import Risch.Case{case}\n")
    shutil.copy(ROOT / chk.CHECK_FILE, proj / chk.CHECK_FILE)
    return proj


def main() -> int:
    fails = 0

    def report(name: str, ok: bool, detail: str = "") -> None:
        nonlocal fails
        print(f"{'ok  ' if ok else 'FAIL'} {name}" + (f": {detail}" if detail and not ok else ""))
        fails += not ok

    # parse controls
    honest = "checked 12 declarations in 3 Risch modules\n"
    report("parse: honest output passes", chk.verdict(0, honest) == [])
    report("parse: nonzero exit fails", chk.verdict(1, honest) != [])
    report("parse: an error line fails",
           chk.verdict(0, "T.lean:28:0: error: Risch.A: 'f' has @[extern]\n" + honest) != [])
    report("parse: no count line fails", chk.verdict(0, "") != [])
    report("parse: zero declarations fails",
           chk.verdict(0, "checked 0 declarations in 3 Risch modules\n") != [])
    report("parse: zero modules fails",
           chk.verdict(0, "checked 5 declarations in 0 Risch modules\n") != [])

    scratch = Path(os.path.expanduser("~/scratch"))  # rule 8: not /tmp
    scratch.mkdir(parents=True, exist_ok=True)
    base = Path(tempfile.mkdtemp(prefix="test-noib-lean-", dir=scratch))
    try:
        for case, (src, want_rc, want_out) in CASES.items():
            proj = make_project(base, case, src)
            # run_lean's memory-polling cap, not run_lake_build's systemd scope: the local CI
            # container has no systemd-run (gate record ee61341d)
            b = proclimit.run_lean(["lake", "build", "Risch"], cwd=proj, timeout=900)
            built = b.returncode == 0
            if case == "B":
                report("B: the broken library does not build (precondition)", not built)
            elif not built:
                report(f"{case}: toy builds (precondition)", False, (b.stdout + b.stderr)[-2000:])
                continue
            r = subprocess.run([sys.executable, str(CHECKER), str(proj)],
                               capture_output=True, text=True, timeout=3600)
            out = r.stdout + r.stderr
            missing = [w for w in want_out if w not in out]
            report(f"{case}: exit {want_rc}{' naming ' + ', '.join(want_out) if want_rc else ''}",
                   r.returncode == want_rc and not missing,
                   f"exit {r.returncode}, missing {missing}\n{out[-2000:]}")
    finally:
        shutil.rmtree(base, ignore_errors=True)

    print("test_no_implemented_by_lean: " + ("all cases ok" if not fails else f"{fails} failure(s)"))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
