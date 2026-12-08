"""Self-test of scripts/mutate_common.py, with negative controls (rule 9).

Usage: python3 scripts/test_mutate_common.py [--scope fast|full]   (from the repository root;
needs `lake env lean`)

Scope (lead, 2026-11-19): `full` (the default) runs every case. `fast` skips exactly the slow
timeout cases, SLOW_CASES (t1-t9 and s3; about 644 s of the 804 s idle run), and runs all the
others. scripts/ci_local.sh chooses `fast` only when the commit changes, against its first parent,
none of MUTATE_SELFTEST_PATHS there (this harness, this self-test, scripts/proclimit.py), and
passes the scope in RISCH_MUTATE_SELFTEST_SCOPE, which ci.yml's step reads (unset on GitHub:
`full`). The first line printed names the scope (ci_local.sh checks it against its decision), and
the case IDs are checked at the end: `full` must have run every SLOW_CASES ID, `fast` none of them
(a failure otherwise), so a renamed or moved slow case cannot silently drop out of either scope.

Rule 13, the memory cap (lead, 2026-11-21; m1-m7, both scopes: each capped compile is killed
within seconds): m1 a mutant that allocates without bound (`#guard` over a 400-million-cell list)
is `MEMORY` at `--memory-max 3072`, exit 1 unlisted, exit 0 listed under `memory` (strict), and
leaves no process; m2 control: it also hits a cap twice as large (unbounded growth, not just over
the first cap); m3 a BASE over the cap (64 MB) stops the run, exit 2; m4 malformed `--memory-max`
(0, -5, abc, 1.5, missing): exit 2 before any compile; m5 rule 9: a memory listing on a caught
mutant and on a survivor is stale (strict: exit 1), a key naming no mutant is an orphan, and an
empty reason or a key also listed as inconclusive is a spec error; m6 positive control: an ordinary
spec under the default 16384 MB cap; m7 the proofs-on mode's `MEMORY`, exit 1.

Rule 14, crashed compiles (lead, 2026-12-08; c1-c7, both scopes: each crash takes seconds): the
toy draft gains `deep` (non-tail recursion) and `g n := if f 2 then n == 0 else deep 10^8 == 0`,
tested by `#guard g 0`; the mutant `n % 2 == 1` fails `#guard f 2` and sends `g 0` into `deep`,
which aborts the interpreter (exit 134; the guard failure printed before it is lost). c1 unlisted:
`CRASHED (exit 134)` with the output's head and tail (`deep recursion`), not caught, exit 1 with
and without `--strict-listings`; c2 listed under `crashed`: accepted (strict); c3 a crashed BASE
stops the run, exit 2; c4 rule 9: a crashed listing on a caught mutant and on a survivor is stale
(strict: exit 1), a key naming no mutant an orphan; c5 spec errors: an empty reason, a key also
listed under memory; c6 the proofs-on mode's CRASHED, exit 1; c7 negative control: with
RISCH_MUTATE_NO_CRASH=1 the same mutant is counted as before, `0 #guard failures, 0 other errors
-> SURVIVES` (the 2026-12-08 report), so c1 exercises the new path.

A toy draft `def f (n : Nat) : Bool := n % 2 == 0` with a proved helper whose proof depends on
`f`'s exact form, and tests with `#guard`s. The checks:
- a mutant caught by a guard is reported `caught`;
- a mutant that only breaks the helper's proof is reported as a survivor (the re-review M-1
  failure mode), so the harness's `sorry` of helpers is doing its job;
- a pattern occurring twice is a harness error (exit 2);
- (helper proof forms, lead, 2026-11-25) h1-h6: a helper proved by tactics, in term mode (same line
  or next line, after a statement `let`), by equations, by tactics after a statement `match` whose
  arms are `|` lines (not equations), or by equations after a bracketed `match` is sorried in
  place, the theorem after it kept;
  compiled, a mutant that breaks only the helper survives with 0 other errors (the old search for
  the next `:= by` kept the helper's proof: 1 other error); h7 negative controls: a `where` proof
  (structure instance or auxiliary declaration) or no proof is a harness error (exit 2) before any
  compile; h8: a helper declared twice, or not at all, likewise;
- a BASE with a failing guard stops before any mutant (exit 2);
- an equivalent mutant listed in the spec gives exit 0; unlisted, exit 1;
- (rule 7, 2026-11-12) a survivor listed under `required` with a declared statement and a
  hypothesis gives exit 0 and is printed as required; spec errors give exit 2 before any compile:
  an undeclared statement, a statement named only in a comment, an empty hypothesis, a key in both
  `equivalent` and `required`;
- the summary counts a caught mutant as caught even when it is also listed as equivalent;
- (rule 9, 2026-11-18) a caught mutant listed as equivalent, required or (proofs on) a
  prop_survivor is printed as a STALE LISTING; a listed key naming no mutant is an orphan listing;
  both warn with exit 0 by default and give exit 1 with `--strict-listings`; controls: an honest
  listed survivor and an unlisted caught mutant give no warning and exit 0 under the flag; a
  harness error still gives exit 2 with a stale listing; keys match exactly (listing `A`, mutant
  `A1`: `A` is an orphan, `A1` is not stale);
- (rule 8, proofs-on mode, 2026-11-16) a Prop mutant whose only effect is to break a proof is
  `caught (proofs on)` (proofs are kept in this mode, the helper included); a Prop mutant that
  breaks nothing is a survivor (exit 1), or a listed one (exit 0); a proofs-on BASE with a broken
  proof stops (exit 2), even when the executable BASE (helpers `sorry`'d) is clean; a pattern twice
  is a harness error (exit 2); without `prop_mutants` no proofs-on table is printed.
- (rule 10, library drafts, 2026-11-18) two toy modules (B imports A) under a private root: as a
  draft list, BASE is clean and a mutant of A is caught through B's tests; the BASE text has the
  shared import once, at the top, without the import of the listed A, and the bodies in order;
  B alone (A not listed) keeps its import of A and fails at BASE (exit 2); an empty list is a spec
  error; an import in a comment is not an import line. Test files with imports (lead,
  2026-11-18; toy library MutT built with lake, C imports B, D unrelated): 1 an unrelated module
  and Std are kept; 2 an import of a listed module is dropped; 3 an import downstream of a listed
  module is exit 2 with the chain named, before any compile; 4 `import Risch` (this repository)
  with a listed Risch module, likewise; 5 a draft file's own downstream import, likewise;
  6 a single-file draft's test file with an import is still a spec error; 7 negative control:
  with the check off (RISCH_MUTATE_NO_CHAIN_CHECK=1), case 3 fails at BASE, while an unrelated
  import with the check off is clean. Negative control (the 0022/0028R failure mode): a draft that imports a library
  and redeclares one of its names fails at BASE (exit 2).
- (rule 11, timeouts, lead 2026-11-19; limits robust under load, 2026-11-19: `--timeout` 60 s
  where a compile must finish or BASE must count as fast, 24 s against an 8 s `IO.sleep` where BASE
  must count as slow, 120 s for t4's forgery (it imports Lean), 8 s only where nothing has to
  finish; about a 15x slowdown tolerated) t1 a fast BASE and a mutant that
  hangs in the tests (`#guard k 0` reaching a `partial def` loop): `caught (timeout)`, with the
  warning, exit 0 in both modes, and no process left naming the mutant's file (control: the /proc
  scan finds a live process naming a marker); t2 a slow BASE (`IO.sleep`, wall-clock): the same
  mutant is inconclusive, exit 1 in both modes; t3 listed under `inconclusive`: accepted, exit 0
  under `--strict-listings`; t4 the forgery: a tactic loop (`run_tac` with `while true`) in the
  draft, with a fast BASE: the draft alone also times out, so inconclusive, never caught; t5 a
  mutant that fails two guards before hanging (slow BASE): inconclusive, 0 caught (partial output
  ignored); t6 a stale inconclusive listing (warning; exit 1 under the flag) and an orphan one;
  t7 spec errors: an empty reason, a key also equivalent, a prop key also a prop_survivor; t8 a
  BASE that times out: exit 2; t9 the proofs-on mode: fast BASE caught (timeout), slow BASE
  inconclusive unlisted (exit 1) and listed (exit 0).
- (rule 12, library drafts' proofs sorried, lead 2026-11-19) s1 a mutant that breaks only a
  library proof: survives with 0 other errors in the executable phase, caught in the proofs-on
  mode; s2 negative control: with RISCH_MUTATE_KEEP_PROOFS=1 the same mutant shows 1 other error;
  s3 a mutant that makes a library proof's tactic loop (through a macro): the executable phase
  finishes, the proofs-on mode gives a rule-11 verdict (inconclusive: the draft alone hangs);
  s4 the forms: tactic block, term, same-line `by`, attribute and modifier, an autoParam in the
  statement, a parenthesized `let … :=` in the statement, `example`, and `:=` in a docstring, a
  comment and a multi-line string are handled; and (2026-11-19, found on 0023's 16 Jac modules)
  a bare `haveI … :=` and a bare `let … :=` in the statement (10 sorried); equation-style
  proofs, also one with a `:=` inside its equations, and `where` proofs are kept and listed; BASE clean; s5 control: rule 10's library case gives the same verdicts
  with the rule on and off; s6 control: a single-file draft's non-helper proof is kept; s7 a
  pattern only inside a sorried proof: PATTERN COUNT 0, exit 2, noted as a proofs-on case;
  s8 (2026-11-20, found on 0030's `WF.init`) a structure-instance proof (`theorem … : T where
  a := …` with two fields) is cut from its `where` to `:= sorry`, BASE clean; controls: an
  identifier `somewhere` does not start a cut, `where` in a comment and a string is ignored, a
  `:= … where aux` proof is still kept and listed.
- (rule 10, per-file sections, lead 2026-11-19; found on 0027's 62-module draft) w1 file A's
  top-level `open P` would make file B's `X` (meant as `Q.X`) ambiguous: BASE clean, the mutant
  caught; w2 negative control: with RISCH_MUTATE_NO_SECTIONS=1 the same spec's BASE is not clean,
  exit 2; w3 a `variable (n : Nat)` in A would capture B's constant `n`: clean, and not clean
  with the sections off; w4 a file ending inside `namespace MutW`, `noncomputable section` and
  `namespace Inner` (plus a dotted `namespace A.B` closed as `end B`, `end A`, an anonymous
  `section` closed, and `end`/`namespace` inside comments and strings): the open scopes are
  closed innermost first before the wrapper's `end` (`end Inner`, `end`, `end MutW`), BASE clean,
  and not clean with the closers off (RISCH_MUTATE_NO_SECTIONS=noclose); w5 control: a file that closes its own scopes gets no
  extra `end`; w6 control: a single-file draft is unchanged (no wrapper).
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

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


# rule 10: two toy library modules (B imports A) under a private root, importing only core Std
LIB_A = """import Std.Data.HashMap.Basic

namespace MutT
def f (n : Nat) : Bool := n % 2 == 0
end MutT
"""
LIB_B = """import Std.Data.HashMap.Basic
import MutT.A

namespace MutT
def g (n : Nat) : Bool := f (n + 1)

theorem g_spec : g 1 = true := by
  rfl
end MutT
"""
LIB_TESTS = """#guard MutT.g 1
#guard !MutT.g 2
"""
# the 0022/0028R failure mode: a draft imports a library and redeclares one of its names
CLASH = """import Std.Data.HashMap.Basic

namespace Std
structure HashMap where
  x : Nat
end Std
"""
LAST_BASE = ""
FAST_S3 = ["--timeout", "60"]  # rule 12's s3: as timeout_cases' FAST (robust under load)
# rule 11, timeouts: `k 0` hangs when `f 2` is false or when `n == 0` becomes `loop n`; the draft
# alone (no tests) never evaluates `loop`
DRAFT_T = DRAFT + """
partial def loop (n : Nat) : Bool := loop (n + 1)

def k (n : Nat) : Bool := if f 2 then n == 0 else loop n
"""
TESTS_T = TESTS + "#guard k 0\n"
SLOW = "#eval (IO.sleep 8000 : IO Unit)\n"  # a slow BASE: at least 8 s wall-clock, whatever the load
# the tactic-loop forgery: a mutant that hangs while the draft elaborates (rule 4 never counts it)
FORGE = """import Lean

def f (n : Nat) : Bool := n % 2 == 0

open Lean Elab Tactic in
theorem t : True := by
  trivial
"""
# test imports in library-draft mode (lead, 2026-11-18): C imports B (so is downstream of A),
# D is unrelated; built as the toy library MutT
LIB_C = """import MutT.B

namespace MutT
def h : Bool := g 3
end MutT
"""
LIB_D = """import Std.Data.HashMap.Basic

namespace MutT
def d0 : Nat := 7
end MutT
"""
LAKEFILE = """name = "mutt"

[[lean_lib]]
name = "MutT"
globs = ["MutT.+"]
"""


def run(spec, files, args=(), own_root=False, build=False, env=None):
    """Run the harness on `files` in a fresh scratch directory. own_root: that directory is also
    `--root` (rule 10's module names), with this repository's lean-toolchain, and the BASE file is
    kept in LAST_BASE. build: a lakefile for the toy library MutT, built first, so test files can
    import its modules. env: extra environment variables for the harness."""
    global LAST_BASE
    scratch = Path(os.path.expanduser("~/scratch"))  # rule 8: not /tmp
    scratch.mkdir(parents=True, exist_ok=True)
    d = Path(tempfile.mkdtemp(prefix="test-mutate-", dir=scratch))
    try:
        for name, text in files.items():
            (d / name).parent.mkdir(parents=True, exist_ok=True)
            (d / name).write_text(text)
        (d / "spec.json").write_text(json.dumps(spec))
        extra = []
        if own_root:
            shutil.copy("lean-toolchain", d / "lean-toolchain")
            extra = ["--root", str(d), "--keep", str(d / "keep")]
        if build:
            (d / "lakefile.toml").write_text(LAKEFILE)
            b = proclimit.run_lean(["lake", "build", "MutT"], cwd=d)
            if b.returncode:
                return -1, "toy build failed:\n" + b.stdout + b.stderr
        p = subprocess.run([sys.executable, str(Path("scripts/mutate_common.py").resolve()),
                            str(d / "spec.json"), *args, *extra], capture_output=True, text=True,
                           cwd=d if own_root else None, env={**os.environ, **(env or {})})
        kept = d / "keep" / "BASE.lean"
        LAST_BASE = kept.read_text() if own_root and kept.exists() else ""
        return p.returncode, p.stdout
    finally:
        shutil.rmtree(d, ignore_errors=True)


def procs_naming(marker):
    """PIDs whose command line contains `marker` (a mutant's file name), from /proc."""
    found = []
    for d in Path("/proc").iterdir():
        if d.name.isdigit():
            try:
                if marker.encode() in (d / "cmdline").read_bytes():
                    found.append(int(d.name))
            except OSError:
                pass
    return found


def timeout_cases(chk):
    """Rule 11 (lead, 2026-11-19); failures are counted by `chk`."""
    S = ["--strict-listings"]
    base = {"draft": "D.lean", "tests": ["T.lean"], "helpers": ["f_helper"]}
    fast = {"D.lean": DRAFT_T, "T.lean": TESTS_T}
    slow = {"D.lean": DRAFT_T, "T.lean": SLOW + TESTS_T}
    hang = [{"name": "Q7hang k loops", "old": "then n == 0", "new": "then loop n"}]
    # limits robust under load (2026-11-19; a gate under load failed t9 at --timeout 8): a toy
    # compile (`lake env lean` in the repository root) takes about 1 s idle, 16 s on a core shared
    # with 19 busy processes. FAST where a compile must finish, or BASE must count as fast (under a
    # quarter: 15 s); SLOW_LIM against SLOW's 8 s sleep (BASE at least 8 s, so at least a quarter
    # of 24 s, with 16 s of headroom below the limit): both hold up to a slowdown of about 15x.
    # T8 only where no compile has to finish (spec errors; a BASE that loops forever)
    FAST, SLOW_LIM, T8 = ["--timeout", "60"], ["--timeout", "24"], ["--timeout", "8"]
    # the forgery imports Lean (about 1.4 s idle): its BASE must stay fast, so a quarter is 30 s
    FORGE_LIM = ["--timeout", "120"]
    # 1 a fast BASE and a mutant that hangs in the tests: caught (timeout), warned, exit 0
    rc, out = run({**base, "mutants": hang}, fast, FAST)
    chk("t1: fast BASE, hanging mutant: caught (timeout), warned", (
        "-> caught (timeout: the draft alone finished" in out
        and "1 caught by a timeout ['Q7hang']" in out
        and "WARNING: 1 mutants caught only by a timeout ['Q7hang']" in out, rc), (True, 0))
    chk("t1: the timed-out compile left no process behind", procs_naming("Q7hang.lean"), [])
    rc, out = run({**base, "mutants": hang}, fast, FAST + S)
    chk("t1: the same under --strict-listings (the warning keeps exit 0)",
        ("caught (timeout" in out, rc), (True, 0))
    # control of the process check: it does see a live process naming the marker
    p = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)", "Q7ctl.lean"])
    try:
        chk("t1 control: the process scan finds a live process", procs_naming("Q7ctl.lean"),
            [p.pid])
    finally:
        p.kill()  # by PID: the process this test started
        p.wait()
    # 2 a slow BASE (at least a quarter of the limit): inconclusive, exit 1 in both modes
    for flag, tag in (([], "default"), (S, "strict")):
        rc, out = run({**base, "mutants": hang}, slow, SLOW_LIM + flag)
        chk(f"t2: slow BASE, timed-out mutant: inconclusive, exit 1 ({tag})", (
            "-> INCONCLUSIVE (timeout: BASE took" in out
            and "1 unlisted inconclusive ['Q7hang']" in out and "caught by a timeout []" in out,
            rc), (True, 1))
    # 3 the same, listed: accepted
    rc, out = run({**base, "mutants": hang, "inconclusive": {"Q7hang": "the slow BASE"}}, slow,
                  SLOW_LIM + S)
    chk("t3: a listed inconclusive timeout is accepted (strict)", (
        "-> inconclusive (timeout: BASE took" in out and "(listed: the slow BASE)" in out
        and "WARNING" not in out, rc), (True, 0))
    # 4 the forgery: a fast BASE and a mutant that hangs in the draft's elaboration (a tactic
    # loop): the draft alone also times out, so inconclusive, never caught
    forge = [{"name": "Q8tac tactic loop", "old": "  trivial",
              "new": "  run_tac (do while true do pure ())\n  trivial"}]
    rc, out = run({"draft": "D.lean", "tests": ["T.lean"], "mutants": forge},
                  {"D.lean": FORGE, "T.lean": TESTS}, FORGE_LIM)
    chk("t4: forgery: a tactic loop in the draft is inconclusive, not caught", (
        "-> INCONCLUSIVE (timeout: the draft alone also timed out" in out
        and "caught (timeout" not in out, rc), (True, 1))
    chk("t4: the draft-alone compile left no process behind",
        procs_naming("Q8tac-DRAFT-ONLY.lean") + procs_naming("Q8tac.lean"), [])
    # 5 partial output is ignored: a mutant that fails two guards and then hangs, slow BASE
    flip = [{"name": "Q9flip parity flipped, then k loops", "old": "n % 2 == 0",
             "new": "n % 2 == 1"}]
    rc, out = run({**base, "mutants": flip}, slow, SLOW_LIM)
    chk("t5: a guard failure before the timeout does not make it caught", (
        "-> INCONCLUSIVE (timeout" in out and "summary: 0 caught" in out, rc), (True, 1))
    # 6 rule 9: a stale inconclusive listing (the mutant finishes and is caught), an orphan
    mA = [{"name": "A parity flipped", "old": "n % 2 == 0", "new": "n % 2 == 1"}]
    for flag, want in (([], 0), (S, 1)):
        rc, out = run({**base, "mutants": mA, "inconclusive": {"A": "stale"}},
                      {"D.lean": DRAFT, "T.lean": TESTS}, FAST + flag)
        chk(f"t6: a stale inconclusive listing ({'strict' if flag else 'default'})", (
            "caught (STALE LISTING: listed as inconclusive)" in out, rc), (True, want))
    rc, out = run({**base, "mutants": mA, "inconclusive": {"Z": "no such mutant"}},
                  {"D.lean": DRAFT, "T.lean": TESTS}, FAST + S)
    chk("t6: an orphan inconclusive listing (strict)", (
        "1 orphan listings ['inconclusive:Z']" in out, rc), (True, 1))
    # 7 spec errors, before any compile
    for name, extra in (("an empty reason", {"inconclusive": {"Q7hang": " "}}),
                        ("also equivalent", {"inconclusive": {"Q7hang": "x"},
                                             "equivalent": {"Q7hang": "y"}}),
                        ("prop: also a prop_survivor", {"prop_inconclusive": {"P1": "x"},
                                                        "prop_survivors": {"P1": "y"}})):
        rc, out = run({**base, "mutants": hang, **extra}, fast, T8)
        chk(f"t7: spec error: {name}", ("spec error" in out and "BASE" not in out, rc), (True, 2))
    # 8 BASE itself times out: exit 2
    rc, out = run({**base, "mutants": hang}, {"D.lean": DRAFT_T, "T.lean": TESTS + "#guard loop 0\n"},
                  T8)
    chk("t8: a BASE that times out stops the run", ("timed out after" in out
        and "stop (exit 2)" in out and "Q7hang" not in out, rc), (True, 2))
    # 9 the proofs-on mode: fast BASE caught (timeout); slow BASE unlisted, then listed
    phang = [{"name": "P5hang k loops", "old": "then n == 0", "new": "then loop n"}]
    rc, out = run({**base, "mutants": [], "prop_mutants": phang}, fast, FAST)
    chk("t9: proofs on, fast BASE: caught (proofs on) (timeout), warned", (
        "-> caught (proofs on) (timeout: the draft alone finished" in out
        and "WARNING: 1 mutants caught only by a timeout ['prop:P5hang']" in out, rc), (True, 0))
    rc, out = run({**base, "mutants": [], "prop_mutants": phang}, slow, SLOW_LIM)
    chk("t9: proofs on, slow BASE, unlisted: inconclusive, exit 1", (
        "-> INCONCLUSIVE (timeout: BASE took" in out, rc), (True, 1))
    rc, out = run({**base, "mutants": [], "prop_mutants": phang,
                   "prop_inconclusive": {"P5hang": "slow"}}, slow, SLOW_LIM + S)
    chk("t9: proofs on, slow BASE, listed: accepted (strict)", (
        "(listed: slow)" in out and "WARNING" not in out, rc), (True, 0))


# rule 13, the memory cap: `f 2` evaluates a list of 400 million cells (several GB); the toy BASE's
# session (lake and lean, RSS summed as proclimit does) peaked at 1119 MB (measured 2026-11-21), so
# the cap is 3072 MB and the control's 6144 MB
MEM_MUT = [{"name": "Q10mem f allocates without bound", "old": "n % 2 == 0",
            "new": "(List.replicate (400000000 + n) 0).length == 0"}]
CAP = ["--memory-max", "3072"]


# rule 14, crashed compiles: `deep 10^8` overflows the interpreter's stack (exit 134, ~4 s)
DRAFT_C = DRAFT + """
def deep : Nat → Nat
  | 0 => 0
  | n + 1 => deep n + 1

def g (n : Nat) : Bool := if f 2 then n == 0 else deep 100000000 == 0
"""
TESTS_C = TESTS + "#guard g 0\n"
CRASH_MUT = [{"name": "Q11crash f flipped, g recurses deep", "old": "n % 2 == 0", "new": "n % 2 == 1"}]


def crash_cases(chk):
    """Rule 14 (lead, 2026-12-08); fast (each crash takes seconds), so both scopes run them."""
    S = ["--strict-listings"]
    base = {"draft": "D.lean", "tests": ["T.lean"], "helpers": ["f_helper"]}
    files = {"D.lean": DRAFT_C, "T.lean": TESTS_C}
    for flag in ([], S):
        rc, out = run({**base, "mutants": CRASH_MUT}, files, flag)
        chk(f"c1: an aborting mutant is CRASHED, unlisted, exit 1 ({'strict' if flag else 'default'})", (
            "Q11crash f flipped, g recurses deep: crashed after" in out
            and "-> CRASHED (exit 134)" in out and "    | " in out and "deep recursion" in out
            and "1 unlisted crashed ['Q11crash']" in out and "summary: 0 caught" in out
            and "0 unexplained survivors" in out and "-> SURVIVES" not in out, rc), (True, 1))
    rc, out = run({**base, "mutants": CRASH_MUT, "crashed": {"Q11crash": "aborts by design"}},
                  files, S)
    chk("c2: the same, listed under crashed: accepted (strict)", (
        "-> crashed (exit 134) (listed: aborts by design)" in out
        and "1 listed crashed ['Q11crash']" in out and "WARNING" not in out, rc), (True, 0))
    rc, out = run({**base, "mutants": CRASH_MUT},
                  {"D.lean": DRAFT_C.replace("n % 2 == 0", "n % 2 == 1"), "T.lean": TESTS_C})
    chk("c3: a crashed BASE stops the run", (
        "BASE (no mutation, helpers sorry'd): crashed (exit 134)" in out and "stop (exit 2)" in out
        and "Q11crash" not in out, rc), (True, 2))
    mA = [{"name": "A f constant false", "old": "n % 2 == 0", "new": "false && n == 0"}]  # caught
    mB = [{"name": "B helper-only", "old": "n % 2 == 0", "new": "n % 4 == 2"}]  # survives
    for flag, want in (([], 0), (S, 1)):
        rc, out = run({**base, "mutants": mA, "crashed": {"A": "stale"}},
                      {"D.lean": DRAFT, "T.lean": TESTS}, flag)
        chk(f"c4: a stale crashed listing on a caught mutant ({'strict' if flag else 'default'})", (
            "caught (STALE LISTING: listed as crashed)" in out and "1 stale listings ['A']" in out,
            rc), (True, want))
    rc, out = run({**base, "mutants": mB, "crashed": {"B": "stale"}},
                  {"D.lean": DRAFT, "T.lean": TESTS})
    chk("c4: a crashed listing on a survivor is stale", (
        "SURVIVES (STALE LISTING: listed as crashed)" in out and "1 stale listings ['B']" in out,
        rc), (True, 1))
    rc, out = run({**base, "mutants": mA, "crashed": {"Z": "no such mutant"}},
                  {"D.lean": DRAFT, "T.lean": TESTS}, S)
    chk("c4: an orphan crashed listing (strict)", ("1 orphan listings ['crashed:Z']" in out, rc),
        (True, 1))
    for name, extra in (("an empty reason", {"crashed": {"Q11crash": " "}}),
                        ("also memory", {"crashed": {"Q11crash": "x"},
                                         "memory": {"Q11crash": "y"}})):
        rc, out = run({**base, "mutants": CRASH_MUT, **extra}, files)
        chk(f"c5: spec error: crashed listing with {name}",
            ("spec error" in out and "BASE" not in out, rc), (True, 2))
    rc, out = run({**base, "mutants": [], "prop_mutants": [
        {**CRASH_MUT[0], "name": "P11crash f flipped, g recurses deep"}]}, files)
    chk("c6: proofs on: an aborting mutant is CRASHED, exit 1", (
        "P11crash f flipped, g recurses deep: crashed after" in out
        and "-> CRASHED (exit 134)" in out and "1 unlisted crashed ['P11crash']" in out, rc),
        (True, 1))
    rc, out = run({**base, "mutants": CRASH_MUT}, files, env={"RISCH_MUTATE_NO_CRASH": "1"})
    chk("c7: negative control: rule 14 off, the crash is counted as before (SURVIVES)", (
        "Q11crash f flipped, g recurses deep: 0 #guard failures, 0 other errors -> SURVIVES" in out,
        rc), (True, 1))


def memory_cases(chk):
    """Rule 13 (lead, 2026-11-21); fast (each capped compile is killed within seconds), so both
    scopes run them. Failures are counted by `chk`."""
    S = ["--strict-listings"]
    base = {"draft": "D.lean", "tests": ["T.lean"], "helpers": ["f_helper"]}
    files = {"D.lean": DRAFT, "T.lean": TESTS}
    # 1 a mutant that allocates without bound: MEMORY, unlisted exit 1, listed exit 0; nothing left
    rc, out = run({**base, "mutants": MEM_MUT}, files, CAP)
    chk("m1: an unbounded mutant hits the cap: MEMORY, unlisted, exit 1", (
        "memory cap (rule 13): 3072 MB per compile" in out
        and "Q10mem f allocates without bound: -> MEMORY (hit the 3072 MB cap" in out
        and "1 unlisted memory ['Q10mem']" in out and "summary: 0 caught" in out, rc), (True, 1))
    chk("m1: the capped compile left no process behind", procs_naming("Q10mem.lean"), [])
    rc, out = run({**base, "mutants": MEM_MUT, "memory": {"Q10mem": "allocates by design"}},
                  files, CAP + S)
    chk("m1: the same, listed under memory: accepted (strict)", (
        "-> memory (hit the 3072 MB cap" in out and "(listed: allocates by design)" in out
        and "1 listed memory ['Q10mem']" in out and "WARNING" not in out, rc), (True, 0))
    # 2 control: its growth is unbounded, not just over 3072 MB: it also hits twice that cap
    rc, out = run({**base, "mutants": MEM_MUT}, files, ["--memory-max", "6144"])
    chk("m2 control: the mutant also hits a cap twice as large", (
        "-> MEMORY (hit the 6144 MB cap" in out, rc), (True, 1))
    # 3 BASE over the cap: exit 2 before any mutant
    rc, out = run({**base, "mutants": MEM_MUT}, files, ["--memory-max", "64"])
    chk("m3: a BASE over the cap stops the run", (
        "hit the 64 MB memory cap" in out and "stop (exit 2)" in out and "Q10mem" not in out,
        rc), (True, 2))
    # 4 malformed --memory-max: exit 2 before any compile
    for v in ("0", "-5", "abc", "1.5"):
        rc, out = run({**base, "mutants": MEM_MUT}, files, ["--memory-max", v])
        chk(f"m4: --memory-max {v} is a harness error", (
            "needs a positive integer" in out and "BASE" not in out, rc), (True, 2))
    rc, out = run({**base, "mutants": MEM_MUT}, files, ["--memory-max"])
    chk("m4: --memory-max without a value is a harness error", (
        "needs a positive integer" in out, rc), (True, 2))
    # 5 rule 9: a stale memory listing (the mutant is caught by a guard), an orphan; spec errors
    mA = [{"name": "A parity flipped", "old": "n % 2 == 0", "new": "n % 2 == 1"}]
    for flag, want in (([], 0), (S, 1)):
        rc, out = run({**base, "mutants": mA, "memory": {"A": "stale"}}, files, CAP + flag)
        chk(f"m5: a stale memory listing ({'strict' if flag else 'default'})", (
            "caught (STALE LISTING: listed as memory)" in out, rc), (True, want))
    mB = [{"name": "B helper-only", "old": "n % 2 == 0", "new": "n % 4 == 2"}]  # survives
    rc, out = run({**base, "mutants": mB, "memory": {"B": "stale"}}, files, CAP)
    chk("m5: a memory listing on a survivor is stale", (
        "SURVIVES (STALE LISTING: listed as memory)" in out and "1 stale listings ['B']" in out,
        rc), (True, 1))
    rc, out = run({**base, "mutants": mA, "memory": {"Z": "no such mutant"}}, files, CAP + S)
    chk("m5: an orphan memory listing (strict)", ("1 orphan listings ['memory:Z']" in out, rc),
        (True, 1))
    for name, extra in (("an empty reason", {"memory": {"Q10mem": " "}}),
                        ("also inconclusive", {"memory": {"Q10mem": "x"},
                                               "inconclusive": {"Q10mem": "y"}})):
        rc, out = run({**base, "mutants": MEM_MUT, **extra}, files, CAP)
        chk(f"m5: spec error: memory listing with {name}",
            ("spec error" in out and "BASE" not in out, rc), (True, 2))
    # 6 positive control: an ordinary spec is unchanged under the default cap
    rc, out = run({**base, "mutants": mA}, files)
    chk("m6: an ordinary spec under the default cap (16384 MB)", (
        "memory cap (rule 13): 16384 MB per compile" in out and "-> caught" in out
        and "0 unlisted memory []" in out, rc), (True, 0))
    # 7 the proofs-on mode: the same mutant as a Prop-mode mutant
    rc, out = run({**base, "mutants": [], "prop_mutants": [
        {**MEM_MUT[0], "name": "P10mem f allocates without bound"}]}, files, CAP)
    chk("m7: proofs on: an unbounded mutant is MEMORY, exit 1", (
        "P10mem f allocates without bound: -> MEMORY (hit the 3072 MB cap" in out
        and "1 unlisted memory ['P10mem']" in out, rc), (True, 1))


# rule 12: a library module whose only proof depends on `p`'s exact form, which no guard sees
LIB_S = """namespace MutT
def p (n : Nat) : Nat := n + 1

theorem p_one : p 1 = 2 := by
  rfl
end MutT
"""
# rule 12: the proof forms (a multi-line string with `:=` and a column-0 `theorem` inside it)
LIB_F = """import Lean

namespace MutT
def p (n : Nat) : Nat := n + 1

/-- a docstring with := inside -/
theorem p_tac : p 1 = 2 := by
  rfl

theorem p_term : p 1 = 2 := rfl

theorem p_same : p 1 = 2 := by rfl

@[simp] private theorem p_attr : p 2 = 3 := by
  rfl

theorem p_auto (n : Nat) (_h : n = n := by rfl) : p n = n + 1 := by
  rfl

-- a comment with := inside
theorem p_paren : (let x := 1; p x = 2) := by
  rfl

example : p 0 = 1 := by
  decide

theorem p_eqn : ∀ n : Nat, p n = n + 1
  | 0 => rfl
  | _ + 1 => rfl

theorem p_eqn2 : ∀ n : Nat, p n = n + 1
  | 0 => by
    obtain ⟨h1, _⟩ := (⟨rfl, trivial⟩ : p 0 = 1 ∧ True)
    exact h1
  | _ + 1 => rfl

theorem p_have (n : Nat) (hn : 0 < n) :
    haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    p n = n + 1 := by
  rfl

theorem p_let : let x := 1; p x = 2 := by
  intro x
  rfl

theorem p_where : p 3 = 4 := aux
  where aux : p 3 = 4 := rfl

def s : String := "a string with := and
theorem fake : True := trivial"

macro "my_tac" : tactic => `(tactic| trivial)

theorem p_mac : True := by
  my_tac
end MutT
"""
# rule 12: a structure-instance proof (`theorem … : T where f := …`, 0030's `WF.init`), with
# controls: an identifier containing `where`, `where` in a comment and a string, a `:= … where`
LIB_I = """namespace MutT
def p (n : Nat) : Nat := n + 1

structure Two (n : Nat) : Prop where
  a : p n = n + 1
  b : 0 < p n

-- a comment: theorem c : Two 0 where
theorem two_inst (n : Nat) : Two n where
  a := rfl
  b := Nat.succ_pos n

def somewhere (n : Nat) : Nat := n

theorem p_somewhere : somewhere (p 0) = 1 := by
  rfl

theorem p_where2 : p 3 = 4 := aux
  where aux : p 3 = 4 := rfl

def s : String := "theorem t : Two 0 where"
end MutT
"""


# rule 10's per-file sections: A's top-level `open P` and `variable (n : Nat)` must not reach B
LIB_WA = """namespace P
def X : Nat := 1
end P
namespace Q
def X : Nat := 2
end Q
open P
def a : Nat := X

variable (n : Nat)
def va : Nat := n + 1
"""
LIB_WB = """import MutW.A
open Q
def b : Nat := X

def n : Nat := 5
def vb : Nat := n
"""
# a file that leaves scopes open at its end (closed implicitly when compiled alone)
LIB_WC = """import MutW.A
/- in a comment:
namespace Fake
-/
section
def c0 : Nat := 1
end
namespace A.B
def c1 : Nat := 2
end B
end A
def s : String := "in a string:
namespace Str"
namespace MutW
noncomputable section
namespace Inner
def c : Nat := b + 1
"""
# a file that closes its own scopes
LIB_WD = """import MutW.C
namespace MutW
def d : Nat := Inner.c + 1
end MutW
"""


def section_cases(chk):
    """Rule 10's per-file sections (lead, 2026-11-19); failures are counted by `chk`."""
    off = {"RISCH_MUTATE_NO_SECTIONS": "1"}
    wfiles = {"MutW/A.lean": LIB_WA, "MutW/B.lean": LIB_WB,
              "T.lean": "#guard a == 1\n#guard b == 2\n#guard va 1 == 2\n#guard vb == 5\n"}
    wspec = {"draft": ["MutW/A.lean", "MutW/B.lean"], "tests": ["T.lean"],
             "mutants": [{"name": "W1 b", "old": "def b : Nat := X", "new": "def b : Nat := X + 1"}]}
    clean = "BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors"
    rc, out = run(wspec, wfiles, own_root=True)
    chk("w1: A's `open P` and `variable` stay in A: BASE clean, the mutant caught", (
        clean in out and "W1 b: 1 #guard failures, 0 other errors -> caught" in out,
        LAST_BASE.count("\nsection\n"), rc), (True, 2, 0))
    rc, out = run(wspec, wfiles, own_root=True, env=off)
    chk("w2: negative control: sections off, BASE not clean (ambiguous X, captured n)", (
        "sections are OFF" in out and "BASE is not clean" in out and "W1" not in out, rc),
        (True, 2))
    vfiles = {**wfiles, "MutW/B.lean": LIB_WB.replace("open Q\ndef b : Nat := X\n",
                                                      "def b : Nat := Q.X\n")}
    vspec = {**wspec, "mutants": [{"name": "W3 vb", "old": "def vb : Nat := n",
                                   "new": "def vb : Nat := n + 1"}]}
    rc, out = run(vspec, vfiles, own_root=True)
    chk("w3: A's `variable (n : Nat)` does not capture B's constant n", (
        clean in out and "W3 vb: 1 #guard failures, 0 other errors -> caught" in out, rc),
        (True, 0))
    rc, out = run(vspec, vfiles, own_root=True, env=off)
    chk("w3: negative control: sections off, BASE not clean", (
        "BASE is not clean" in out, rc), (True, 2))
    sfiles = {**wfiles, "MutW/C.lean": LIB_WC, "MutW/D.lean": LIB_WD,
              "T.lean": wfiles["T.lean"] + "#guard MutW.Inner.c == 3\n#guard MutW.d == 4\n"
                        "#guard A.B.c1 == 2\n"}
    sspec = {**wspec, "draft": ["MutW/A.lean", "MutW/B.lean", "MutW/C.lean", "MutW/D.lean"],
             "mutants": [{"name": "W4 c", "old": "def c : Nat := b + 1",
                          "new": "def c : Nat := b + 2"}]}
    rc, out = run(sspec, sfiles, own_root=True)
    chk("w4: open scopes closed innermost first before the wrapper's end: BASE clean, caught", (
        clean in out and "W4 c: 2 #guard failures, 0 other errors -> caught" in out, rc),
        (True, 0))
    chk("w4: the closers, in order", (
        "def c : Nat := b + 1\n\nend Inner\nend\nend MutW\nend\n" in LAST_BASE,
        "end B\nend A\n" in LAST_BASE and "end A.B" not in LAST_BASE,
        "end Fake" not in LAST_BASE and "end Str" not in LAST_BASE), (True, True, True))
    chk("w5: control: a file that closes its own scopes gets no extra end", (
        "def d : Nat := Inner.c + 1\nend MutW\n\nend\n" in LAST_BASE), True)
    # B without its `open Q` (so the sections alone are not needed): only the closers matter
    rc, out = run(sspec, {**sfiles, "MutW/B.lean": vfiles["MutW/B.lean"]}, own_root=True,
                  env={"RISCH_MUTATE_NO_SECTIONS": "noclose"})
    chk("w4: negative control: the wrapper without the closers, BASE not clean", (
        "closers are OFF" in out and "BASE is not clean" in out, rc), (True, 2))
    rc, out = run({"draft": "D.lean", "tests": ["T.lean"], "mutants": []},
                  {"D.lean": DRAFT, "T.lean": TESTS}, own_root=True)
    chk("w6: control: a single-file draft is unchanged (no wrapper)", (
        LAST_BASE.startswith(DRAFT) and "\nsection\n" not in LAST_BASE, rc), (True, 0))


def sorry_cases(chk, lspec, lib, slow=True):
    """Rule 12 (lead, 2026-11-19); failures are counted by `chk`. slow=False skips s3."""
    keep = {"RISCH_MUTATE_KEEP_PROOFS": "1"}
    sfiles = {"MutT/S.lean": LIB_S, "T.lean": "#guard MutT.p 0 > 0\n"}
    flip = {"name": "S1 p shifted", "old": "def p (n : Nat) : Nat := n + 1",
            "new": "def p (n : Nat) : Nat := n + 2"}
    sspec = {"draft": ["MutT/S.lean"], "tests": ["T.lean"], "mutants": [flip]}
    # 1 a mutant that breaks only a library proof
    rc, out = run(sspec, sfiles, own_root=True)
    chk("s1: library proof sorried: the mutant survives with 0 other errors", (
        "proofs sorried (rule 12): 1; kept: []" in out
        and "S1 p shifted: 0 #guard failures, 0 other errors -> SURVIVES" in out, rc), (True, 1))
    rc, out = run({**sspec, "mutants": [], "prop_mutants": [{**flip, "name": "P1 p shifted"}]},
                  sfiles, own_root=True)
    chk("s1: the same mutant in the proofs-on mode is caught", (
        "P1 p shifted: 0 #guard failures, 1 other errors -> caught (proofs on)" in out, rc),
        (True, 0))
    # 2 negative control: the rule off
    rc, out = run(sspec, sfiles, own_root=True, env=keep)
    chk("s2: negative control: rule 12 off, the broken proof is an other error", (
        "rule 12 is OFF" in out and "proofs sorried" not in out
        and "S1 p shifted: 0 #guard failures, 1 other errors -> SURVIVES" in out, rc), (True, 1))
    # 3 a mutant that makes a library proof loop (through a macro the proof uses)
    loop = {"old": "`(tactic| trivial)", "new": "`(tactic| run_tac (do while true do pure ()))"}
    ffiles = {"MutT/F.lean": LIB_F, "T.lean": "#guard MutT.p 0 == 1\n"}
    fspec = {"draft": ["MutT/F.lean"], "tests": ["T.lean"],
             "mutants": [{**loop, "name": "H1 macro loops"}],
             "prop_mutants": [{**loop, "name": "P6 macro loops"}]}
    if slow:  # s3 is a slow case (SLOW_CASES)
        rc, out = run(fspec, ffiles, FAST_S3, own_root=True)
        chk("s3: a looping library proof: the executable phase finishes, proofs-on is inconclusive", (
            "H1 macro loops: 0 #guard failures, 0 other errors -> SURVIVES" in out
            and "P6 macro loops: timed out after" in out
            and "-> INCONCLUSIVE (timeout: the draft alone also timed out" in out, rc), (True, 1))
        chk("s3: no process left behind", procs_naming("P6.lean") + procs_naming("P6-DRAFT-ONLY.lean"),
            [])
    # 4 the forms
    rc, out = run({**fspec, "mutants": [], "prop_mutants": []}, ffiles, own_root=True)
    chk("s4: forms: 10 sorried, equations and where kept and listed, BASE clean", (
        "proofs sorried (rule 12): 10; kept: ['p_eqn (equations)', 'p_eqn2 (equations)', "
        "'p_where (where)']" in out
        and "BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors" in out, rc),
        (True, 0))
    chk("s4: forms: a bare haveI and a bare let in the statement, an equation's inner :=", (
        "haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩\n    p n = n + 1 := sorry" in LAST_BASE,
        "theorem p_let : let x := 1; p x = 2 := sorry" in LAST_BASE,
        "obtain ⟨h1, _⟩ := (⟨rfl, trivial⟩ : p 0 = 1 ∧ True)" in LAST_BASE), (True,) * 3)
    chk("s4: forms: the BASE text", (
        LAST_BASE.count(":= sorry") == 10, "(_h : n = n := by rfl) : p n = n + 1 := sorry" in LAST_BASE,
        "theorem p_paren : (let x := 1; p x = 2) := sorry" in LAST_BASE,
        "/-- a docstring with := inside -/\ntheorem p_tac" in LAST_BASE,
        "| 0 => rfl" in LAST_BASE, "where aux : p 3 = 4 := rfl" in LAST_BASE,
        "theorem fake : True := trivial\"" in LAST_BASE, "example : p 0 = 1 := sorry" in LAST_BASE),
        (True,) * 8)
    # 5 control: rule 10's library case, the same verdicts with the rule on and off
    verdicts = []
    for env in (None, keep):
        rc, out = run(lspec, lib, own_root=True, env=env)
        verdicts.append((rc, [l.split(" -> ")[1] for l in out.splitlines() if " -> " in l]))
    chk("s5: control: the same verdicts with rule 12 on and off", (verdicts[0] == verdicts[1],
        verdicts[0]), (True, (0, ["caught"])))
    # 6 control: single-file drafts are unchanged
    rc, out = run({"draft": "D.lean", "tests": ["T.lean"],
                   "mutants": [{"name": "B helper-only", "old": "n % 2 == 0", "new": "n % 4 == 2"}]},
                  {"D.lean": DRAFT, "T.lean": TESTS})
    chk("s6: control: a single-file draft's non-helper proof is kept", (
        "proofs sorried" not in out and "0 #guard failures, 1 other errors -> SURVIVES" in out, rc),
        (True, 1))
    # 7 a pattern only inside a sorried proof
    rc, out = run({**sspec, "mutants": [{"name": "S7 proof text", "old": "  rfl",
                                         "new": "  decide"}]}, sfiles, own_root=True)
    chk("s7: a pattern only inside a sorried proof: PATTERN COUNT 0, exit 2", (
        "S7 proof text: PATTERN COUNT 0 (harness error) (it occurs once in the draft with its "
        "proofs: only inside a proof sorried by rule 12; a prop_mutants case)" in out, rc), (True, 2))
    # 8 a structure-instance proof is cut from its `where` (lead, 2026-11-20)
    rc, out = run({"draft": ["MutT/I.lean"], "tests": ["T.lean"], "mutants": []},
                  {"MutT/I.lean": LIB_I, "T.lean": "#guard MutT.p 0 == 1\n"}, own_root=True)
    chk("s8: a where-instance proof sorried from its where; controls kept or cut as before", (
        "proofs sorried (rule 12): 2; kept: ['p_where2 (where)']" in out,
        "BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors" in out, rc),
        (True, True, 0))
    chk("s8: the BASE text", (
        "theorem two_inst (n : Nat) : Two n := sorry\n" in LAST_BASE, "a := rfl" not in LAST_BASE,
        "-- a comment: theorem c : Two 0 where\n" in LAST_BASE,
        "theorem p_somewhere : somewhere (p 0) = 1 := sorry" in LAST_BASE,
        "where aux : p 3 = 4 := rfl" in LAST_BASE,
        '"theorem t : Two 0 where"' in LAST_BASE), (True,) * 6)


# helper proof forms (lead, 2026-11-25): `sorry_helper` once searched for the next `:= by` after a
# helper's name, so a helper proved by equations or in term mode kept its proof and the following
# theorem was sorried instead, silently. `f_after` follows the helper; the mutant breaks only the
# helper, so "0 other errors" holds only if the helper itself was sorried.
H_AFTER = """

theorem f_after : f 2 = true := by
  rfl
"""
H_FORMS = {
    "tactic": "theorem f_helper : f 4 = true := by\n  rfl",
    "term": "theorem f_helper : f 4 = true := rfl",
    "term, next line": "theorem f_helper (h : let m := 4; m = 4) : f 4 = true :=\n  rfl",
    "equations": "theorem f_helper : \u2200 n : Nat, n = 4 \u2192 f n = true\n  | _, rfl => rfl",
    # ADR 11A's rischHyp_norm_origA: a statement `match` whose arms are `|` lines, a tactic proof
    "statement match": "theorem f_helper : match (4 : Nat) with\n    | 0 => False\n    | _ => f 4 = true := by\n  rfl",
    # a parenthesized `match` (arms at depth 1), then equations: the equations are the proof
    "equations after a bracketed match": "theorem f_helper : \u2200 n : Nat, (match n with\n    | _ => n = 4) \u2192 f n = true\n  | _, rfl => rfl",
}
H_BAD = {
    "where (structure instance)": "theorem f_helper : f 4 = true \u2227 True where\n  left := rfl\n  right := trivial",
    "where (auxiliary declaration)": "theorem f_helper : f 4 = true := go\nwhere go : f 4 = true := rfl",
    "no proof": "theorem f_helper : f 4 = true",
}


def helper_form_cases(chk):
    """h1-h6: each recognized proof form is sorried in place (text) and, compiled, a helper-only
    mutant survives with 0 other errors; h7: unrecognized forms are harness errors (exit 2, before
    any compile); h8: a helper declared twice, or not at all, is a harness error."""
    sys.path.insert(0, "scripts")
    import mutate_common  # noqa: E402
    head = "def f (n : Nat) : Bool := n % 2 == 0\n\n"
    helper_only = [{"name": "B helper-only", "old": "n % 2 == 0", "new": "n % 4 == 2"}]
    for i, (form, text) in enumerate(H_FORMS.items(), 1):
        src = head + text + H_AFTER
        out = mutate_common.sorry_helper(src, "f_helper")
        # the statement, kept whole: up to the equations, or up to the proof's (last) `:=`
        stmt = text[:text.index("\n  | _")] if "\n  | _" in text else text[:text.rindex(":=")]
        chk(f"h{i}: {form}: sorried in place, the statement and the next theorem kept (text)", (
            out.startswith(head + stmt.rstrip() + " := by\n  sorry\n"),
            out.endswith(H_AFTER), "rfl" in out.split("theorem f_after")[0]), (True, True, False))
        rc, o = run({"draft": "D.lean", "tests": ["T.lean"], "helpers": ["f_helper"],
                     "mutants": helper_only}, {"D.lean": src, "T.lean": TESTS})
        chk(f"h{i}: {form}: BASE clean, helper-only mutant survives with 0 other errors", (
            "BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors" in o
            and "B helper-only: 0 #guard failures, 0 other errors -> SURVIVES" in o, rc), (True, 1))
    for form, text in H_BAD.items():
        rc, o = run({"draft": "D.lean", "tests": ["T.lean"], "helpers": ["f_helper"],
                     "mutants": helper_only}, {"D.lean": head + text + H_AFTER, "T.lean": TESTS})
        chk(f"h7: negative control: {form}: harness error before any compile", (
            "unrecognized proof form" in o and "(harness error)" in o and "BASE" not in o, rc),
            (True, 2))
    twice = head + H_FORMS["term"] + "\nnamespace X\n" + H_FORMS["term"] + "\nend X\n" + H_AFTER
    for form, src, msg in [("declared twice", twice, "declared 2 times"),
                           ("not declared", head + H_AFTER, "not found")]:
        rc, o = run({"draft": "D.lean", "tests": ["T.lean"], "helpers": ["f_helper"],
                     "mutants": helper_only}, {"D.lean": src, "T.lean": TESTS})
        chk(f"h8: negative control: {form}: harness error", (msg in o and "BASE" not in o, rc),
            (True, 2))


SLOW_CASES = {f"t{i}" for i in range(1, 10)} | {"s3"}   # skipped by --scope fast (see above)


def case_id(name):
    """`t1: ...`, `t1 control: ...` -> `t1`; names without a letter-digit ID -> None."""
    m = re.match(r"([a-z]\d+)\b", name)
    return m.group(1) if m else None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--scope", choices=("fast", "full"), default="full",
                    help="fast: skip the slow timeout cases t1-t9 and s3 (default full)")
    scope = ap.parse_args().scope
    why = os.environ.get("RISCH_MUTATE_SELFTEST_WHY", "")
    print(f"test_mutate_common: scope {scope}"
          + (f" (skips {' '.join(sorted(SLOW_CASES))})" if scope == "fast" else "")
          + (f"; {why}" if why else ""), flush=True)
    bad = 0
    seen = set()

    def chk(name, got, want):
        nonlocal bad
        seen.add(case_id(name))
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
    chk("caught-but-listed counts as caught", ("summary: 1 caught, 0 equivalent" in out
        and "STALE LISTING: listed as equivalent" in out, rc), (True, 0))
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
    chk("proofs-on: listed but caught counts as caught", ("proofs-on summary: 1 caught, 0 listed" in out
        and "STALE LISTING: listed as prop_survivor" in out, rc), (True, 0))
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
    # rule 9: stale and orphan listings
    S = ["--strict-listings"]
    mA = [{"name": "A parity flipped", "old": "n % 2 == 0", "new": "n % 2 == 1"}]
    reqA = {"A": {"statements": ["f_spec"], "hypothesis": "f's parity form"}}
    for flag, want in (((), 0), (S, 1)):
        tag = " (strict)" if flag else " (default)"
        rc, out = run({**base, "equivalent": {"A": "stale"}, "mutants": mA}, files, flag)
        chk("a: caught but listed equivalent" + tag, ("-> caught (STALE LISTING: listed as equivalent)"
            in out and "1 stale listings ['A']" in out and "WARNING: 1 stale listings" in out, rc),
            (True, want))
        rc, out = run({**base, "required": reqA, "mutants": mA}, files, flag)
        chk("b: caught but listed required" + tag, ("-> caught (STALE LISTING: listed as required)"
            in out and "WARNING: 1 stale listings" in out, rc), (True, want))
        rc, out = run({**base, "mutants": [], "prop_mutants": pm_caught,
                       "prop_survivors": {"P1": "stale"}}, pfiles, flag)
        chk("c: proofs-on caught but listed" + tag, ("STALE LISTING: listed as prop_survivor" in out
            and "WARNING: 1 stale listings ['prop_survivors:P1']" in out, rc), (True, want))
        rc, out = run({**base, "equivalent": {"Z": "no such mutant"}, "mutants": mA}, files, flag)
        chk("d: orphan listing" + tag, ("1 orphan listings ['equivalent:Z']" in out
            and "STALE" not in out, rc), (True, want))
    rc, out = run({**base, "mutants": [], "prop_mutants": pm_surv,
                   "prop_survivors": {"P2": "x", "P9": "no such prop mutant"}}, pfiles, S)
    chk("d: orphan prop_survivors listing (strict)", ("['prop_survivors:P9']" in out, rc), (True, 1))
    rc, out = run({**base, "equivalent": {"B": "honest"}, "mutants": mB}, files, S)
    chk("e: honest listed survivor (strict)", ("survives (equivalent" in out and "WARNING" not in out
        and "STALE" not in out, rc), (True, 0))
    rc, out = run({**base, "required": req, "mutants": mB}, files, S)
    chk("e: honest required survivor (strict)", ("WARNING" not in out, rc), (True, 0))
    rc, out = run({**base, "mutants": [], "prop_mutants": pm_surv,
                   "prop_survivors": {"P2": "nothing uses it"}}, pfiles, S)
    chk("e: honest listed prop survivor (strict)", ("WARNING" not in out, rc), (True, 0))
    rc, out = run({**base, "mutants": mA}, files, S)
    chk("f: unlisted caught mutant (strict)", ("-> caught\n" in out + "\n" and "WARNING" not in out
        and "STALE" not in out, rc), (True, 0))
    rc, out = run({**base, "equivalent": {"A": "stale"},
                   "mutants": mA + [{"name": "C twice", "old": "n", "new": "m"}]}, files, S)
    chk("g: harness error and a stale listing (strict)", ("PATTERN COUNT" in out
        and "STALE LISTING" in out, rc), (True, 2))
    rc, out = run({**base, "equivalent": {"A": "prefix"},
                   "mutants": [{"name": "A1 parity flipped", "old": "n % 2 == 0",
                                "new": "n % 2 == 1"}]}, files, S)
    chk("h: keys match exactly (strict)", ("1 orphan listings ['equivalent:A']" in out
        and "0 stale listings" in out and "STALE LISTING" not in out, rc), (True, 1))
    # rule 10: library drafts
    lib = {"MutT/A.lean": LIB_A, "MutT/B.lean": LIB_B, "T.lean": LIB_TESTS}
    lspec = {"draft": ["MutT/A.lean", "MutT/B.lean"], "tests": ["T.lean"], "helpers": ["g_spec"],
             "mutants": [{"name": "L1 parity flipped", "old": "n % 2 == 0", "new": "n % 2 == 1"}]}
    rc, out = run(lspec, lib, own_root=True)
    chk("library draft list: BASE clean, a mutant of A caught through B", (
        "BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors" in out
        and "L1 parity flipped: 2 #guard failures" in out, rc), (True, 0))
    chk("library draft list: imports hoisted once, the listed module's import dropped", (
        LAST_BASE.startswith("import Std.Data.HashMap.Basic\n")
        and LAST_BASE.count("import Std.Data.HashMap.Basic") == 1 and "import MutT.A" not in LAST_BASE
        and LAST_BASE.index("def f") < LAST_BASE.index("def g") < LAST_BASE.index("#guard")), True)
    rc, out = run({**lspec, "draft": ["MutT/B.lean"]}, lib, own_root=True)
    chk("library draft list without A: B's import of A is kept (unbuilt here), BASE not clean", (
        "BASE is not clean" in out, rc), (True, 2))
    rc, out = run({**lspec, "draft": []}, lib, own_root=True)
    chk("library draft: an empty list is a spec error", ("spec error" in out, rc), (True, 2))
    rc, out = run(lspec, {**lib, "T.lean": "-- import MutT.C\n" + LIB_TESTS}, own_root=True)
    chk("an import inside a comment is not an import line", ("spec error" not in out, rc), (True, 0))
    # test files with imports, in library-draft mode
    blib = {**lib, "MutT/C.lean": LIB_C, "MutT/D.lean": LIB_D}
    rc, out = run(lspec, {**blib, "T.lean": "import MutT.D\nimport Std.Data.HashMap.Basic\n"
                          + LIB_TESTS + "#guard MutT.d0 == 7\n"}, own_root=True, build=True)
    chk("1: a test's narrow import (unrelated module, Std) is kept", (
        "L1 parity flipped: 2 #guard failures" in out and "import MutT.D\n" in LAST_BASE
        and LAST_BASE.count("import Std.Data.HashMap.Basic") == 1, rc), (True, 0))
    rc, out = run(lspec, {**blib, "T.lean": "import MutT.A\n" + LIB_TESTS}, own_root=True,
                  build=True)
    chk("2: a test's import of a listed module is dropped", (
        "L1 parity flipped: 2 #guard failures" in out and LAST_BASE != ""
        and "import MutT.A" not in LAST_BASE, rc), (True, 0))
    rc, out = run(lspec, {**blib, "T.lean": "import MutT.C\n" + LIB_TESTS}, own_root=True,
                  build=True)
    chk("3: a test's import downstream of a listed module: exit 2, chain named, before any compile",
        ("tests T.lean: import MutT.C → MutT.B (listed)" in out and "BASE" not in out, rc),
        (True, 2))
    rc, out = run({**lspec, "draft": [str(Path("Risch/Trig/Defs.lean").resolve())]},
                  {"T.lean": "import Risch\n#guard true\n"})
    chk("4: a test's `import Risch` (this repository) is downstream of a listed library module",
        ("tests T.lean: import Risch → " in out and "Risch.Trig.Defs (listed)" in out
         and "BASE" not in out, rc), (True, 2))
    rc, out = run({**lspec, "draft": ["MutT/A.lean", "MutT/C.lean"]}, blib, own_root=True)
    chk("5: a draft file's import downstream of a listed module (B, unlisted, between A and C)",
        ("draft C.lean: import MutT.B → MutT.A (listed)" in out and "BASE" not in out, rc),
        (True, 2))
    rc, out = run({**base, "mutants": []}, {"D.lean": DRAFT,
                                            "T.lean": "import Std.Data.HashMap.Basic\n" + TESTS})
    chk("6: a single-file draft's test with an import is still a spec error",
        ("single-file draft (rule 10; spec error)" in out and "BASE" not in out, rc), (True, 2))
    off = {"RISCH_MUTATE_NO_CHAIN_CHECK": "1"}
    rc, out = run(lspec, {**blib, "T.lean": "import MutT.C\n" + LIB_TESTS}, own_root=True,
                  build=True, env=off)
    chk("7: negative control: with the check off, the downstream import fails at BASE", (
        "check is OFF" in out and "BASE is not clean" in out, rc), (True, 2))
    rc, out = run(lspec, {**blib, "T.lean": "import MutT.D\n" + LIB_TESTS}, own_root=True,
                  build=True, env=off)
    chk("7: control of the control: check off, an unrelated import, BASE clean", (
        "check is OFF" in out and "BASE (no mutation, helpers sorry'd): 0 #guard failures, "
        "0 other errors" in out, rc), (True, 0))
    rc, out = run({**base, "draft": "C.lean", "tests": ["T.lean"], "helpers": [],
                   "mutants": [{"name": "X1 field", "old": "x : Nat", "new": "x : Int"}]},
                  {"C.lean": CLASH, "T.lean": "#guard true\n"})
    chk("negative control: a draft that imports a library and redeclares its name fails at BASE",
        ("BASE is not clean" in out and "X1" not in out, rc), (True, 2))
    if scope == "full":
        timeout_cases(chk)
    memory_cases(chk)
    crash_cases(chk)
    sorry_cases(chk, lspec, lib, slow=scope == "full")
    section_cases(chk)
    helper_form_cases(chk)
    # the scope's own check: full ran every slow case, fast none of them
    want_slow = SLOW_CASES if scope == "full" else set()
    chk(f"scope {scope}: the slow cases that ran", sorted(seen & SLOW_CASES), sorted(want_slow))
    print(f"{bad} failures")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
