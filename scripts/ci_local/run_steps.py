"""Run the steps of .github/workflows/ci.yml, plus the kernel examples, in the current checkout.

Runs inside the container started by scripts/ci_local.sh, from the root of a fresh clone. The
steps are read from the clone's own ci.yml, so the run checks what that commit's CI would check:

- `actions/checkout@...`: already done by ci_local.sh (a depth-1 fetch of the commit, like
  checkout@v4's default); recorded as a step that passed.
- `leanprover/lean-action@...` with `build: true` and `test`/`lint` false (what ci.yml uses):
  emulated as lean-action does for a Mathlib dependent: `lake exe cache get`, then `lake build`.
  Any other `with:` setting, or any other `uses:`, is an error: an unsupported step must not pass
  silently.
- `run:` steps: run with GitHub's default Linux shell, `bash --noprofile --norc -eo pipefail`.

Then one extra step, "Kernel examples": every `Test/Kernel/*.lean` through scripts/run_tests.py
(`--jobs 2 --timed-in-parallel`: two files at a time since T2, 2026-12-17; one at a time before),
which applies each file's own TIMED and RSS_MB limits (e.g.
`ExitExamples.lean` 600 s, 20 GB; `QLogSemantic.lean` 300 s, 20 GB). `Test/Kernel/ExitExamples.lean`
must exist (a missing one fails the step). (Until 2026-11-09 the step ran only `ExitExamples.lean`;
widened when ADR 0007 K3's semantic control moved to `Test/Kernel/`, signed off by the lead.)

Then the compiled routed check (ADR 0017 T3; lead, 2026-11-11), named ROUTECHECK_NAME. Whether it
runs is decided on the host by scripts/ci_local.sh, which passes the decision in
CI_LOCAL_ROUTECHECK_DECISION (`run` or `skip`) and its reason in CI_LOCAL_ROUTECHECK_WHY (the clone
is depth 1, so the container cannot see what changed):
- `run`: `scripts/ci_local/routecheck.sh` (build, the negative control, the full check) under
  `timeout` ROUTECHECK_SECS (30 min);
- `skip`: no command; the row's status is `skipped (no relevant change; ...)`, naming the paths
  checked. ci_local.sh accepts that status as not failing, and requires exactly one routecheck row
  that agrees with its decision.
A missing or other decision is an error (the run must not silently omit the step).

Then ADR 0060's compiled timing guard (PROPOSED for the lead's sign-off, 2026-12-07), named M3TIME_NAME:
`scripts/ci_local/m3timeguard.sh` (build, the controls, integrateM3 on the seven K1 entries above 150 s,
each against its recorded answer and time limit) under `timeout` M3TIME_SECS (30 min), in S3 (the
timing-sensitive stage: alone, after every lane passed). It follows the Lean lanes' decision below: it
runs when they run, and has their skip row when they are skipped.

The Lean lanes (lead, 2026-11-20): ci.yml's `Test files` step (both phases) and the kernel
examples run only when the commit changes a Lean input against its first parent (LEAN_PATHS in
scripts/ci_local.sh) or CI_LOCAL_LEAN=always (release tags, the daily full run). ci_local.sh
decides and passes CI_LOCAL_LEAN_DECISION (`run` or `skip`) and CI_LOCAL_LEAN_WHY; on `skip` the
three rows say `skipped (no relevant change; ...)`, which ci_local.sh accepts as not failing and
requires to agree with its decision. A missing or other decision is an error.

Stages and lanes (the restructured gate; signed off by the lead, 2026-11-11). GitHub runs ci.yml's
steps one after another; here each step is assigned by name (LANES) to a stage:
- S1, in order: the checkout, the source-only checks, then the build. A failure skips the rest.
- S2, after the build, concurrent lanes; the steps of one lane run one after another:
    L1 the test files' parallel phase (`run_tests.py ... --phase parallel`);
    L2 the trust-base self-tests (statement controls, kill-guard hook);  L3 the kernel examples
       (two files at a time since T2, 2026-12-17; one at a time, for memory, before);
    L4 axiom audit, lemma map, mutation harness self-test, the two mutation checks;
    L5 the routed check, started when L1 has finished (it uses every core; ROUTECHECK_AFTER).
  Every lane runs to its end even when another fails; a failure skips the rest of its own lane,
  and L5 is skipped when anything has failed by the time L1 ends.
- S3, only when S1 and S2 passed, alone and in ci.yml's order: the timing-sensitive steps (array
  timing and its self-test, the harness, test runner and gate lock self-tests), then the test
  files' timed phase (`--phase timed`).
ci.yml's `Test files` step (TEST_FILES) is split into those two phases: its command must be one
line that runs scripts/run_tests.py with `--log .../run_tests.tsv`; the phases log to
run_tests.parallel.tsv and run_tests.timed.tsv, merged into run_tests.tsv when both have run.
A step that LANES does not name runs in S3, after the named S3 steps' ci.yml position (the old,
sequential behaviour); scripts/ci_local/test_run_steps.py, a host self-test of every gate,
requires every step of the real ci.yml to be named, so a new step needs an explicit lane.

The build directory during the routed check: when it runs, the files under BUILD_LIB present
after the build (oleans, ileans) are listed with size and mtime before S2, and compared after
S2. A changed or removed file fails the routed check's row (its log says which): the lanes read
those files while `lake build routecheck` writes next to them.

The timing window (lead, 2026-12-17): when S1 has passed, OUT_DIR/timing_window is created just
before S2 starts. scripts/ci_local.sh, on the host, freezes rischbuild.slice (capped builds,
scripts/build_run.sh) from then until the container ends: S2's and S3's steps all have time limits.

Writes one log per step, and `steps.tsv` (n, name, status, exit code, seconds, lane, start and
end in seconds since the first step) to OUT_DIR, in ci.yml's order. Rows are kept in memory and
`steps.tsv` is written only after the last step, so no step can overwrite it (a step sees OUT_DIR
as $CI_LOCAL_OUT); `steps.partial.tsv` gets each row as it finishes, for runs that are killed.
A step's output goes to its log and, when the step ends, to stdout as one block; meanwhile its lines that
start with `progress: ` (the kernel examples' run_tests.py --progress: each file's start and end, with
time and result) go to stdout as they appear (lead, 2026-12-16). Exits 1 if a step
failed; the exit code, not the table, decides the result.

Usage: python3 run_steps.py OUT_DIR
"""

import os
import re
import subprocess
import sys
import threading
import time
from pathlib import Path

import yaml

# the step keys shared with check_workflows.py (pre-flight tier 0), so the two agree (lead, 2026-12-21)
from workflow_keys import RUN_STEP_KEYS

LEAN_ACTION_OK = {"auto-config": False, "build": True, "test": False, "lint": False,
                  "use-github-cache": False}
KERNEL_FILE = "Test/Kernel/ExitExamples.lean"
KERNEL_NAME = ("Kernel examples (local only; every Test/Kernel/*.lean, two at a time, "
               "with run_tests.py's limits)")
# T2 (lead, 2026-12-17): two kernel files at a time (--jobs 2 --timed-in-parallel: the TIMED kernel
# files run in the parallel pool with their own TIMED limits and RSS_MB caps). One at a time, the
# lane ran ~500 s alone on one core after L1 had ended (records 2026-12-14 to 2026-12-17); two at a
# time it is ~580 s by the per-file times, under L1's ~870 s. Memory: peaks 14.7 GB at most per
# file, against the container's 34 GB peak of its 90 GB.
ROUTECHECK_NAME = "routecheck (compiled routed check, ADR 0017; local only)"
ROUTECHECK_SECS = 1800
ROUTECHECK_SCRIPT = "scripts/ci_local/routecheck.sh"
ROUTECHECK_AFTER = "L1"
M3TIME_NAME = "m3timeguard (ADR 0060's compiled timing guard; local only)"
M3TIME_SECS = 1800
M3TIME_SCRIPT = "scripts/ci_local/m3timeguard.sh"
TEST_FILES = "Test files"
TEST_PHASES = (("Test files (parallel phase)", "parallel", "L1"),
               ("Test files (timed phase)", "timed", "S3"))
BUILD_LIB = ".lake/build/lib"

# ci.yml step name (or `uses:` for an unnamed step) -> stage or lane. S1 runs its steps in ci.yml's
# order with the build (S1-build) last; the S1 steps are source-only (no Lean build needed).
LANES = {
    "actions/checkout@v4": "S1",
    "Reject sorry and admit": "S1",
    "Every Risch/*.lean imported from Risch.lean": "S1",
    "Axiom audit self-test": "S1",
    "Failure-site check self-test (scripts/check_failure_sites.py)": "S1",
    "Report extraction self-test (scripts/extract_subagent_report.py)": "S1",
    "Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic)": "S1",
    "Build with Mathlib cache": "S1-build",
    "Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time)": "L2",
    KERNEL_NAME: "L3",
    "Axiom audit": "L4",
    "Lemma map (every `proved` row names audited declarations)": "L4",
    "Mutation harness self-test (scripts/mutate_common.py)": "L4",
    "Set.Iic mutation check (ElementaryTower indexing)": "L4",
    "Checker mutation check (every conjunct of checkDerivK/checkRootK is needed)": "L4",
    ROUTECHECK_NAME: "L5",
    M3TIME_NAME: "S3",
    "Array-based elimination timing (P10a.1; closure-based control must time out)": "S3",
    "Harness self-test (process-group cleanup)": "S3",
    "Array timing self-test (a memory kill of the closure control must fail)": "S3",
    "Test runner self-test (scripts/run_tests.py, which runs the next step)": "S3",
    "Gate lock self-test (load-sensitive scripts wait for a running local gate)": "S3",
}
S2_LANES = ("L1", "L2", "L3", "L4", "L5")


def lean_action_cmds(with_):
    bad = {k: v for k, v in (with_ or {}).items() if LEAN_ACTION_OK.get(k, object()) != v}
    if bad:
        raise SystemExit(f"run_steps: unsupported lean-action settings {bad}")
    # as lean-action@v1's "get mathlib cache" and "build" steps (action.yml, scripts/lake_build.sh)
    return ['export MATHLIB_CACHE_GET_URL="https://cache.mathlib.org/mathlib4"',
            "lake exe cache get", "lake build"]


def split_test_files(script):
    """ci.yml's Test files command -> its two phases' commands (see the module docstring)."""
    lines = [l for l in script.strip().splitlines() if l.strip()]
    if (len(lines) != 1 or "scripts/run_tests.py" not in lines[0] or "--phase" in lines[0]
            or lines[0].count("run_tests.tsv") != 1):
        raise SystemExit(f"run_steps: cannot split the {TEST_FILES!r} step into its phases: "
                         f"expected one run_tests.py line with one --log .../run_tests.tsv, got "
                         f"{script!r}")
    return [(name, lines[0].replace("run_tests.tsv", f"run_tests.{ph}.tsv") + f" --phase {ph}", lane)
            for name, ph, lane in TEST_PHASES]


def plan(workflow):
    """The steps as (name, script, lane), in ci.yml's order (kernel examples, routecheck and the M3
    timing guard last).
    script: a command, None (the checkout), or ("skip", why) (routecheck not needed)."""
    jobs = workflow["jobs"]
    if list(jobs) != ["build"]:
        raise SystemExit(f"run_steps: expected one job 'build', got {list(jobs)}")
    steps = []
    for s in jobs["build"]["steps"]:
        name = s.get("name") or s.get("uses") or s.get("run", "").splitlines()[0]
        if "uses" in s:
            u = s["uses"]
            if u.startswith("actions/checkout@"):
                steps.append((name, None))
            elif u.startswith("leanprover/lean-action@"):
                steps.append((name, "\n".join(lean_action_cmds(s.get("with")))))
            else:
                raise SystemExit(f"run_steps: unsupported action {u}")
        elif "run" in s:
            if set(s) - RUN_STEP_KEYS:
                raise SystemExit(f"run_steps: unsupported keys in step {name!r}: {set(s)}")
            steps.append((name, s["run"]))
        else:
            raise SystemExit(f"run_steps: step without uses/run: {s}")
    kernel = (f"test -f {KERNEL_FILE} || {{ echo 'error: {KERNEL_FILE} missing' >&2; exit 1; }}\n"
              f"python3 scripts/run_tests.py --only Test/Kernel/*.lean --jobs 2 --timed-in-parallel --progress "
              f"--log \"$CI_LOCAL_OUT/kernel_examples.tsv\"")
    lean = os.environ.get("CI_LOCAL_LEAN_DECISION")
    lean_why = os.environ.get("CI_LOCAL_LEAN_WHY", "")
    if lean not in ("run", "skip"):
        raise SystemExit(f"run_steps: CI_LOCAL_LEAN_DECISION is {lean!r}, not run or skip")
    lean_skip = ("skip", lean_why)
    steps.append((KERNEL_NAME, kernel if lean == "run" else lean_skip))
    decision = os.environ.get("CI_LOCAL_ROUTECHECK_DECISION")
    why = os.environ.get("CI_LOCAL_ROUTECHECK_WHY", "")
    if decision == "run":
        steps.append((ROUTECHECK_NAME,
                      f"test -f {ROUTECHECK_SCRIPT} || {{ echo 'error: {ROUTECHECK_SCRIPT} missing' >&2; "
                      f"exit 1; }}\necho 'routecheck: runs ({why})'\n"
                      f"timeout --kill-after=60 {ROUTECHECK_SECS} bash {ROUTECHECK_SCRIPT}"))
    elif decision == "skip":
        steps.append((ROUTECHECK_NAME, ("skip", why)))
    else:
        raise SystemExit(f"run_steps: CI_LOCAL_ROUTECHECK_DECISION is {decision!r}, not run or skip")
    m3time = (f"test -f {M3TIME_SCRIPT} || {{ echo 'error: {M3TIME_SCRIPT} missing' >&2; exit 1; }}\n"
              f"timeout --kill-after=60 {M3TIME_SECS} bash {M3TIME_SCRIPT}")
    steps.append((M3TIME_NAME, m3time if lean == "run" else lean_skip))
    out = []
    for name, script in steps:
        if name == TEST_FILES and isinstance(script, str):
            phases = split_test_files(script)
            out += phases if lean == "run" else [(n, lean_skip, ln) for n, _, ln in phases]
        else:
            out.append((name, script, LANES.get(name, "S3")))
    return out


def unassigned(workflow):
    """Names of ci.yml steps that LANES does not name (they would default to S3)."""
    names = [s.get("name") or s.get("uses") or s.get("run", "").splitlines()[0]
             for s in workflow["jobs"]["build"]["steps"]]
    return [n for n in names if n not in LANES and n != TEST_FILES]


def snapshot(root):
    """{path: (size, mtime_ns)} of every file under root (empty if root is missing)."""
    snap = {}
    for dirpath, _, files in os.walk(root):
        for f in files:
            p = os.path.join(dirpath, f)
            try:
                st = os.stat(p)
            except OSError:
                continue
            snap[p] = (st.st_size, st.st_mtime_ns)
    return snap


def changed_files(before, after):
    """Files of `before` that are missing from `after` or differ in size or mtime (new files in
    `after` are not changes)."""
    return sorted(p for p, v in before.items() if after.get(p) != v)


class Runner:
    def __init__(self, out, steps, echo=True):
        self.out, self.steps, self.echo = out, steps, echo
        self.t0 = time.monotonic()
        self.rows = {}                     # n -> row
        self.failed = False
        self.lock = threading.Lock()
        self.partial = open(out / "steps.partial.tsv", "w")
        self.partial.write(HEADER)

    def record(self, n, name, status, rc, secs, lane, start, end):
        row = f"{n}\t{name}\t{status}\t{rc}\t{secs:.1f}\t{lane}\t{start:.1f}\t{end:.1f}\n"
        with self.lock:
            self.rows[n] = row
            self.partial.write(row)
            self.partial.flush()
            if status == "FAILED":
                self.failed = True

    def say(self, text):
        if self.echo:
            with self.lock:
                sys.stdout.write(text)
                sys.stdout.flush()

    def run(self, n, name, script, lane, skip=False):
        """Run one step, or record it skipped."""
        log = self.out / "steps" / f"{n:02d}.log"
        start = time.monotonic() - self.t0
        if skip:
            self.record(n, name, "skipped", "", 0.0, lane, start, start)
            return
        if script is None:
            log.write_text("checkout done by scripts/ci_local.sh before the container started\n")
            self.record(n, name, "passed", 0, 0.0, lane, start, start)
            return
        if isinstance(script, tuple):
            status = f"skipped (no relevant change; {script[1]})"
            log.write_text(f"{name}: {status}\n")
            self.say(f"== [{n}] {name}: {status}\n")
            self.record(n, name, status, "", 0.0, lane, start, start)
            return
        self.say(f"== [{n}] {name} ({lane}) started at {start:.0f} s\n")
        with open(log, "w") as fh:
            fh.write(f"$ bash --noprofile --norc -eo pipefail <<'EOF'\n{script}\nEOF\n")
            fh.flush()
            proc = subprocess.Popen(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script],
                                    stdout=fh, stderr=subprocess.STDOUT)
            follow = threading.Thread(target=self.progress, args=(n, log, proc), daemon=True)
            follow.start()
            rc = proc.wait()
            follow.join()
        end = time.monotonic() - self.t0
        status = "passed" if rc == 0 else "FAILED"
        body = log.read_text(errors="replace").split("\nEOF\n", 1)[-1]
        self.say(f"== [{n}] {name} ({lane}): output\n{body}"
                 f"== [{n}] {status} (exit {rc}, {end - start:.0f} s)\n")
        self.record(n, name, status, rc, end - start, lane, start, end)

    def progress(self, n, log, proc):
        """While a step runs, echo its `progress:` lines (e.g. run_tests.py --progress) to stdout as they
        appear, so a long step is visibly alive in the gate log (lead, 2026-12-16). The step's full
        output still follows as one block when it ends."""
        with open(log, errors="replace") as rd:
            buf = ""
            while True:
                done = proc.poll() is not None
                buf += rd.read()
                *lines, buf = buf.split("\n")
                for ln in lines:
                    if ln.startswith("progress: "):
                        self.say(f"== [{n}] {ln}\n")
                if done:
                    return
                time.sleep(1)

    def lane(self, items):
        """Run a lane's steps one after another; a failure skips the rest of the lane."""
        lane_failed = False
        for n, name, script, lane in items:
            self.run(n, name, script, lane, skip=lane_failed)
            lane_failed = lane_failed or self.rows[n].split("\t")[2] == "FAILED"

    def go(self):
        num = [(n, name, script, lane) for n, (name, script, lane) in enumerate(self.steps, 1)]
        s1 = ([x for x in num if x[3] == "S1"] + [x for x in num if x[3] == "S1-build"])
        s2 = {ln: [x for x in num if x[3] == ln] for ln in S2_LANES}
        s3 = [x for x in num if x[3] not in ("S1", "S1-build", *S2_LANES)]
        # S1: in order, a failure skips everything after it
        for n, name, script, lane in s1:
            self.run(n, name, script, lane, skip=self.failed)
        # The timing window (lead, 2026-12-17): from here to the container's end, every step has a
        # time limit; ci_local.sh freezes the capped-build slice when this file appears
        if not self.failed:
            # T1's build manifest (2026-12-18): every file under .lake/build after the build stage, so a
            # seed keeps exactly the build step's output, never files later steps built (routecheck's and
            # m3timeguard's targets: stale in a later warm gate, they were rebuilt in place during S2 and
            # failed the build-directory check, record ba8e164a)
            files = sorted(os.path.relpath(p, ".lake/build") for p in snapshot(".lake/build"))
            (self.out / "build_manifest.txt").write_text("".join(f + "\n" for f in files))
            (self.out / "timing_window").touch()
        # S2: concurrent lanes; L5 after L1; the build directory is watched while L5 runs
        routecheck_runs = any(isinstance(x[2], str) for x in s2["L5"])
        before = snapshot(BUILD_LIB) if routecheck_runs and not self.failed else None
        if self.failed:
            for ln in S2_LANES:
                for n, name, script, lane in s2[ln]:
                    self.run(n, name, script, lane, skip=True)
        else:
            threads = {ln: threading.Thread(target=self.lane, args=(s2[ln],))
                       for ln in S2_LANES if ln != "L5"}
            for t in threads.values():
                t.start()
            threads[ROUTECHECK_AFTER].join()
            if self.failed:
                for n, name, script, lane in s2["L5"]:
                    self.run(n, name, script, lane, skip=True)
            else:
                self.lane(s2["L5"])
            for t in threads.values():
                t.join()
            if before is not None:
                self.check_build_dir(before, s2["L5"])
        # S3: alone, in order, only when everything so far passed
        for n, name, script, lane in s3:
            self.run(n, name, script, lane, skip=self.failed)
        self.partial.close()
        return [self.rows[n] for n in sorted(self.rows)]

    def check_build_dir(self, before, l5):
        """After S2 (the routed check and every other lane ended): fail the routed check's row if a
        file present under BUILD_LIB after the build changed or disappeared."""
        bad = changed_files(before, snapshot(BUILD_LIB))
        for n, name, script, lane in l5:
            row = self.rows.get(n, "").split("\t")
            if len(row) < 8 or not isinstance(script, str):
                continue
            log = self.out / "steps" / f"{n:02d}.log"
            msg = (f"build directory: {len(before)} files under {BUILD_LIB} after the build; "
                   f"{len(bad)} changed or removed during S2")
            with open(log, "a") as fh:
                fh.write(msg + "\n" + "".join(f"  changed: {p}\n" for p in bad[:50]))
            self.say(f"== [{n}] {msg}\n")
            if bad and row[2] == "passed":
                self.record(n, name, "FAILED", 3, float(row[4]), row[5], float(row[6]),
                            float(row[7].strip()))


HEADER = "n\tname\tstatus\trc\tsecs\tlane\tstart\tend\n"


def merge_test_logs(out):
    """run_tests.parallel.tsv + run_tests.timed.tsv -> run_tests.tsv (one header), when both exist."""
    parts = [out / f"run_tests.{ph}.tsv" for _, ph, _ in TEST_PHASES]
    if all(p.exists() for p in parts):
        lines = [p.read_text().splitlines() for p in parts]
        body = sorted((l for ls in lines for l in ls[1:] if l.strip()),
                      key=lambda l: -float(l.split("\t")[4]))
        (out / "run_tests.tsv").write_text("\n".join([lines[0][0], *body]) + "\n")


def main():
    out = Path(sys.argv[1])
    (out / "steps").mkdir(parents=True, exist_ok=True)
    os.environ["CI_LOCAL_OUT"] = str(out)
    workflow = yaml.safe_load(Path(".github/workflows/ci.yml").read_text())
    steps = plan(workflow)
    for name in unassigned(workflow):
        print(f"run_steps: step {name!r} has no lane: it runs in S3 (sequential, after S2)", flush=True)
    r = Runner(out, steps)
    rows = r.go()
    (out / "steps.tsv").write_text(HEADER + "".join(rows))
    merge_test_logs(out)
    sys.exit(1 if r.failed else 0)


if __name__ == "__main__":
    main()
