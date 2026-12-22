#!/usr/bin/env python3
"""Self-test of scripts/ci_local/check_workflows.py (lead, 2026-12-21), with negative controls (rule 9).

Positive: this checkout's workflows pass (ci.yml uses `on:`, which PyYAML reads as True); a step key GitHub
knows but run_steps.py does not support (`shell:`) passes in a workflow other than ci.yml.
Negative, each failing with exactly the expected problem and no other:
- a86d25d's breakage (adr65-gk1), reproduced by the same edit on this ci.yml: a step's comment line turned
  into the key `Adr65GKStatements.lean/Adr65GKStatements.lean`; run_steps.plan refuses the same file (the
  two agree);
- a step with both `run:` and `uses:`, and one with neither;
- a misspelled job key (`timeout-minute`) and an unknown top-level key;
- `shell:` in a ci.yml run step (GitHub knows it, run_steps.py does not);
- a file that does not parse.
And run_steps.py takes its run-step keys from workflow_keys.py (no literal copy of the set)."""
import os
import re
import subprocess
import sys
import tempfile

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
CHECK = os.path.join(HERE, "check_workflows.py")
CI = os.path.join(ROOT, ".github/workflows/ci.yml")
fails = 0


def run(files):
    p = subprocess.run([sys.executable, CHECK, *files], capture_output=True, text=True)
    return p.returncode, [l for l in p.stdout.splitlines() if l.startswith("check_workflows: ") and " ok" not in l[-4:]]


def expect(name, text, want_rc, want=None, fname="ci.yml"):
    global fails
    d = tempfile.mkdtemp(dir=os.path.expanduser("~/scratch"), prefix="test_check_workflows-")
    path = os.path.join(d, fname)
    with open(path, "w") as f:
        f.write(text)
    rc, probs = run([path])
    ok = rc == want_rc
    if ok and want is not None:
        ok = len(probs) == 1 and re.search(want, probs[0]) is not None
    if ok:
        print(f"ok   {name} (exit {rc}{'; ' + probs[0].split(': ', 2)[-1] if probs else ''})")
    else:
        print(f"FAIL {name}: exit {rc} (wanted {want_rc}), problems {probs}, wanted one matching {want!r}")
        fails += 1
    for x in os.listdir(d):
        os.remove(os.path.join(d, x))
    os.rmdir(d)
    return path


ci = open(CI).read()

# positive: this checkout
rc, probs = run([])
if rc == 0 and not probs:
    print("ok   this checkout's workflows pass")
else:
    print(f"FAIL this checkout: exit {rc}, {probs}")
    fails += 1

# a86d25d's edit: the first comment line inside a step (8 spaces) becomes a plain `key: value` line
lines = ci.splitlines(keepends=True)
idx = next(i for i, l in enumerate(lines) if l.startswith("        # "))
bad_key = "Adr65GKStatements.lean/Adr65GKStatements.lean"
lines[idx] = f"        {bad_key}: the field-generic class C, stage 1;\n"
gk = "".join(lines)
expect("a86d25d-edit", gk, 1, re.escape(f"unknown step key {bad_key!r}"))
sys.path.insert(0, HERE)
os.environ.setdefault("CI_LOCAL_LEAN_DECISION", "skip")
os.environ.setdefault("CI_LOCAL_ROUTECHECK_DECISION", "skip")
import run_steps  # noqa: E402
try:
    run_steps.plan(yaml.safe_load(gk))
    print("FAIL a86d25d-edit agreement: run_steps.plan accepted the file")
    fails += 1
except SystemExit as e:
    if "unsupported keys" in str(e) and bad_key in str(e):
        print("ok   a86d25d-edit agreement (run_steps.plan refuses it too)")
    else:
        print(f"FAIL a86d25d-edit agreement: run_steps.plan refused for another reason: {e}")
        fails += 1
try:
    run_steps.plan(yaml.safe_load(ci))
    print("ok   agreement control (run_steps.plan accepts this ci.yml)")
except SystemExit as e:
    print(f"FAIL agreement control: run_steps.plan refused this ci.yml: {e}")
    fails += 1

step_anchor = "      - name: Reject sorry and admit\n        run: |\n"
assert step_anchor in ci, "anchor step missing from ci.yml"
expect("run-and-uses", ci.replace(step_anchor, "      - name: Reject sorry and admit\n        uses: actions/checkout@v4\n        run: |\n"),
       1, r"needs exactly one of uses/run, has both")
expect("neither", ci.replace(step_anchor, "      - name: Neither\n      - name: Reject sorry and admit\n        run: |\n"),
       1, r"step \d+ \(Neither\): needs exactly one of uses/run, has neither")
assert "    timeout-minutes:" in ci
expect("misspelled-job-key", ci.replace("    timeout-minutes:", "    timeout-minute:", 1), 1,
       r"job 'build': unknown key 'timeout-minute'")
expect("unknown-top-key", ci.replace("jobs:\n", "jbos: {}\njobs:\n", 1), 1, r"unknown top-level key 'jbos'")
shell = ci.replace(step_anchor, "      - name: Reject sorry and admit\n        shell: bash\n        run: |\n")
expect("shell-in-ci", shell, 1, r"unknown step key 'shell' \(not supported by run_steps.py\)")
expect("shell-elsewhere-control", shell, 0, None, fname="other.yml")
expect("does-not-parse", ci + "\n  : : [\n", 1, r"does not parse")

src = open(os.path.join(HERE, "run_steps.py")).read()
if "set(s) - RUN_STEP_KEYS" in src and not re.search(r'\{"name", "run"\}', src):
    print("ok   run_steps.py uses workflow_keys.RUN_STEP_KEYS")
else:
    print("FAIL run_steps.py does not take its run-step keys from workflow_keys.py")
    fails += 1

print("test_check_workflows: all cases ok" if fails == 0 else f"test_check_workflows: {fails} case(s) failed")
sys.exit(1 if fails else 0)
