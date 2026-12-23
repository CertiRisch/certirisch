#!/usr/bin/env python3
"""Pre-flight tier 0 (lead, 2026-12-21): every workflow under .github/workflows/ parses, uses only known
keys at the top level, in jobs and in steps (scripts/ci_local/workflow_keys.py), and every step has
exactly one of `uses:` and `run:`. ci.yml, which the gate emulates (scripts/ci_local/run_steps.py),
is held to run_steps' own subsets (RUN_STEP_KEYS, USES_STEP_KEYS), so a step the gate would refuse
fails here, in seconds, instead of at that step of the gate.

Why: a86d25d (adr65-gk1) turned a comment line in a ci.yml step into a key
(`Adr65GKStatements.lean/...: ...`); it parsed, and only the gate's step emulation refused it.

PyYAML reads the bare key `on` as the boolean True (YAML 1.1); it is read as "on" here.

Usage: check_workflows.py [--root DIR] [FILE ...]   (default: DIR/.github/workflows/*.yml|*.yaml, DIR = .)
Exit 0 if every file passes, 1 if any problem (each printed), 2 on a usage error or no workflow found."""
import glob
import os
import sys

import yaml

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from workflow_keys import JOB_KEYS, RUN_STEP_KEYS, STEP_KEYS, TOP_KEYS, USES_STEP_KEYS  # noqa: E402

GATED = "ci.yml"  # the workflow run_steps.py emulates


def key(k):
    return "on" if k is True else k


def check(path):
    """The problems in one workflow file, as strings."""
    name = os.path.basename(path)
    try:
        with open(path) as f:
            wf = yaml.safe_load(f)
    except (OSError, yaml.YAMLError) as e:
        return [f"{path}: does not parse: {e}"]
    if not isinstance(wf, dict):
        return [f"{path}: not a mapping at the top level"]
    probs = []
    for k in wf:
        if key(k) not in TOP_KEYS:
            probs.append(f"{path}: unknown top-level key {key(k)!r}")
    jobs = wf.get("jobs")
    if not isinstance(jobs, dict) or not jobs:
        return probs + [f"{path}: no jobs"]
    for jn, job in jobs.items():
        if not isinstance(job, dict):
            probs.append(f"{path}: job {jn!r} is not a mapping")
            continue
        for k in job:
            if key(k) not in JOB_KEYS:
                probs.append(f"{path}: job {jn!r}: unknown key {key(k)!r}")
        steps = job.get("steps", [])
        if not isinstance(steps, list):
            probs.append(f"{path}: job {jn!r}: steps is not a list")
            continue
        for i, s in enumerate(steps, 1):
            if not isinstance(s, dict):
                probs.append(f"{path}: job {jn!r} step {i}: not a mapping")
                continue
            label = f"step {i} ({s.get('name') or s.get('uses') or 'unnamed'})"
            has = [k for k in ("uses", "run") if k in s]
            if len(has) != 1:
                probs.append(f"{path}: job {jn!r} {label}: needs exactly one of uses/run, has "
                             f"{'both' if len(has) == 2 else 'neither'}")
            allowed = STEP_KEYS
            if name == GATED and len(has) == 1:
                allowed = USES_STEP_KEYS if has[0] == "uses" else RUN_STEP_KEYS
            for k in s:
                if key(k) not in allowed:
                    probs.append(f"{path}: job {jn!r} {label}: unknown step key {key(k)!r}"
                                 + (" (not supported by run_steps.py)" if key(k) in STEP_KEYS else ""))
    return probs


def main(argv):
    root = "."
    if argv[:1] == ["--root"]:
        if len(argv) < 2:
            print(__doc__, file=sys.stderr)
            return 2
        root, argv = argv[1], argv[2:]
    files = argv or sorted(glob.glob(os.path.join(root, ".github/workflows/*.yml"))
                           + glob.glob(os.path.join(root, ".github/workflows/*.yaml")))
    if not files:
        print("check_workflows: no workflow files found", file=sys.stderr)
        return 2
    probs = [p for f in files for p in check(f)]
    for p in probs:
        print(f"check_workflows: {p}")
    if probs:
        return 1
    print(f"check_workflows: {len(files)} workflow file(s) ok")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
