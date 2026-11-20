"""List the documentation files that CI's checks open, to establish docs_only.sh's READ_BY_CHECKS.

    python3 scripts/ci_local/trace_reads.py [--all]

Run from a *built* checkout (`lake build` done; it does not build). Each `run:` step of
.github/workflows/ci.yml runs under `strace -f` (successful open/openat/openat2 calls, all child
processes), with GitHub's shell. Prints, per step, every opened path in the repository that
scripts/ci_local/docs_only.sh classifies as documentation (notes/**, bibliography/**, root *.md),
then their union.

By default the steps that only run Lean are skipped ("Test files", and the kernel examples and the
compiled routed check, which ci_local adds; the routed check is traced as if it ran): `lean` opens only the files it is given, .olean files, and
whatever the Lean code itself reads (`IO.FS`, `include_str`; a grep of Risch/ and Test/ finds
none). `--all` traces them too (about an hour, slower under strace).

Control: `--only-inject CMD` traces just CMD, e.g. a Python child process that reads a notes
file; that file must be listed (scripts/test_docs_only.sh runs this).

Exits 1 if a step fails (the trace of a failing step is incomplete).
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_steps  # noqa: E402

# with -y the returned descriptor carries its absolute path: "... = 3</abs/path>"; this is right
# whatever the process's working directory was (an argument path may be relative to it)
OPEN_RE = re.compile(r'^\d+\s+(?:open|openat|openat2)\(.*\)\s+=\s+\d+<(.*)>$')
LEAN_ONLY = ("Test files", "Kernel examples", "routecheck ")


def is_doc(rel):
    return rel.startswith(("notes/", "bibliography/")) or ("/" not in rel and rel.endswith(".md"))


def trace(script, log):
    cmd = ["strace", "-f", "-qq", "-y", "-e", "trace=open,openat,openat2", "-e", "status=successful",
           "-o", str(log), "bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script]
    return subprocess.run(cmd, cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode


def doc_paths(log):
    found = set()
    for line in open(log, errors="replace"):
        m = OPEN_RE.match(line)
        if not m:
            continue
        full = Path(m.group(1))
        try:
            rel = os.path.relpath(os.path.realpath(full), os.path.realpath(ROOT))
        except ValueError:
            continue
        if not rel.startswith("..") and is_doc(rel):
            found.add(rel)
    return found


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--all", action="store_true", help="also trace the Lean-only steps")
    ap.add_argument("--only-inject", metavar="CMD",
                    help="trace only CMD as one step (control: a read it makes must be listed)")
    a = ap.parse_args()
    # the routed check's run/skip is decided by ci_local.sh on the host; trace it as if it ran
    os.environ.setdefault("CI_LOCAL_ROUTECHECK_DECISION", "run")
    # likewise the Lean lanes (lead, 2026-11-20): trace them as if they ran
    os.environ.setdefault("CI_LOCAL_LEAN_DECISION", "run")
    steps = run_steps.plan(yaml.safe_load((ROOT / ".github/workflows/ci.yml").read_text()))
    if a.only_inject:
        steps = [("injected", a.only_inject)]
    union, failed = set(), False
    with tempfile.TemporaryDirectory(dir=os.path.expanduser("~/scratch")) as tmp:
        for i, (name, script) in enumerate(steps, 1):
            if script is None:
                continue
            if "lake build" in script:
                print(f"[{i}] {name}: skipped (build; run `lake build` first)")
                continue
            if not a.all and name.startswith(LEAN_ONLY):
                print(f"[{i}] {name}: skipped (lean only; --all to trace)")
                continue
            log = Path(tmp) / f"{i}.strace"
            rc = trace(script, log)
            found = doc_paths(log)
            union |= found
            print(f"[{i}] {name}: exit {rc}; documentation read: {sorted(found) or 'none'}", flush=True)
            failed |= rc != 0
    print(f"union: {sorted(union) or 'none'}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
