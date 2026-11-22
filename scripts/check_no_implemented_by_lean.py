#!/usr/bin/env python3
"""No constant from a `Risch.*` module carries `@[implemented_by]` or `@[extern]`, read from the
environment after `import Risch` (ADR 0052 rule R2; trust-base change signed off by the lead,
2026-11-21, replacing the text scan as the check of record after the ADR 0052 targeted check found
three evasions of it: a char literal '"', a raw string, an attribute macro).

    python3 scripts/check_no_implemented_by_lean.py [ROOT]
    python3 scripts/check_no_implemented_by_lean.py --output FILE   (parse saved output; self-test)

Runs `lake env lean Test/NoImplementedBy.lean` in ROOT (default: this checkout; Risch must be
built) under Lean's memory cap (proclimit.run_lean, CLAUDE.md rule 18). Passes (exit 0) only if
the run exits 0, prints no `error:` line, and prints `checked N declarations in M Risch modules`
with N > 0 and M > 0; otherwise exits 1, printing the run's output. Exit 2 on a usage error.

Run by ci.yml's step "Trust-base self-tests" (after the build, so also in the local gate).
scripts/check_no_implemented_by.py remains the fast pre-flight text scan. Self-test:
scripts/test_no_implemented_by_lean.py.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

CHECK_FILE = "Test/NoImplementedBy.lean"
COUNT = re.compile(r"^checked (\d+) declarations in (\d+) Risch modules$", re.M)
ERROR = re.compile(r"(^|: )error\b", re.M)


def verdict(rc: int, output: str) -> list[str]:
    """The reasons the run fails the check (empty: it passes)."""
    why = []
    if rc != 0:
        why.append(f"{CHECK_FILE} exited {rc}")
    if ERROR.search(output):
        why.append("the run printed an error")
    m = COUNT.search(output)
    if not m:
        why.append("no `checked N declarations in M Risch modules` line")
    elif int(m.group(1)) == 0 or int(m.group(2)) == 0:
        why.append(f"nothing checked ({m.group(0)})")
    return why


def run(root: Path) -> tuple[int, str]:
    try:
        r = proclimit.run_lean(["lake", "env", "lean", CHECK_FILE], cwd=root, timeout=3600)
    except proclimit.LeanCapError as e:
        return 1, str(e)
    except Exception as e:  # a timeout, or lake missing
        return 1, f"{type(e).__name__}: {e}"
    return r.returncode, (r.stdout or "") + (r.stderr or "")


def main(argv: list[str]) -> int:
    if len(argv) == 2 and argv[0] == "--output":
        rc, output = 0, Path(argv[1]).read_text(encoding="utf-8")
    elif len(argv) <= 1 and not (argv and argv[0].startswith("-")):
        root = Path(argv[0]) if argv else Path(__file__).resolve().parent.parent
        if not (root / CHECK_FILE).is_file():
            print(f"error: {root / CHECK_FILE} not found", file=sys.stderr)
            return 2
        rc, output = run(root)
    else:
        print(f"usage: {sys.argv[0]} [ROOT] | --output FILE", file=sys.stderr)
        return 2
    why = verdict(rc, output)
    if why:
        print(output.rstrip())
        for w in why:
            print(f"error: {w} (rule R2: no implemented_by/extern on any Risch declaration)")
        return 1
    print(COUNT.search(output).group(0) + ": no implemented_by/extern")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
