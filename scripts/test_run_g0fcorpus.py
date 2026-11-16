"""Self-test of scripts/run_g0fcorpus.py (rules 9, 9b): an honest run passes, and forged
fixtures are each refused for the intended reason.

Usage: ~/venvs/risch/bin/python -I scripts/test_run_g0fcorpus.py
Runs in correctness mode (--no-lock), on one or two entries each; fixtures go to ~/scratch."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RUN = [sys.executable, "-I", str(ROOT / "scripts" / "run_g0fcorpus.py"), "--no-lock"]
ENT = json.loads((ROOT / "corpus" / "g0f_entries.json").read_text())
CTL = json.loads((ROOT / "corpus" / "g0f_srcctl.json").read_text())
E3670 = next(e for e in ENT if e["line"] == 3670)


def run(work, name, entries=None, ctl=None, only="3670"):
    args = list(RUN) + ["--only", only]
    if entries is not None:
        f = work / f"{name}.entries.json"
        f.write_text(json.dumps(entries))
        args += ["--entries", str(f)]
    if ctl is not None:
        f = work / f"{name}.ctl.json"
        f.write_text(json.dumps(ctl))
        args += ["--srcctl", str(f)]
    r = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=1800)
    return r.returncode, r.stdout + r.stderr


def flip(key):
    return [[k, f, n, r, ("agree" if x == "differ" else "differ") if k == key else x]
            for k, f, n, r, x in CTL]


def main():
    base = Path.home() / "scratch"
    work = Path(tempfile.mkdtemp(prefix="test_run_g0fcorpus-", dir=base))
    fails = []
    # honest: passes (the real files, through the fixture path too)
    for name, kw in [("honest", {}), ("honest fixture", {"entries": [E3670], "ctl": CTL})]:
        rc, out = run(work, name.replace(" ", "_"), **kw)
        if rc != 0:
            fails.append(f"{name}: expected exit 0, got {rc}: {out[-400:]}")
    forged = [
        # the text is not at its source line (a changed constant, as in the forgery NEG3670)
        ("text moved off its source line",
         {"entries": [dict(E3670, integrand=E3670["integrand"].replace("1", "2", 1))], "ctl": CTL},
         "text not at"),
        # an entry pointing at a file that does not exist
        ("missing source file", {"entries": [dict(E3670, file="no-such.m")], "ctl": CTL},
         "text not at"),
        # a branch-combining forgery declared as agreeing
        ("forgery FORGE1 declared agreeing", {"entries": [E3670], "ctl": flip("FORGE1")},
         "control FORGE1"),
        # a same-function rewrite declared as differing
        ("rewrite SAME1 declared differing", {"entries": [E3670], "ctl": flip("SAME1")},
         "control SAME1"),
        # (The source check's flagging itself is exercised on every run by the forged controls
        # FORGE1-5 and NEG3670, printed through Lean; a fixture cannot forge it here, since the
        # producer reads the same text as the reference.)
        # a producer outcome outside the table (an integrand the producer refuses)
        ("producer outcome outside the table",
         {"entries": [dict(E3670, integrand="Sqrt[x]*Log[x]", phis=[])], "ctl": CTL},
         "expected produced"),
    ]
    for name, kw, want in forged:
        rc, out = run(work, name.replace(" ", "_"), **kw)
        if rc == 0 or want not in out:
            fails.append(f"{name}: expected a stop citing {want!r}, got rc={rc}: {out[-600:]}")
    if fails:
        print("test_run_g0fcorpus FAILED:\n  " + "\n  ".join(fails))
        return 1
    print(f"test_run_g0fcorpus passed (2 honest runs, {len(forged)} forged fixtures refused)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
