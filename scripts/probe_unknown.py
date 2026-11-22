#!/usr/bin/env python3
"""Probe for `risch` answering `unknown` on regular towers (ADR 0007, "D3: open conjecture").
Opt-in, not in CI.

18 inputs built to make B1 meet a root sum (irreducible quadratic denominators, `x^2 - 2`,
`x^2 + 1`, in exp, log-over-exp and exp-over-log towers). Each is run through `risch` (B1 with the
combined family, since ADR 0007's switch) and `rischV` (the shipped heuristic alone), and both
answers are compared with the recorded label. The conjecture predicts no `unknown` from `risch`.

Controls (rule 9):
* Live control: `rischV T4 psi` (Test/UnknownIffExample.lean) must answer `unknown`, which shows
  that the harness sees an `unknown` when the run produces one.
* Parser control: forged Lean outputs (an `UNKNOWN` answer, a missing RESULT line, a mislabeled
  answer) must each be reported as failures.

Run: python3 scripts/probe_unknown.py [--jobs N] [--dir DIR] [--timeout SECS] [--only ID,...]
Exit 0 iff every input matches its label, `risch` answers `unknown` nowhere, the live control
answers `unknown`, and every parser control is rejected. Exit 1 otherwise.
The full run took about 17 minutes sequentially on the main machine (2026-11-07).
"""

import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

HDR = """import Risch
namespace Risch.ProbeUnknown
open Risch Risch.Exp Risch.Run

def k {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral .. => "integral" | .notElementary => "notElementary"
  | .unknown _ => "UNKNOWN" | .invalidTower _ => "invalidTower"
def both {n : ℕ} (T : Tower n) (f : Lvl n) : String :=
  s!"RESULT risch={k (risch T f)} rischV={k (rischV T f)}"

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
-- (a) Q(x)(e^{1/(x^2-2)})
def Ta : Tower 1 := T0.snoc (.exp (1 / (x ^ 2 - 2)))
def ta : Lvl 1 := Lvl.t 0
def Xa : Lvl 1 := Lvl.up x
-- (b) Q(x)(e^x)(log(x^2-2))
def Te : Tower 1 := T0.snoc (.exp x)
def u : Lvl 1 := Lvl.up (x ^ 2 - 2)
theorem hu : u ≠ 0 := (_root_.map_ne_zero _).mpr (by decide +kernel)
def Tb : Tower 2 := Te.snoc (.log u hu)
def θ : Lvl 2 := Lvl.up (Lvl.t 0)
def L : Lvl 2 := Lvl.t 1
def X : Lvl 2 := Lvl.up (Lvl.up x)
-- (c) Q(x)(e^x)(e^{e^x/(x^2-2)})
def Tc : Tower 2 := Te.snoc (.exp (Lvl.t 0 / (Lvl.up x ^ 2 - 2)))
def tc : Lvl 2 := Lvl.t 1
-- (d) an exp step over (b): e^{log(x^2-2)/(x^2+1)}
def Td : Tower 3 := Tb.snoc (.exp (L / (X ^ 2 + 1)))
-- (f) Q(x)(e^x)(e^{x/2 + 1/(e^x (x^2-2))})
def Tf : Tower 2 := Te.snoc (.exp (Lvl.up x / 2 + 1 / (Lvl.t 0 * (Lvl.up x ^ 2 - 2))))
-- live control: T4 of Test/UnknownIffExample.lean
def T1 : Tower 1 := T0.snoc (.exp x)
def X1 : Lvl 1 := Lvl.up x
def T3 : Tower 2 := T1.snoc (.exp (X1 ^ 2))
def b0 : Lvl 2 := Lvl.up X1 / 2 - Lvl.up (Lvl.t 0) / ((1 - 2 * Lvl.up X1) * Lvl.t 1)
def T4 : Tower 3 := T3.snoc (.exp b0)
"""

NE, INT, UNK = "notElementary", "integral", "UNKNOWN"

# (id, tower, integrand, expected risch, expected rischV)
INPUTS = [
    ("a0", "Ta", "ta", NE, NE),
    ("a1", "Ta", "ta / (Xa ^ 2 - 2)", NE, NE),
    ("a2", "Ta", "ta / (Xa ^ 2 - 2) ^ 2", NE, NE),
    ("a3", "Ta", "ta ^ 2 / (Xa ^ 2 + 1)", NE, NE),
    ("b0", "Tb", "L", INT, INT),
    ("b1", "Tb", "θ * L", NE, NE),
    ("b2", "Tb", "L / (X ^ 2 - 2)", NE, NE),
    ("b3", "Tb", "θ * L / (X ^ 2 - 2)", NE, NE),
    ("b4", "Tb", "L / (θ + 1)", NE, NE),
    ("b5", "Tb", "L ^ 2 / (X ^ 2 - 2)", NE, NE),
    ("b6", "Tb", "θ / (X ^ 2 - 2) + L", NE, NE),
    ("b7", "Tb", "L * θ / (θ + X)", NE, NE),
    ("b8", "Tb", "1 / (L * (X ^ 2 - 2))", NE, NE),
    ("c0", "Tc", "tc", NE, NE),
    ("c1", "Tc", "tc / (X ^ 2 - 2)", NE, NE),
    ("d0", "Td", "Lvl.t 2", NE, NE),
    ("f0", "Tf", "Lvl.t 1", NE, NE),
    ("f1", "Tf", "Lvl.t 1 / (X ^ 2 - 2)", NE, NE),
]
# the live control: rischV must answer unknown (risch: notElementary since ADR 0007's D3 change)
CONTROL = ("ctl", "T4", "Lvl.t 2", NE, UNK)

RES = re.compile(r'"RESULT risch=(\w+) rischV=(\w+)"')


def judge(case, out):
    """Return None if `out` (Lean's output) matches `case`'s labels, else a failure message."""
    cid, _, _, er, ev = case
    m = RES.search(out)
    if not m:
        return f"{cid}: no RESULT line"
    r, v = m.group(1), m.group(2)
    if r == UNK and cid != "ctl":
        return f"{cid}: risch answered UNKNOWN (conjecture counterexample?)"
    if (r, v) != (er, ev):
        return f"{cid}: got risch={r} rischV={v}, expected risch={er} rischV={ev}"
    return None


def parser_controls():
    """Forged outputs that `judge` must reject. Returns the list of controls it wrongly accepted."""
    case = INPUTS[0]
    forged = [
        '"RESULT risch=UNKNOWN rischV=notElementary"',   # a risch unknown
        "error: Aborting evaluation",                     # no RESULT line
        '"RESULT risch=integral rischV=notElementary"',  # mislabeled answer
        '"RESULT risch=notElementary rischV=UNKNOWN"',   # rischV disagrees with its label
    ]
    return [f for f in forged if judge(case, f) is None]


def run_one(case, d, timeout):
    cid, tower, expr, _, _ = case
    path = os.path.join(d, f"Probe_{cid}.lean")
    with open(path, "w") as fh:
        fh.write(HDR + f"\n#eval both {tower} ({expr})\nend Risch.ProbeUnknown\n")
    t0 = time.time()
    try:
        p = proclimit.run_lean(["lake", "env", "lean", path], timeout=timeout)
        out = p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        out = "TIMEOUT"
    return case, out, time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--dir", default=os.path.expanduser("~/scratch/probe-unknown"))
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--only", default="", help="comma-separated ids (the control always runs)")
    a = ap.parse_args()

    bad = parser_controls()
    if bad:
        print("PARSER CONTROL FAILED: accepted", bad)
        return 1
    print("parser controls: all 4 forged outputs rejected")

    os.makedirs(a.dir, exist_ok=True)
    cases = [c for c in INPUTS if not a.only or c[0] in a.only.split(",")] + [CONTROL]
    fails = []
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for case, out, secs in ex.map(lambda c: run_one(c, a.dir, a.timeout), cases):
            msg = judge(case, out)
            print(f"{case[0]:4} {secs:7.1f}s {'ok' if msg is None else 'FAIL: ' + msg}")
            if msg:
                fails.append(msg)
    if fails:
        print(f"FAILED ({len(fails)})")
        return 1
    print(f"OK: {len(cases) - 1} inputs, no risch unknown; live control answered unknown")
    return 0


if __name__ == "__main__":
    sys.exit(main())
