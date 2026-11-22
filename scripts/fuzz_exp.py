#!/usr/bin/env python3
"""Differential fuzz set on exp towers (P11a; ADR 0005 "P11a status 3"). Opt-in, not in CI.

Integrands are elementary or non-elementary **by construction**, and `runU`'s answer is compared
with the label; every `int` answer's certificate must pass `checkTowerIntegral`.

* Elementary: f = D v with v = sum_i y_i th^i (i in {-1, 1, 2}), sometimes + c * D(u)/u.
  Expected: int (certificate checked).
* Non-elementary: f = (D y0 + eta*y0 + c/(x - a)) * th, c != 0, y0 a polynomial, eta = D(th)/th.
  Dw + eta*w = c/(x - a) has no solution w one level down (a pole of order k of w at x = a gives
  order k + 1 on the left; a polynomial w gives a polynomial left side; over Q(x)(log x) and
  Q(x)(e^x) compare coefficients in log x, resp. Laurent coefficients in e^x, first).
  Expected: no.
* Control: one deliberately mislabeled case (D(x e^x) labeled "no"). The run must report it as
  MISMATCH, or the harness itself is broken (exit 2).

Towers: Q(x)(e^x), Q(x)(e^{x^2}), Q(x)(log x)(e^x), Q(x)(e^x)(e^{x^2}); 5 + 5 cases each.

Run: python3 scripts/fuzz_exp.py [--seed S] [--jobs N] [--dir DIR] [--timeout SECS]
Exit 0 iff every labeled case agrees and the control is reported as MISMATCH.
"""

import argparse
import concurrent.futures as cf
import os
import random
import re
import subprocess
import time
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

HDR = """import Risch
namespace Risch.FuzzExp
open Risch Risch.Exp Risch.Run
def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def summary {n : ℕ} {T : Tower n} (f : Lvl n) : RunResU T → String
  | .int v l r => s!"int cert={checkTowerIntegral T f (certOf v l r)}" | .no => "no"
  | .undecided _ => "undecided" | .internalError => "internalError"
  | .notYetImplemented => "notYetImplemented"
"""

TOWERS = {
    "E1": ("def T : Tower 1 := T0.snoc (.exp x)\ndef X : Lvl 1 := Lvl.up x\n"
           "def th : Lvl 1 := Lvl.t 0\ndef eta : Lvl 1 := 1\n", "Lvl 1", False),
    "E2": ("def T : Tower 1 := T0.snoc (.exp (x ^ 2))\ndef X : Lvl 1 := Lvl.up x\n"
           "def th : Lvl 1 := Lvl.t 0\ndef eta : Lvl 1 := 2 * X\n", "Lvl 1", False),
    "LE": ("def TL : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))\n"
           "def T : Tower 2 := TL.snoc (.exp (Lvl.up x))\n"
           "def X : Lvl 2 := Lvl.up (Lvl.up x)\ndef L : Lvl 2 := Lvl.up (Lvl.t 0)\n"
           "def th : Lvl 2 := Lvl.t 1\ndef eta : Lvl 2 := 1\n", "Lvl 2", True),
    "EE": ("def T1 : Tower 1 := T0.snoc (.exp x)\n"
           "def T : Tower 2 := T1.snoc (.exp (Lvl.up (x ^ 2)))\n"
           "def X : Lvl 2 := Lvl.up (Lvl.up x)\ndef E : Lvl 2 := Lvl.up (Lvl.t 0)\n"
           "def th : Lvl 2 := Lvl.t 1\ndef eta : Lvl 2 := 2 * X\n", "Lvl 2", False),
}


def gen(rng):
    def c():
        return rng.choice([-3, -2, -1, 1, 2, 3])

    def poly(deg):
        return " + ".join(f"({c()} : LV) * X ^ {i}" for i in range(rng.randint(0, deg) + 1))

    def coeff(have_l):
        p = poly(2)
        if have_l and rng.random() < 0.6:
            p = f"({p}) + ({c()} : LV) * L"
        if rng.random() < 0.4:
            p = f"({p}) / (X + {rng.randint(1, 4)})"
        return p

    def elem(have_l):
        ex = rng.sample([-1, 1, 2], rng.randint(1, 2))
        v = " + ".join(f"({coeff(have_l)}) * th ^ ({i} : ℤ)" for i in ex)
        f = f"T.D ({v})"
        if rng.random() < 0.3:
            f += f" + ({c()} : LV) * T.D (th + X) / (th + X)"
        return f, "int"

    def nonelem(have_l):
        y0 = poly(2)
        if have_l and rng.random() < 0.6:
            y0 = f"({y0}) + ({c()} : LV) * L"
        a = rng.randint(-3, 3)
        return f"(T.D ({y0}) + eta * ({y0}) + ({c()} : LV) / (X - {a})) * th", "no"

    cases = []
    for tw, (_, _, have_l) in TOWERS.items():
        cases += [(tw,) + elem(have_l) for _ in range(5)]
        cases += [(tw,) + nonelem(have_l) for _ in range(5)]
    cases.append(("E1", "T.D (X * th)", "no"))  # CONTROL: mislabeled
    return cases


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=11)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--dir", default=os.path.expanduser("~/scratch/fuzz-exp-run"))
    ap.add_argument("--timeout", type=int, default=900)
    args = ap.parse_args()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    os.makedirs(args.dir, exist_ok=True)
    cases = gen(random.Random(args.seed))
    files = []
    for i, (tw, f, exp) in enumerate(cases):
        src, lv, _ = TOWERS[tw]
        path = os.path.join(args.dir, f"C{i:02d}.lean")
        with open(path, "w") as fh:
            fh.write(HDR + src + f"def f : {lv} := {f.replace('LV', lv)}\n"
                     f"#eval s!\"case {i} {tw} expected={exp} got={{summary f (runU T f)}}\"\n"
                     "end Risch.FuzzExp\n")
        files.append(path)

    def run(path):
        t = time.time()
        try:
            out = proclimit.run_lean(["lake", "env", "lean", path], cwd=root,
                                     timeout=args.timeout).stdout
        except subprocess.TimeoutExpired:
            out = "TIMEOUT"
        return path, round(time.time() - t), out

    ok = bad = none = 0
    control_flagged = False
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        for path, secs, out in ex.map(run, files):
            m = re.search(r'case (\d+) (\w+) expected=(\w+) got=(\w+)( cert=(\w+))?', out)
            if not m:
                print(f"NO RESULT {os.path.basename(path)} {secs}s {out.strip()[:200]}")
                none += 1
                continue
            i, tw, exp, got, _, cert = m.groups()
            good = got == exp and (got != "int" or cert == "true")
            control = int(i) == len(cases) - 1
            tag = "OK      " if good else "MISMATCH"
            print(f"{tag} case {i:>2} {tw} {secs:>4}s expected={exp} got={got} "
                  f"{'cert=' + cert if cert else ''}{' (control)' if control else ''}")
            if control:
                control_flagged = not good
            else:
                ok += good
                bad += not good
    print(f"seed={args.seed} agree={ok} mismatch={bad} noresult={none} "
          f"control_flagged={control_flagged}")
    if not control_flagged:
        print("HARNESS BROKEN: the mislabeled control was not reported")
        raise SystemExit(2)
    raise SystemExit(0 if bad == 0 and none == 0 else 1)


if __name__ == "__main__":
    main()
