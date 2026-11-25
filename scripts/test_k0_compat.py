"""Negative controls for Test/K0Compat.lean (ADR 0057 K0-2a, review M-5; CLAUDE.md rules 9, 9b).

Each control changes one frozen `Old` copy of main's definitions so that it differs from the generic
definition at `K = ℚ`, and requires the file to fail to compile, with an error at that definition's
own equation. A control that compiles, or fails only elsewhere, is a control failure (exit 1).

Run from the repository root: python3 scripts/test_k0_compat.py
"""
import os
import re
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

SRC = 'Test/K0Compat.lean'
CONTROLS = [
    ('R1 recip with k + 2 terms (the first review\'s recipBad)',
     "  ((List.range (k + 1)).map fun j => pC (a.coeff (k - j)) * pX ^ j).sum",
     "  ((List.range (k + 2)).map fun j => pC (a.coeff (k - j)) * pX ^ j).sum",
     'example : Old.recip = recip := rfl'),
    ('R2 detAux with the sign pattern flipped (the induction proof must fail)',
     "(if j % 2 = 0 then (1 : PQ) else -1)",
     "(if j % 2 = 1 then (1 : PQ) else -1)",
     "| cons r rs ih => simp only [Old.detAux, detAux, ih]"),
    ("R3 smul' truncated at T + 1",
     "  (List.range T).map fun k => nred μ (((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum)",
     "  (List.range (T + 1)).map fun k => nred μ (((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum)",
     "example : Old.smul' = smul' := rfl"),
    ('R4 leftInv comparing with 0 on the diagonal',
     "== if a = b then 1 else 0",
     "== if a = b then 0 else 0",
     "example : Old.leftInv = leftInv := rfl"),
    ('R5 checkMax without the constant cofactor',
     "  checkMaxAt C B c && c.w.natDegree == 0 && c.w != 0",
     "  checkMaxAt C B c && c.w != 0",
     "  simp only [Old.checkMax, checkMax, Old.checkMaxAt, checkMaxAt, mdet_eq]; rfl"),
]


def main():
    src = open(SRC).read()
    ok = True
    for name, old, new, at in CONTROLS:
        if src.count(old) != 1:
            print(f'SETUP ERROR | {name} | pattern occurs {src.count(old)} times')
            ok = False
            continue
        mutated = src.replace(old, new)
        lines = mutated.split('\n')
        with tempfile.TemporaryDirectory(dir=os.path.expanduser('~/scratch')) as d:
            path = os.path.join(d, 'K0CompatNeg.lean')
            open(path, 'w').write(mutated)
            r = proclimit.run_lean(['lake', 'env', 'lean', path], timeout=900)
        errs = sorted({int(m) for m in re.findall(r'K0CompatNeg\.lean:(\d+):\d+: error', r.stdout + r.stderr)})
        hit = [i for i in errs if at in lines[i - 1]]
        good = bool(hit)
        ok &= good
        print(f"{'PASS' if good else 'FAIL'} | {name} | error lines {errs} | at its own equation: {hit}")
    print('all controls behave' if ok else 'CONTROL FAILURE')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
