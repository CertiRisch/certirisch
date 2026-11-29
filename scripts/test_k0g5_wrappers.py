"""Negative controls for the G5 scope of Test/K0WrapperDeps.lean's `#check_div_wrappers` (debt 21 S5-S8;
CLAUDE.md rules 9, 9b). Split from scripts/test_k0_wrappers.py (lead, 2026-11-29): with the 37 wrapped G5
modules imported, each compile of the full file takes ~74 s, and the 26 controls together outgrew the
900 s self-test limit in local CI.

The controls compile a narrow copy of Test/K0WrapperDeps.lean, derived here from the committed file's text
(so the check's code is the committed code, not a second copy):
  - the imports are only the wrapped G5 modules (`import Risch.K0.Wrappers` dropped);
  - `wrapModules` is `g5Modules` (the divisor and places modules, which the narrow copy does not import,
    dropped), and the theorem-count floor is `G5_FLOOR` (180 G5 theorems at S8);
  - the requirement that every pinned theorem of `inPlace` be in scope is dropped (they are divisor and
    places theorems), and so is `#check_wrapper_deps` (it checks `Risch.K0.Wrap`, not imported here).
The full check, with every scope, still runs on the committed file in the test suite, and its divisor and
places controls stay in scripts/test_k0_wrappers.py.

Baseline (honest): the narrow copy passes, with "divisor wrapper check passed (N theorems in 37 modules".
Controls:
  G1 a G5 theorem proved directly from a Q G5 theorem (inR_zero), not through Risch.G5.K: flagged;
  G2 (honest) the same statement proved from Risch.G5.K.inR_zeroK, as the wrapper is: accepted;
  G3 the scope with `g5Modules` dropped from `wrapModules`: fails the theorem-count floor;
  G4 the G5 modules listed but their imports dropped: fails the per-module guard (S5's first draft
     listed them without importing them; the count did not notice, G1-G3 did).

Run from the repository root: python3 scripts/test_k0g5_wrappers.py
"""
import os
import re
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

DEPS = 'Test/K0WrapperDeps.lean'
JOBS = int(os.environ.get('K0G5_WRAPPERS_JOBS', '4'))
MARKER = '-- controls (scripts/test_k0_wrappers.py) are inserted here\n'
G5_FLOOR = 170
HYP2 = '(C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)]'
FULL_SCOPE = 'def wrapModules : List Name := divModules ++ placesModules ++ g5Modules'
G5_SCOPE = 'def wrapModules : List Name := g5Modules'
BATCH1 = ''.join(f'import Risch.G5.{m}\n' for m in ['Sound', 'Run', 'Kprime5', 'RiemPlace', 'RiemReduced',
                 'RedPrincipal', 'RedOverPl', 'RedDS2', 'RedInfVal', 'RedBridge'])

# (old, new): each must occur exactly once in the committed file.
NARROW = [
    ('import Risch.K0.Wrappers\n', ''),
    (FULL_SCOPE, G5_SCOPE),
    ('  if thms.size < 410 then throwError', f'  if thms.size < {G5_FLOOR} then throwError'),
    ('  for n in inPlace do\n    unless thms.contains n do throwError',
     '  for n in ([] : List Name) do\n    unless thms.contains n do throwError'),
    ('\n#check_wrapper_deps\n', '\n'),
]

# Declarations inserted at the marker: (name, forged theorem or None if honest, text).
INSERT_CONTROLS = [
    ('G1 G5 theorem from Q\'s inR_zero, not through Risch.G5.K', 'Risch.K0.DivCtl.badG1',
     f'theorem Risch.K0.DivCtl.badG1 {HYP2} : Risch.G5.InR C 0 0 := Risch.G5.inR_zero C\n'),
    ('G2 honest: G5 theorem from Risch.G5.K.inR_zeroK', None,
     f'theorem Risch.K0.DivCtl.okG2 {HYP2} : Risch.G5.InR C 0 0 := Risch.G5.K.inR_zeroK C\n'),
]

# Edits of the narrow copy's check: (name, old, new, expected message).
SCOPE_CONTROLS = [
    ('G3 g5Modules dropped from the scope', G5_SCOPE, 'def wrapModules : List Name := []',
     'the scope is wrong'),
    ('G4 the G5 modules listed but not imported (S5\'s first draft)', BATCH1, '',
     'wrapper module Risch.G5.Sound is not imported'),
]


def narrow(src):
    for old, new in NARROW:
        assert src.count(old) == 1, f'narrowing: {old!r} does not occur exactly once in {DEPS}'
        src = src.replace(old, new)
    assert MARKER in src, 'marker line missing in ' + DEPS
    return src


def run_lean(body):
    with tempfile.TemporaryDirectory(dir=os.path.expanduser('~/scratch')) as d:
        path = os.path.join(d, 'K0G5WrapperDepsNeg.lean')
        open(path, 'w').write(body)
        r = proclimit.run_lean(['lake', 'env', 'lean', path], timeout=900)
    out = r.stdout + r.stderr
    return out, re.findall(r'K0G5WrapperDepsNeg\.lean:\d+:\d+: error', out)


def main():
    src = narrow(open(DEPS).read())
    jobs = [('baseline (honest): the narrow copy passes', None, src, None)]
    for name, forged, text in INSERT_CONTROLS:
        jobs.append((name, forged, src.replace(MARKER, MARKER + text + '\n'), None))
    for name, old, new, msg in SCOPE_CONTROLS:
        assert src.count(old) == 1, f'{name}: text to mutate does not occur exactly once'
        jobs.append((name, 'scope', src.replace(old, new), msg))

    def one(job):
        name, forged, body, msg = job
        out, errs = run_lean(body)
        if forged is None:
            good = not errs and 'divisor wrapper check passed (' in out and ' in 37 modules' in out
        elif forged == 'scope':
            good = len(errs) == 1 and msg in out
        else:
            good = len(errs) == 1 and 'do not use the generic chain' in out and forged in out
        n = re.search(r'divisor wrapper check passed \((\d+) theorems', out)
        return name, good, len(errs), (n.group(1) if n else '-')

    ok = True
    with ThreadPoolExecutor(max_workers=JOBS) as ex:
        for name, good, ne, n in ex.map(one, jobs):
            ok &= good
            print(f"{'PASS' if good else 'FAIL'} | {name} | errors {ne} | theorems {n}", flush=True)
    print('all controls behave' if ok else 'CONTROL FAILURE')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
