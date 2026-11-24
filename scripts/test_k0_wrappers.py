"""Negative controls for Test/K0Wrappers.lean (ADR 0057 K0-2b; CLAUDE.md rules 9, 9b).

Test/K0Wrappers.lean checks `type_of% Wrap.X = type_of% GC.X` for each pinned ℚ statement. Each
control appends one equation that must NOT hold and requires the file to fail there:
  W1 a wrapper against a different pinned statement (L_eq_bot vs L_basis);
  W2 the generic phiInf_unique at K = ℚ against ℚ's (amendment C's third condition: not the same type);
  W3 the generic IsExpansion-based exists_expansion at K = ℚ against ℚ's (different witness type);
  W4 a wrapper against a pinned statement with one hypothesis fewer (val_bridge vs val_bridge_inf).

Run from the repository root: python3 scripts/test_k0_wrappers.py
"""
import os
import re
import subprocess
import sys
import tempfile

SRC = 'Test/K0Wrappers.lean'
CONTROLS = [
    ('W1 L_eq_bot against L_basis',
     'example : type_of% @Risch.K0.Wrap.L_eq_bot = type_of% @Risch.GC.L_basis := rfl'),
    ('W2 generic phiInf_unique at Q against Q\'s',
     'example : type_of% @Risch.GC.K.phiInf_unique (K := ℚ) = type_of% @Risch.GC.phiInf_unique := rfl'),
    ('W3 generic exists_expansion at Q against Q\'s',
     'example : type_of% @Risch.GC.K.exists_expansion (K := ℚ) = type_of% @Risch.GC.exists_expansion := rfl'),
    ('W4 val_bridge against val_bridge_inf',
     'example : type_of% @Risch.K0.Wrap.val_bridge = type_of% @Risch.GC.val_bridge_inf := rfl'),
]


def main():
    src = open(SRC).read()
    base_lines = src.count('\n')
    ok = True
    for name, line in CONTROLS:
        body = src + line + '\n'
        with tempfile.TemporaryDirectory(dir=os.path.expanduser('~/scratch')) as d:
            path = os.path.join(d, 'K0WrappersNeg.lean')
            open(path, 'w').write(body)
            r = subprocess.run(['lake', 'env', 'lean', path], capture_output=True, text=True)
        errs = sorted({int(m) for m in re.findall(r'K0WrappersNeg\.lean:(\d+):\d+: error', r.stdout + r.stderr)})
        good = errs == [base_lines + 1]
        ok &= good
        print(f"{'PASS' if good else 'FAIL'} | {name} | error lines {errs} (expected [{base_lines + 1}])")
    print('all controls behave' if ok else 'CONTROL FAILURE')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
