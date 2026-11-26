"""Negative controls for Test/K0Wrappers.lean (ADR 0057 K0-2b; CLAUDE.md rules 9, 9b).

Test/K0Wrappers.lean checks `type_of% Wrap.X = type_of% GC.X` for each pinned ℚ statement. Each
control appends one equation that must NOT hold and requires the file to fail there:
  W1 a wrapper against a different pinned statement (L_eq_bot vs L_basis);
  W2 the generic phiInf_unique at K = ℚ against ℚ's (amendment C's third condition: not the same type);
  W3 the generic IsExpansion-based exists_expansion at K = ℚ against ℚ's (different witness type);
  W4 a wrapper against a pinned statement with one hypothesis fewer (val_bridge vs val_bridge_inf).

It also runs the controls of Test/K0WrapperDeps.lean (no wrapper's proof reaches a pinned Q theorem
except through its statement; ADR 0057 amendments review M-1). Each control inserts declarations at the
file's marker line. The forged ones (D1-D4) must make `#check_wrapper_deps` fail, naming the forged
theorem; the honest one (D0) must pass:
  D0 (honest) a wrapper using atInf_equiv, which its statement reaches through phiInf: accepted;
  D1 the review's finding, phiInf_eq proved from Q's phiInf_unique;
  D2 the same proof through a helper lemma in the root namespace;
  D3 through a helper inside Risch.GC.K (a walk that stops at the generic chain misses it);
  D4 through a private helper;
  D5 another pinned theorem (irreducible_atInf) used by a proof, not its statement: flagged;
  D6 atInf_equiv used other than as the definition of phiInf (destructured): flagged;
  D7 (honest; the named exception, lead 2026-11-26) atInf_equiv only through Classical.choose_spec,
     from a statement that does not mention phiInf: accepted.

Run from the repository root: python3 scripts/test_k0_wrappers.py
"""
import os
import re
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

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

DEPS = 'Test/K0WrapperDeps.lean'
MARKER = '-- controls (scripts/test_k0_wrappers.py) are inserted here\n'
HYP = '(C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]'
EQ = 'Risch.GC.K.phiInf C = Risch.GC.phiInf C'
QPROOF = ('by\n  have hspec := Classical.choose_spec (Risch.GC.K.atInf_equiv (C := C))\n'
          '  exact (Risch.GC.phiInf_unique C _).1 ⟨hspec.1, hspec.2.1⟩\n')
DEPS_CONTROLS = [
    ('D0 honest: atInf_equiv reached through the statement (phiInf)', None,
     f'theorem Risch.K0.Wrap.okD0 {HYP} : Risch.GC.phiInf C (Risch.GC.xF C) = (Risch.GC.xF C.atInf)⁻¹ :=\n'
     '  (Classical.choose_spec (Risch.GC.atInf_equiv (C := C))).1\n'),
    ('D1 phiInf_eq from Q\'s phiInf_unique', 'Risch.K0.Wrap.badD1',
     f'theorem Risch.K0.Wrap.badD1 {HYP} : {EQ} := {QPROOF}'),
    ('D2 through a root-namespace helper', 'Risch.K0.Wrap.badD2',
     f'theorem k0ctlHelper {HYP} : {EQ} := {QPROOF}'
     f'theorem Risch.K0.Wrap.badD2 {HYP} : {EQ} := k0ctlHelper C\n'),
    ('D3 through a helper inside Risch.GC.K', 'Risch.K0.Wrap.badD3',
     f'theorem Risch.GC.K.k0ctlHelper {HYP} : {EQ} := {QPROOF}'
     f'theorem Risch.K0.Wrap.badD3 {HYP} : {EQ} := Risch.GC.K.k0ctlHelper C\n'),
    ('D4 through a private helper', 'Risch.K0.Wrap.badD4',
     f'private theorem k0ctlPriv {HYP} : {EQ} := {QPROOF}'
     f'theorem Risch.K0.Wrap.badD4 {HYP} : {EQ} := k0ctlPriv C\n'),
    ('D5 another pinned theorem through a proof', 'Risch.K0.Wrap.badD5',
     f'theorem Risch.K0.Wrap.badD5 {HYP} : Irreducible C.atInf.toPolyK := Risch.GC.irreducible_atInf C\n',
     'Risch.GC.irreducible_atInf'),
    ('D6 atInf_equiv destructured, not through phiInf', 'Risch.K0.Wrap.badD6',
     f'theorem Risch.K0.Wrap.badD6 {HYP} : ∃ φ : Risch.GC.FF C ≃+* Risch.GC.FF C.atInf, '
     'φ (Risch.GC.xF C) = (Risch.GC.xF C.atInf)⁻¹ := by\n'
     '  obtain ⟨φ, h1, -⟩ := Risch.GC.atInf_equiv (C := C)\n  exact ⟨φ, h1⟩\n',
     'Risch.GC.atInf_equiv'),
    ('D7 honest: atInf_equiv only through Classical.choose_spec (the named exception)', None,
     f'theorem Risch.K0.Wrap.okD7 {HYP} : ∃ φ : Risch.GC.FF C ≃+* Risch.GC.FF C.atInf, '
     'φ (Risch.GC.xF C) = (Risch.GC.xF C.atInf)⁻¹ :=\n'
     '  ⟨_, (Classical.choose_spec (Risch.GC.atInf_equiv (C := C))).1⟩\n'),
]


def run_lean(body, name):
    with tempfile.TemporaryDirectory(dir=os.path.expanduser('~/scratch')) as d:
        path = os.path.join(d, name)
        open(path, 'w').write(body)
        r = proclimit.run_lean(['lake', 'env', 'lean', path], timeout=900)
    return r.stdout + r.stderr


def deps_controls():
    src = open(DEPS).read()
    assert src.count(MARKER) == 1, 'marker line missing in ' + DEPS
    ok = True
    for name, forged, text, *pin in DEPS_CONTROLS:
        pin = pin[0] if pin else 'Risch.GC.phiInf_unique'
        out = run_lean(src.replace(MARKER, MARKER + text + '\n'), 'K0WrapperDepsNeg.lean')
        errs = re.findall(r'K0WrapperDepsNeg\.lean:\d+:\d+: error', out)
        if forged is None:
            good = not errs and 'wrapper dependency check passed' in out
        else:
            good = (len(errs) == 1 and 'beyond their statements' in out and forged + ':' in out
                    and pin in out)
        ok &= good
        print(f"{'PASS' if good else 'FAIL'} | {name} | errors {len(errs)}")
    return ok


def main():
    src = open(SRC).read()
    base_lines = src.count('\n')
    ok = True
    for name, line in CONTROLS:
        body = src + line + '\n'
        with tempfile.TemporaryDirectory(dir=os.path.expanduser('~/scratch')) as d:
            path = os.path.join(d, 'K0WrappersNeg.lean')
            open(path, 'w').write(body)
            r = proclimit.run_lean(['lake', 'env', 'lean', path], timeout=900)
        errs = sorted({int(m) for m in re.findall(r'K0WrappersNeg\.lean:(\d+):\d+: error', r.stdout + r.stderr)})
        good = errs == [base_lines + 1]
        ok &= good
        print(f"{'PASS' if good else 'FAIL'} | {name} | error lines {errs} (expected [{base_lines + 1}])")
    ok &= deps_controls()
    print('all controls behave' if ok else 'CONTROL FAILURE')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
