"""Negative controls for Test/K0Wrappers.lean (ADR 0057 K0-2b; CLAUDE.md rules 9, 9b).

Test/K0Wrappers.lean checks `type_of% Wrap.X = type_of% GC.X` for each pinned ℚ statement. Each
control appends one equation that must NOT hold and requires the file to fail there:
  W1 the wrapper against a different statement (checkPrin_complete vs checkPrin_complete_of; debt 21
     S3 folded in the other wrappers, so W1 and W4 no longer name Risch.K0.Wrap copies);
  W2 the generic phiInf_unique at K = ℚ against ℚ's (amendment C's third condition: not the same type);
  W3 the generic IsExpansion-based exists_expansion at K = ℚ against ℚ's (different witness type);
  W4 a pinned statement against one with one hypothesis fewer (val_bridge vs val_bridge_inf).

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
  D7 atInf_equiv through Classical.choose_spec, in a theorem whose statement does not mention phiInf
     (not through phiInf's definition; lead, 2026-11-27): flagged;
  D8 (honest; the named exception, lead 2026-11-26/27) choose_spec in a theorem whose statement is
     about phiInf: accepted;
  D9 (honest) D7's statement proved through phiInf and its spec lemma phiInf_xF, so reaching
     atInf_equiv only through phiInf's definition (its auxiliary proof phiInf._proof_k): accepted.
     (The statement carries irreducible_atInf, which phiInf's instance factAtInf uses and which the
     exception does not cover, as an optParam.)
  D10 (forgery) a theorem named Risch.GC.phiInf._proof_9 := atInf_equiv, which phiInf does not use, and
     a wrapper through it: flagged;
  D11 atInf_equiv destructured in a theorem whose statement mentions phiInf (the exception covers only
     Classical.choose/choose_spec's proof argument, even there): flagged.

The same file's `#check_div_wrappers` (debt 21 S2) checks every theorem of the ℚ divisor proof modules,
and every theorem in `Risch.K0.DivCtl` inserted here. Its controls:
  E1 a divisor theorem proved from Q's phiInf_unique, beyond its statement: flagged;
  E2 a divisor theorem whose proof does not use Risch.GC.K (a Q proof kept): flagged;
  E3 (honest) one proved from the generic theorem: accepted;
  E4 a pinned theorem (irreducible_atInf) used by a proof whose statement's structure (OrderBasis)
     does not involve it: flagged;
  E5 (honest) a proof reaching irreducible_atInf only through the constructor of a structure its
     statement names (SuppFacts, whose fields need the Fact instance at infinity): accepted (the walk
     reads a structure's constructors as part of what a statement means; debt 21 S2).
Debt 21 S3 extends the scope to the places modules and requires every pinned theorem but G5's to be
in it. Its control:
  F1 a places-layer pinned theorem (span_eq_integralClosure) used by a proof that also uses
     Risch.GC.K, beyond its statement: flagged.
Debt 21 S5 extends the scope to the ℚ G5 proof modules (`g5Modules`) and accepts Risch.G5.K as the
generic chain. Its controls:
  G1 a G5 theorem proved directly from a Q G5 theorem (inR_zero), not through Risch.G5.K: flagged;
  G2 (honest) the same statement proved from Risch.G5.K.inR_zeroK, as the wrapper is: accepted;
  G3 the scope with `g5Modules` dropped from `wrapModules`: fails the theorem-count floor;
  G4 the G5 modules listed but their imports dropped: fails the per-module guard (S5's first draft
     listed them without importing them; the count did not notice, G1-G3 did).
Debt 21 S6 adds batch 2's modules to `g5Modules` (and their kept-Q theorems to `keptQ`); the G
controls cover it unchanged.

Run from the repository root: python3 scripts/test_k0_wrappers.py
"""
import os
import re
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

SRC = 'Test/K0Wrappers.lean'
CONTROLS = [
    ('W1 checkPrin_complete against checkPrin_complete_of',
     'example : type_of% @Risch.K0.Wrap.checkPrin_complete = type_of% @Risch.G5.checkPrin_complete_of := rfl'),
    ('W2 generic phiInf_unique at Q against Q\'s',
     'example : type_of% @Risch.GC.K.phiInf_unique (K := ℚ) = type_of% @Risch.GC.phiInf_unique := rfl'),
    ('W3 generic exists_expansion at Q against Q\'s',
     'example : type_of% @Risch.GC.K.exists_expansion (K := ℚ) = type_of% @Risch.GC.exists_expansion := rfl'),
    ('W4 val_bridge against val_bridge_inf',
     'example : type_of% @Risch.GC.val_bridge = type_of% @Risch.GC.val_bridge_inf := rfl'),
]

DEPS = 'Test/K0WrapperDeps.lean'
JOBS = int(os.environ.get('K0_WRAPPERS_JOBS', '4'))
MARKER = '-- controls (scripts/test_k0_wrappers.py) are inserted here\n'
HYP = '(C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]'
EQ = 'Risch.GC.K.phiInf C = Risch.GC.phiInf C'
QPROOF = ('by\n  have hspec := Classical.choose_spec (Risch.GC.K.atInf_equiv (C := C))\n'
          '  exact (Risch.GC.phiInf_unique C _).1 ⟨hspec.1, hspec.2.1⟩\n')
HYP2 = '(C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)]'
SUPP = ('(B : Risch.GC.OrderBasis) (mc : Risch.GC.MaxCert) (Bi : Risch.GC.OrderBasis) (mci : Risch.GC.MaxCert) '
        '(s : Risch.GC.WSupp)')
DIV_CONTROLS = [
    ('E1 divisor theorem from Q\'s phiInf_unique', 'Risch.K0.DivCtl.badE1',
     f'theorem Risch.K0.DivCtl.badE1 {HYP} : {EQ} := by\n  have _ := Risch.GC.K.irrQZ\n'
     '  have hspec := Classical.choose_spec (Risch.GC.K.atInf_equiv (C := C))\n'
     '  exact (Risch.GC.phiInf_unique C _).1 ⟨hspec.1, hspec.2.1⟩\n',
     'Risch.GC.phiInf_unique', 'beyond their statements'),
    ('E2 divisor theorem with a Q proof', 'Risch.K0.DivCtl.badE2',
     f'theorem Risch.K0.DivCtl.badE2 {HYP2} : Risch.GC.xF C ≠ 0 := Risch.GC.xF_ne_zero C\n',
     'Risch.K0.DivCtl.badE2', 'do not use the generic chain'),
    ('E3 honest: divisor theorem from the generic one', None,
     f'theorem Risch.K0.DivCtl.okE3 {HYP2} : Risch.GC.xF C ≠ 0 := Risch.GC.K.xF_ne_zero C\n'),
    ('E4 irreducible_atInf through a proof, statement with an unrelated structure', 'Risch.K0.DivCtl.badE4',
     f'theorem Risch.K0.DivCtl.badE4 {HYP2} (B : Risch.GC.OrderBasis) : B = B ∧ Irreducible C.atInf.toPolyK :=\n'
     '  (fun _ => ⟨rfl, Risch.GC.irreducible_atInf C⟩) Risch.GC.K.irrQZ\n',
     'Risch.GC.irreducible_atInf', 'beyond their statements'),
    ('E5 honest: irreducible_atInf only through SuppFacts\' constructor', None,
     f'theorem Risch.K0.DivCtl.okE5 {HYP2} {SUPP} (h : Risch.GC.SuppFacts C B mc Bi mci s) :\n'
     '    Risch.GC.SuppFacts C B mc Bi mci s :=\n'
     '  (fun _ => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩) Risch.GC.K.irrQZ\n'),
    ('F1 a places pinned theorem through a K-using proof', 'Risch.K0.DivCtl.badF1',
     f'theorem Risch.K0.DivCtl.badF1 {HYP2} (B : Risch.GC.OrderBasis) (c : Risch.GC.MaxCert)\n'
     '    (h : Risch.GC.checkMax C B c = true) : True :=\n'
     '  (fun _ _ => trivial) Risch.GC.K.irrQZ (Risch.GC.span_eq_integralClosure C B c h)\n',
     'Risch.GC.span_eq_integralClosure', 'beyond their statements'),
    ('G1 G5 theorem from Q\'s inR_zero, not through Risch.G5.K', 'Risch.K0.DivCtl.badG1',
     f'theorem Risch.K0.DivCtl.badG1 {HYP2} : Risch.G5.InR C 0 0 := Risch.G5.inR_zero C\n',
     'Risch.K0.DivCtl.badG1', 'do not use the generic chain'),
    ('G2 honest: G5 theorem from Risch.G5.K.inR_zeroK', None,
     f'theorem Risch.K0.DivCtl.okG2 {HYP2} : Risch.G5.InR C 0 0 := Risch.G5.K.inR_zeroK C\n'),
]

# Controls that edit the check itself rather than insert declarations: (name, old, new, expected message).
SCOPE_CONTROLS = [
    ('G3 g5Modules dropped from the scope',
     'def wrapModules : List Name := divModules ++ placesModules ++ g5Modules',
     'def wrapModules : List Name := divModules ++ placesModules',
     'the scope is wrong'),
    ('G4 the G5 modules listed but not imported (S5\'s first draft)',
     ''.join(f'import Risch.G5.{m}\n' for m in ['Sound', 'Run', 'Kprime5', 'RiemPlace', 'RiemReduced',
             'RedPrincipal', 'RedOverPl', 'RedDS2', 'RedInfVal', 'RedBridge']), '',
     'wrapper module Risch.G5.Sound is not imported'),
]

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
    ('D7 choose_spec of atInf_equiv, statement without phiInf', 'Risch.K0.Wrap.badD7',
     f'theorem Risch.K0.Wrap.badD7 {HYP} : ∃ φ : Risch.GC.FF C ≃+* Risch.GC.FF C.atInf, '
     'φ (Risch.GC.xF C) = (Risch.GC.xF C.atInf)⁻¹ :=\n'
     '  ⟨_, (Classical.choose_spec (Risch.GC.atInf_equiv (C := C))).1⟩\n',
     'Risch.GC.atInf_equiv'),
    ('D8 honest: choose_spec in a statement about phiInf (the named exception)', None,
     f'theorem Risch.K0.Wrap.okD8 {HYP} : Risch.GC.phiInf C (Risch.GC.xF C) = (Risch.GC.xF C.atInf)⁻¹ :=\n'
     '  (Classical.choose_spec (Risch.GC.atInf_equiv (C := C))).1\n'),
    ('D9 honest: D7\'s statement through phiInf_xF', None,
     f'theorem Risch.K0.Wrap.okD9 {HYP} (_h : Irreducible C.atInf.toPolyK := Risch.GC.irreducible_atInf C) : ∃ φ : Risch.GC.FF C ≃+* Risch.GC.FF C.atInf, '
     'φ (Risch.GC.xF C) = (Risch.GC.xF C.atInf)⁻¹ :=\n'
     '  ⟨Risch.GC.phiInf C, Risch.GC.phiInf_xF C⟩\n'),
    ('D10 forged phiInf._proof_9 not used by phiInf', 'Risch.K0.Wrap.badD10',
     f'theorem Risch.GC.phiInf._proof_9 {HYP} : ∃ φ : Risch.GC.FF C ≃+* Risch.GC.FF C.atInf, '
     'φ (Risch.GC.xF C) = (Risch.GC.xF C.atInf)⁻¹ ∧ '
     'φ (Risch.GC.yF C) = Risch.GC.yF C.atInf * ((Risch.GC.xF C.atInf) ^ C.infExp)⁻¹ :=\n'
     '  Risch.GC.atInf_equiv C\n'
     f'theorem Risch.K0.Wrap.badD10 {HYP} : ∃ φ : Risch.GC.FF C ≃+* Risch.GC.FF C.atInf, '
     'φ (Risch.GC.xF C) = (Risch.GC.xF C.atInf)⁻¹ :=\n'
     '  let ⟨φ, h, _⟩ := Risch.GC.phiInf._proof_9 C; ⟨φ, h⟩\n',
     'Risch.GC.atInf_equiv'),
    ('D11 atInf_equiv destructured, statement mentions phiInf', 'Risch.K0.Wrap.badD11',
     f'theorem Risch.K0.Wrap.badD11 {HYP} : Risch.GC.phiInf C = Risch.GC.phiInf C ∧ '
     '∃ φ : Risch.GC.FF C ≃+* Risch.GC.FF C.atInf, φ (Risch.GC.xF C) = (Risch.GC.xF C.atInf)⁻¹ := by\n'
     '  obtain ⟨φ, h1, -⟩ := Risch.GC.atInf_equiv (C := C)\n  exact ⟨rfl, φ, h1⟩\n',
     'Risch.GC.atInf_equiv'),
]


def run_lean(body, name):
    with tempfile.TemporaryDirectory(dir=os.path.expanduser('~/scratch')) as d:
        path = os.path.join(d, name)
        open(path, 'w').write(body)
        r = proclimit.run_lean(['lake', 'env', 'lean', path], timeout=900)
    return r.stdout + r.stderr


def deps_controls():
    """Runs the D and E controls, JOBS at a time (each compile reads the whole library: ~50 s)."""
    src = open(DEPS).read()
    assert src.count(MARKER) == 1, 'marker line missing in ' + DEPS
    items = [(n, f, t, (p[0] if p else 'Risch.GC.phiInf_unique'), (p[1] if len(p) > 1 else 'beyond their statements'))
             for n, f, t, *p in DEPS_CONTROLS + DIV_CONTROLS]

    def one(item):
        name, forged, text, pin, msg = item
        out = run_lean(src.replace(MARKER, MARKER + text + '\n'), 'K0WrapperDepsNeg.lean')
        errs = re.findall(r'K0WrapperDepsNeg\.lean:\d+:\d+: error', out)
        if forged is None:
            good = (not errs and 'wrapper dependency check passed' in out
                    and 'divisor wrapper check passed' in out)
        else:
            good = len(errs) == 1 and msg in out and forged in out and pin in out
        return name, good, len(errs)

    ok = True
    with ThreadPoolExecutor(max_workers=JOBS) as ex:
        for name, good, ne in ex.map(one, items):
            ok &= good
            print(f"{'PASS' if good else 'FAIL'} | {name} | errors {ne}", flush=True)
    for name, old, new, msg in SCOPE_CONTROLS:
        assert src.count(old) == 1, f'{name}: line to mutate missing in {DEPS}'
        out = run_lean(src.replace(old, new), 'K0WrapperDepsNeg.lean')
        errs = re.findall(r'K0WrapperDepsNeg\.lean:\d+:\d+: error', out)
        good = len(errs) == 1 and msg in out
        ok &= good
        print(f"{'PASS' if good else 'FAIL'} | {name} | errors {len(errs)}", flush=True)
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
