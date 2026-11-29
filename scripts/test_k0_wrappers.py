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
Debt 21 S5-S8 extend the scope to the ℚ G5 proof modules (`g5Modules`) and accept Risch.G5.K as the
generic chain. Their controls (G1-G4) are in scripts/test_k0g5_wrappers.py, on a copy of the file
narrowed to the G5 imports (lead, 2026-11-29: with them here, this script outgrew local CI's 900 s
self-test limit). The D, E and F controls compile a copy of the committed file narrowed to the divisor
and places scope (`narrow`: the G5 imports and `g5Modules` dropped; lead, 2026-11-29, after the half
still timed out in the gate, record 3dd76d2f). The full check runs on the committed file in the suite.

Three checks had no control until 2026-11-29 (lead, after debt 21's G5 half). Each control edits the check
or the scope and requires exactly one error, with the check's message:
  H1 a wrapper listed in `wrappers` that does not exist: "missing wrapper";
  H2 a listed Risch.K0.Wrap theorem whose proof does not use Risch.GC.K: "its proof does not use the
     generic chain" (`#check_wrapper_deps`);
  H3 a pinned theorem's module (Risch.GC.Places.Fibre, holding fibre_complete) dropped from the scope:
     "pinned theorem ... is not in the wrapper modules" (`#check_div_wrappers`' inPlace requirement).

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
G5_IMPORTS = 37
FULL_SCOPE = 'def wrapModules : List Name := divModules ++ placesModules ++ g5Modules'
DIV_SCOPE = 'def wrapModules : List Name := divModules ++ placesModules'
DIV_FLOOR = 200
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
]

WRAPPERS = 'def wrappers : List Name := [`Risch.K0.Wrap.checkPrin_complete]'
# Edits of the check or its scope: (name, [(old, new)], text inserted at the marker, expected messages).
EDIT_CONTROLS = [
    ('H1 a listed wrapper that does not exist',
     [(WRAPPERS, 'def wrappers : List Name := [`Risch.K0.Wrap.checkPrin_complete, `Risch.K0.Wrap.noSuchWrapperH1]')],
     '', ['missing wrapper Risch.K0.Wrap.noSuchWrapperH1']),
    ('H2 a listed wrapper whose proof does not use Risch.GC.K',
     [(WRAPPERS, 'def wrappers : List Name := [`Risch.K0.Wrap.checkPrin_complete, `Risch.K0.Wrap.badH2]')],
     'theorem Risch.K0.Wrap.badH2 : (1 : ℕ) = 1 := rfl\n',
     ['Risch.K0.Wrap.badH2: its proof does not use the generic chain Risch.GC.K']),
    ('H3 a pinned theorem\'s module dropped from the scope (inPlace)',
     [(', `Risch.GC.Places.Fibre]', ']')],
     '', ['pinned theorem Risch.GC.fibre_complete is not in the wrapper modules']),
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


def narrow(src):
    """The divisor and places scope only: the G5 imports dropped, `wrapModules` without `g5Modules`, and
    the floor at `DIV_FLOOR` (lead, 2026-11-29: with the G5 imports every compile took ~74 s, and this
    script outgrew local CI's 900 s self-test limit twice; narrowed, 49 s). The G5 scope's controls are
    in scripts/test_k0g5_wrappers.py; the full check runs on the committed file in the test suite."""
    src, n = re.subn(r'^import Risch\.G5\.\w+\n', '', src, flags=re.M)
    assert n == G5_IMPORTS, f'narrowing: {n} G5 imports in {DEPS}, expected {G5_IMPORTS}'
    for old, new in [(FULL_SCOPE, DIV_SCOPE), ('  if thms.size < 410 then throwError',
                                                f'  if thms.size < {DIV_FLOOR} then throwError')]:
        assert src.count(old) == 1, f'narrowing: {old!r} does not occur exactly once in {DEPS}'
        src = src.replace(old, new)
    return src


def run_lean(body, name):
    with tempfile.TemporaryDirectory(dir=os.path.expanduser('~/scratch')) as d:
        path = os.path.join(d, name)
        open(path, 'w').write(body)
        r = proclimit.run_lean(['lake', 'env', 'lean', path], timeout=900)
    return r.stdout + r.stderr


def deps_controls():
    """Runs the D and E controls, JOBS at a time (each compile reads the whole library: ~50 s)."""
    src = narrow(open(DEPS).read())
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

    def edit(item):
        name, edits, text, msgs = item
        body = src
        for o, n in edits:
            assert body.count(o) == 1, f'{name}: {o!r} does not occur exactly once in {DEPS}'
            body = body.replace(o, n)
        out = run_lean(body.replace(MARKER, MARKER + text + '\n'), 'K0WrapperDepsNeg.lean')
        errs = re.findall(r'K0WrapperDepsNeg\.lean:\d+:\d+: error', out)
        return name, len(errs) == 1 and all(m in out for m in msgs), len(errs)

    # one pool for both kinds, so the edit controls do not add a round of their own
    ok = True
    with ThreadPoolExecutor(max_workers=JOBS) as ex:
        futs = [ex.submit(one, it) for it in items] + [ex.submit(edit, it) for it in EDIT_CONTROLS]
        for f in futs:
            name, good, ne = f.result()
            ok &= good
            print(f"{'PASS' if good else 'FAIL'} | {name} | errors {ne}", flush=True)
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
