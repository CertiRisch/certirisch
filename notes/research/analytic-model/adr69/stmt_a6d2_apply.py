"""Add A6d-2's rows (ADR 0069 §22.4–§22.5, signed off 2026-12-16; amended §22.11) to Test/Adr69Statements.lean and
scripts/test_adr69_statements.py (rows only; logic unchanged). Run once on a worktree: python3 stmt_a6d2_apply.py W."""
import sys
from pathlib import Path

W = Path(sys.argv[1])
src_a6e = (Path(__file__).with_name('stmt_a6e1_apply.py')).read_text()
ns = {'__name__': 'helpers'}
sys.argv = [sys.argv[0], str(W)]
exec(src_a6e[:src_a6e.index('PINS = ')], ns)
sig_of = ns['sig_of']

SRC = {'R': (W / 'Risch/Analytic/TrigRouted.lean').read_text(),
       'X': (W / 'Risch/Analytic/TrigRoutedX.lean').read_text()}
OPENS = ('Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp '
         'Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I')


def copy(file, name):
    binders, concl = sig_of(SRC[file], name)
    concl = '\n'.join(('  ' + l if l.strip() else l) for l in concl.split('\n'))
    return (f'-- {name}\nopen {OPENS} in\ntheorem {name} :\n    ∀ {binders},\n{concl} :=\n'
            f'  @_root_.Risch.Analytic.A6d2.{name}\n'
            f'example : type_of% @{name} = type_of% @_root_.Risch.Analytic.A6d2.{name} := rfl\n'
            f'#same_binders {name} _root_.Risch.Analytic.A6d2.{name}\n')


PINS = r"""-- radDeg, D-HXA, D-FX0, D-FX: bodies (A6d-2, signed off 2026-12-16, §22.5)
open Risch.Analytic.A6d2 in
example (P : Lvl 0) : radDeg P = (CompPoly.CPolynomial.toPoly (show Frac ℚ from P).1.num).natDegree := rfl
open Risch.Analytic.A6d2 Risch.Analytic.A6e in
example (q : ℚ) (P : Lvl 0) (I : Set ℝ) (W : ℂ → ℂ) :
    HypAlongX q P I W = ∀ x ∈ I, AnalyticAt ℂ W x ∧
      ∀ᶠ z in 𝓝[≠] (x : ℂ), W z ^ 2 = Complex.cos (q * z / 2) ^ radDeg P * lvlFn P (tauq q z) := rfl
open Risch.Analytic.A6d2 in
example (q : ℚ) (P : Lvl 0) (W : ℂ → ℂ) (z : ℂ) :
    yX q P W z = W z / Complex.cos (q * z / 2) ^ (radDeg P / 2) := rfl
open Risch.Analytic.A6d2 Risch.Analytic.A6e in
example (q : ℚ) (T : LTerms) : termsX q T = T.map fun cu => (cu.1, cu.2 ∘ tauq q) := rfl
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Hyp.EvenPart in
example {inp : Risch.Hyp.HypInput} (f : HypFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) :
    hypVX f q W z = lvlFn f.base.v (tauq q z) + lvlFn f.odd (tauq q z) * yX q inp.P W z ∧
      hypTermsX f q = termsX q (hypTerms f) := ⟨rfl, rfl⟩
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {inp : Risch.Hyp.HypInput} (f : HypBFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) :
    hypBVX f q W z = lvlFn f.base.v (tauq q z) + lvlFn f.w (tauq q z) * yX q inp.P W z ∧
    hypBTermsX f q W = termsX q (baseTerms f.base) ++ (nzB f.logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) + lvlFn l.b (tauq q z) * yX q inp.P W z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) - lvlFn l.b (tauq q z) * yX q inp.P W z)] := ⟨rfl, rfl⟩
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : Risch.Hyp.HypInput}
    (f : HypKFull k inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) :
    hypKVX σ f q W z = lvlFn f.base.v (tauq q z) + lvlKFn σ f.w (tauq q z) * yX q inp.P W z ∧
    hypKTermsX σ f q W = termsX q (baseTerms f.base) ++ (nzK f.logs).flatMap fun l =>
      [(σ l.c, fun z => lvlKFn σ l.a (tauq q z) + lvlKFn σ l.b (tauq q z) * yX q inp.P W z),
       (-σ l.c, fun z => lvlKFn σ l.a (tauq q z) - lvlKFn σ l.b (tauq q z) * yX q inp.P W z)] := ⟨rfl, rfl⟩

"""
names = [('R', 'trig_pullback_gen'),
         ('R', 'trig_hyp_formB'), ('R', 'trig_hypB_formB'), ('R', 'trig_hypK_formB'),
         ('R', 'trig_hyp_formB_base'), ('R', 'trig_hypB_formB_base'), ('R', 'trig_hypK_formB_base'),
         ('X', 'trig_hyp_formBX'), ('X', 'trig_hypB_formBX'), ('X', 'trig_hypK_formBX'),
         ('X', 'trig_hyp_formBX_base'), ('X', 'trig_hypB_formBX_base'), ('X', 'trig_hypK_formBX_base')]
lean = PINS + '\n'.join(copy(f, n) for f, n in names) + '\n'
f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'theorem trig_pullback_gen' not in s
s = s.replace('import Risch.Analytic.RiobooTrigQ\n', 'import Risch.Analytic.RiobooTrigQ\nimport Risch.Analytic.TrigRoutedX\n', 1)
s = s.replace('\nend Adr69Check\n', '\n-- ADR 0069 stage A6d-2 (§22.4–§22.5, signed off 2026-12-16; amended with `hbr`, §22.11)\n'
              + lean + 'end Adr69Check\n', 1)
f.write_text(s)

rows = r"""    ('HypAlongX pin with the square identity on a full neighbourhood (tan is undefined at a chart point)', None,
     '      ∀ᶠ z in 𝓝[≠] (x : ℂ), W z ^ 2 = Complex.cos (q * z / 2) ^ radDeg P * lvlFn P (tauq q z) := rfl',
     '      ∀ᶠ z in 𝓝 (x : ℂ), W z ^ 2 = Complex.cos (q * z / 2) ^ radDeg P * lvlFn P (tauq q z) := rfl',
     'a different body'),
    ('yX pin dividing by cos^{deg P} (not its half)', None,
     '    yX q P W z = W z / Complex.cos (q * z / 2) ^ (radDeg P / 2) := rfl',
     '    yX q P W z = W z / Complex.cos (q * z / 2) ^ radDeg P := rfl', 'a different body'),
    ('termsX pin reading the terms in t (no tauq)', None,
     'termsX q T = T.map fun cu => (cu.1, cu.2 ∘ tauq q) := rfl', 'termsX q T = T.map fun cu => (cu.1, cu.2) := rfl',
     'a different body'),
    ('A6d-2-P without hbr (false: the §22.11 counterexample, Cos[x]^3*Sqrt[Sin[x]] at x = 1 with L = Log + 2πi on the radicand)',
     'trig_pullback_gen', '\n    (hbr : ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0)', '', 'a false statement'),
    ('A6d-2a-B with I explicit', 'trig_hypB_formB', '{I : Set ℝ}', '(I : Set ℝ)', 'a binder change'),
    ('A6d-2b-K with σ implicit', 'trig_hypK_formBX', '(σ : QF o.d →+* ℂ) (hEven', '{σ : QF o.d →+* ℂ} (hEven',
     'a binder change'),
"""
g = W / 'scripts/test_adr69_statements.py'
p = g.read_text()
assert 'HypAlongX pin with the square' not in p
p = p.replace(']\nHONEST = [', rows + ']\nHONEST = [', 1)


def stmt(text, name):
    i = text.index(f'theorem {name} ')
    j = text.index(':=', i)
    return text[i:j + 2]


t1, t2, t3 = 'Test/Adr69A6d2.lean', 'Test/Kernel/Adr69A6d2.lean', 'Test/Kernel/Adr69A6d2Hyp.lean'
add = ''
add += (f"PATHS += [({t1!r}, s) for s in " + repr([stmt((W / t1).read_text(), n) for n in
        ['hypAlongX_one', 'hypAlongX_two_false', 'yX_sign_change', 'hbr_refuses', 'branch_flips']]) + "]\n")
add += (f"PATHS += [({t2!r}, s) for s in " + repr([stmt((W / t2).read_text(), n) for n in
        ['path_hypK', 'path_hypB', 'ctlK_ok', 'ctlB_ok', 'litK_ok', 'litB_ok', 'odd_refused']]) + "]\n")
add += (f"PATHS += [({t3!r}, s) for s in " + repr([stmt((W / t3).read_text(), n) for n in
        ['path_hyp', 'ctlS_ok', 'litS_ok']]) + "]\n")
p = p.replace('FILES = sorted(', add + 'FILES = sorted(', 1)
p = p.replace('`Test/Adr69R2Q.lean` (its `#guard`s) and `path_floor_checked`.',
              '`Test/Adr69R2Q.lean` (its `#guard`s) and `path_floor_checked`.\n\n'
              'Stage A6d-2 (§22.4–§22.5, signed off 2026-12-16; amended with `hbr`, §22.11) adds pins of `radDeg`, D-HXA\n'
              '`HypAlongX`, D-FX0 `yX`/`termsX` and D-FX (six forms), copies of its thirteen statements (A6d-2-P, A6d-2a and\n'
              'A6d-2b at all six entry points), 6 controls (among them A6d-2-P without `hbr`, the §22.11 counterexample), and\n'
              'path pins on `Test/Adr69A6d2.lean` (the non-vacuity pair) and the two kernel files `Test/Kernel/Adr69A6d2.lean`,\n'
              '`Test/Kernel/Adr69A6d2Hyp.lean` (`path_hypK`, `path_hypB`, `path_hyp` and their kernel checks).', 1)
g.write_text(p)
print('applied')
