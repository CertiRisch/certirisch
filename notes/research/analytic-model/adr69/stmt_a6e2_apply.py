"""Add A6e-2's rows (ADR 0069 §24, signed off §25.8) to Test/Adr69Statements.lean and scripts/test_adr69_statements.py
(rows only; logic unchanged): copies of A6e-2-F, -R, -T (extracted verbatim from Risch/Analytic/G0Cross.lean), path
pins on Test/Adr69A6e2.lean and Test/Kernel/Adr69A6e2T.lean, and controls."""
import sys
from pathlib import Path

W = Path(sys.argv[1])
src_a6e = (Path(__file__).with_name('stmt_a6e1_apply.py')).read_text()
ns = {'__name__': 'helpers', '__file__': str(Path(__file__).with_name('stmt_a6e1_apply.py'))}
argv0 = sys.argv[:]
sys.argv = [sys.argv[0], str(W)]
exec(src_a6e[:src_a6e.index('PINS = ')], ns)
sig_of = ns['sig_of']
SRC = (W / 'Risch/Analytic/G0Cross.lean').read_text()
OPENS = ('Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d '
         'Risch.Analytic.A6d2 Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route '
         'Risch.G0 Risch.Trig Risch.M2I Risch.G0F.Route Risch.GCRoute')


def copy(name):
    binders, concl = sig_of(SRC, name)
    concl = '\n'.join(('  ' + l if l.strip() else l) for l in concl.split('\n'))
    return (f'-- {name}\nopen {OPENS} in\ntheorem {name} :\n    ∀ {binders},\n{concl} :=\n'
            f'  @_root_.Risch.Analytic.A6e2.{name}\n'
            f'example : type_of% @{name} = type_of% @_root_.Risch.Analytic.A6e2.{name} := rfl\n'
            f'#same_binders {name} _root_.Risch.Analytic.A6e2.{name}\n')


lean = ('-- ADR 0069 §24 (A6e-2: the G0 route\'s interval meaning; signed off §25.8)\n'
        + '\n'.join(copy(n) for n in ['g0_family_exists', 'g0_cross_of_hyps', 'trig_g0_cross']) + '\n')
f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'theorem trig_g0_cross' not in s
s = s.replace('import Risch.Analytic.RiobooCheckK\n', 'import Risch.Analytic.RiobooCheckK\nimport Risch.Analytic.G0Cross\n', 1)
s = s.replace('\nend Adr69Check\n', '\n' + lean + 'end Adr69Check\n', 1)
f.write_text(s)

rows = r"""    ('A6e-2-T without hbr (a different statement: the principal-branch hypothesis of §22.11 dropped; its truth is '
     'not claimed, the type check refuses it)', 'trig_g0_cross',
     '\n    (hbr : ∀ x ∈ J, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0)', '', 'a different statement'),
    ('A6e-2-T without hcos (a different statement: chart points allowed in J; D3 (a) signed only between them)',
     'trig_g0_cross', '\n    (hcos : ∀ x ∈ J, Real.cos (p.q * x / 2) ≠ 0)', '', 'a different statement'),
    ('A6e-2-R with the integrand negated (false: for log(x)/sqrt(x) on (0, inf), Test/Adr69A6e2.lean, F = realForm off '
     'a discrete set has derivative Re e there, so Re e = -Re e, but log(x)/sqrt(x) is not 0 at x = 4)',
     'g0_cross_of_hyps', 'HasDerivAt F (cvalL L (toK e) t).re t', 'HasDerivAt F (-(cvalL L (toK e) t).re) t',
     'a false statement'),
    ('A6e-2-F without KHypsK (false: J = {0} for log(x)/sqrt(x) with Lprin, whose reading Log z / exp(Log z / 2) is not '
     'analytic at 0)', 'g0_family_exists', '\n    (hkh : ∀ x ∈ J, KHypsK (toK e) x L (D x))', '',
     'a false statement'),
    ('A6e-2-R with J explicit binder changed to implicit', 'g0_cross_of_hyps', '(J : Set ℝ) (hJo', '{J : Set ℝ} (hJo',
     'a binder change'),
"""
g = W / 'scripts/test_adr69_statements.py'
p = g.read_text()
assert 'A6e-2-T without hbr' not in p
p = p.replace(']\nHONEST = [', rows + ']\nHONEST = [', 1)
pins = []
for path in ['Test/Adr69A6e2.lean', 'Test/Kernel/Adr69A6e2T.lean']:
    t = (W / path).read_text()
    for l in t.split('\n'):
        if l.startswith('#guard'):
            pins.append((path, l))
    for name in ['path_g0_cross', 'path_trig_g0_cross', 'ctl_ok', 'litK_ok', 'toXY_g0', 'conds_e']:
        key = f'theorem {name} '
        if key in t:
            i = t.index(key)
            j = t.index(':=', i)
            pins.append((path, t[i:j + 2]))
p = p.replace('FILES = sorted(', 'PATHS += ' + repr(pins) + '\nFILES = sorted(', 1)
p = p.replace('Stage R2-K (§23.3, signed off §23.7)', 'Stage A6e-2 (§24, signed off §25.8) adds copies of A6e-2-F, -R, -T, 5 controls, '
              'and path pins on\n`Test/Adr69A6e2.lean` and `Test/Kernel/Adr69A6e2T.lean`.\n\nStage R2-K (§23.3, signed off §23.7)', 1)
g.write_text(p)
print('applied', len(pins), 'path pins')
