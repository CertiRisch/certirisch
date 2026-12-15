"""Add A6d-1b's rows to Test/Adr69Statements.lean and scripts/test_adr69_statements.py (rows only; logic unchanged)."""
import re, sys
from pathlib import Path
W = Path(sys.argv[1])
lib = (W / 'Risch/Analytic/Improper.lean').read_text()

def copy(name, opens=None):
    i = lib.index(f'theorem {name} ')
    j = lib.index(' := by\n', i)
    sig = lib[i + len(f'theorem {name} '):j]
    # split binders from conclusion at the top-level ' :\n' or ') :' before the conclusion
    depth = 0; k = None
    for idx, ch in enumerate(sig):
        if ch in '([{⦃': depth += 1
        elif ch in ')]}⦄': depth -= 1
        elif ch == ':' and depth == 0 and (idx + 1 == len(sig) or sig[idx + 1] in ' \n'):
            k = idx; break
    binders, concl = sig[:k].rstrip(), sig[k + 1:].strip('\n')
    concl = '\n'.join(('  ' + l if l.strip() else l) for l in concl.split('\n'))
    head = (f'open {opens} in\n' if opens else '')
    return (f'-- {name}\n{head}theorem {name} :\n    ∀ {binders},\n{concl} :=\n  @_root_.Risch.Analytic.A6r.{name}\n'
            f'example : type_of% @{name} = type_of% @_root_.Risch.Analytic.A6r.{name} := rfl\n'
            f'#same_binders {name} _root_.Risch.Analytic.A6r.{name}\n')

lean = '\n'.join([copy('integral_of_bound'), copy('integral_rioboo'),
                  copy('trig_period_integral', 'Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I')]) + '\n'
f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'theorem integral_rioboo' not in s
s = s.replace('import Risch.Analytic.FloorForm\n', 'import Risch.Analytic.FloorForm\nimport Risch.Analytic.Improper\n', 1)
s = s.replace('\nend Adr69Check', '\n-- ADR 0069 item 1 (improper integrals over ℝ, §17)\n' + lean + 'end Adr69Check', 1)
f.write_text(s)

rows = r"""    ('I-G without the bound (false: H(t) = ∫₀ᵗ sin(s²) ds has limits ∓√(π/8), but h = sin(t²) is not integrable, so its Bochner integral is 0 ≠ √(π/2))',
     'integral_of_bound', '(hb : ∀ t, |h t| ≤ M / (1 + t ^ 2)) ', '', 'a false statement'),
    ('I-G with Lm − Lp (false: arctan_improper, ∫ 1/(1 + t²) = π > 0)', 'integral_of_bound',
     'MeasureTheory.Integrable h ∧ ∫ t, h t = Lp - Lm', 'MeasureTheory.Integrable h ∧ ∫ t, h t = Lm - Lp',
     'a false statement'),
    ('I-R with 2π (false on path_improper: ∫_ℝ e_t = 2π/√3)', 'integral_rioboo',
     '      ∫ t, realValAt t e = Real.pi * (c.roots.map', '      ∫ t, realValAt t e = 2 * Real.pi * (c.roots.map',
     'a false statement'),
    ('I-R counting every arctan (false on path_improper: Σ Im α = 0 there)', 'integral_rioboo',
     'α.im * ((Ps rs α).map oddSign).sum', 'α.im * ((Ps rs α).length : ℝ)', 'a false statement'),
    ('I-T over half a period (false for 1/(2 + cos x): ∫₀^π = π/√3, ∫_ℝ e_t = 2π/√3)', 'trig_period_integral',
     'x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = ∫ t, realValAt t p.et',
     'x₀ + Real.pi / p.q, (cvalL L e x).re = ∫ t, realValAt t p.et', 'a false statement'),
    ('I-T with pr implicit', 'trig_period_integral', '(pr : Producers)', '{pr : Producers}', 'a binder change'),
"""
g = W / 'scripts/test_adr69_statements.py'
p = g.read_text()
assert 'I-G without the bound' not in p
p = p.replace(']\nHONEST = [', rows + ']\nHONEST = [', 1)
t1 = (W / 'Test/Adr69Improper.lean').read_text()
t2 = (W / 'Test/Kernel/Adr66Trig.lean').read_text()
def stmt(text, name):
    i = text.index(f'theorem {name} ')
    j = text.index(':=', i)
    return text[i:j + 2]
p1 = [stmt(t1, n) for n in ['arctan_improper', 'cos_et_improper', 'zero_bound']]
p2 = [stmt(t2, 'path_improper')]
add = ("T5 = 'Test/Adr69Improper.lean'\nPATHS += [(T5, s) for s in " + repr(p1) + "]\n"
       "PATHS += [(T4, s) for s in " + repr(p2) + "]\n")
p = p.replace('FILES = sorted(', add + 'FILES = sorted(', 1)
p = p.replace('**The path-test statement check.**', 'Item 1 (improper integrals, §17) adds copies of I-G, I-R, I-T, 6 controls, and path pins on\n`Test/Adr69Improper.lean` and `path_improper`.\n\n**The path-test statement check.**', 1)
g.write_text(p)
print('applied')
