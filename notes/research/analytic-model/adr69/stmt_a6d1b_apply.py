"""Add A6d-1b's rows to Test/Adr69Statements.lean and scripts/test_adr69_statements.py (rows only; logic unchanged)."""
import re, sys
from pathlib import Path
W = Path(sys.argv[1])
lib = (W / 'Risch/Analytic/FloorForm.lean').read_text()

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

lean = '''-- D-FF: `floorForm` (A6d-1b, signed off 2026-12-15, §15)
example (H : ℝ → ℝ) (Lm P : ℝ) (q : ℚ) (x : ℝ) :
    Risch.Analytic.A6r.floorForm H Lm P q x =
      (if Real.cos (q * x / 2) = 0 then Lm else H (Real.tan (q * x / 2))) +
        P * ⌊(q * x + Real.pi) / (2 * Real.pi)⌋ := rfl

-- D-OS: `oddSign`
example (P : ℝ[X]) :
    Risch.Analytic.A6r.oddSign P = if Odd P.natDegree then (SignType.sign P.leadingCoeff : ℝ) else 0 := rfl

''' + '\n'.join([copy('floorForm_hasDerivAt'), copy('tendsto_of_bound'),
                 copy('trig_floor', 'Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I'),
                 copy('trig_period_rioboo')]) + '\n'

f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'theorem trig_period_rioboo' not in s
s = s.replace('import Risch.Analytic.Rioboo\n', 'import Risch.Analytic.Rioboo\nimport Risch.Analytic.FloorForm\n', 1)
s = s.replace('\nend Adr69Check', '\n' + lean + 'end Adr69Check', 1)
s = s.replace('The statements of ADR 0069 stage R1', 'The statements of ADR 0069 stage R1 (and, below, stage A6d-1b: D-FF `floorForm` and D-OS `oddSign` pinned by their bodies, A6d-1b-G/L/T/P copied, signed off 2026-12-15, §15)', 1)
f.write_text(s)

rows = r'''    ('A6d-1b pin: floorForm with Lm + P at the chart points', None,
     '      (if Real.cos (q * x / 2) = 0 then Lm else H (Real.tan (q * x / 2))) +',
     '      (if Real.cos (q * x / 2) = 0 then Lm + P else H (Real.tan (q * x / 2))) +', 'a different body'),
    ('A6d-1b pin: floorForm with the floor offset −π', None,
     '        P * ⌊(q * x + Real.pi) / (2 * Real.pi)⌋ := rfl', '        P * ⌊(q * x - Real.pi) / (2 * Real.pi)⌋ := rfl',
     'a different body'),
    ('A6d-1b pin: oddSign counting even degrees', None,
     '    Risch.Analytic.A6r.oddSign P = if Odd P.natDegree then (SignType.sign P.leadingCoeff : ℝ) else 0 := rfl',
     '    Risch.Analytic.A6r.oddSign P = (SignType.sign P.leadingCoeff : ℝ) := rfl', 'a different body'),
    ('A6d-1b-G with Lp at the chart points (false for 1/(2 + cos x): the value at π would be Lp + P, not the two-sided limit Lm + P = π/√3, cos_chart_value)',
     'floorForm_hasDerivAt', '    ∀ x, HasDerivAt (floorForm H Lm (Lp - Lm) q) (f x) x',
     '    ∀ x, HasDerivAt (floorForm H Lp (Lp - Lm) q) (f x) x', 'a false statement'),
    ('A6d-1b-G without hm (false: the cos example with Lm = 0 has the wrong chart value and step)', 'floorForm_hasDerivAt',
     '(hm : Tendsto H atBot (𝓝 Lm)) ', '', 'a false statement'),
    ('A6d-1b-L with one limit (false: H = arctan, limits ∓π/2)', 'tendsto_of_bound',
     '∃ Lm Lp, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lp)', '∃ Lm, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lm)',
     'a false statement'),
    ('A6d-1b-L with the bound M/(1 + |t|) (false: h = 1/(1 + |t|), H = sign·log(1 + |t|) has no limits)',
     'tendsto_of_bound', '(hb : ∀ t, |h t| ≤ M / (1 + t ^ 2))', '(hb : ∀ t, |h t| ≤ M / (1 + |t|))', 'a false statement'),
    ('A6d-1b-T over half a period (false for 1/(2 + cos x): ∫₀^π = π/√3, not 2π/√3)', 'trig_floor',
     'x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = Lp - Lm', 'x₀ + Real.pi / p.q, (cvalL L e x).re = Lp - Lm',
     'a false statement'),
    ('A6d-1b-T with H explicit', 'trig_floor', '{H : ℝ → ℝ}', '(H : ℝ → ℝ)', 'a binder change'),
    ('A6d-1b-P with 2π (false on path_floor_period: the period is 2π/√3)', 'trig_period_rioboo',
     '      Lp - Lm = Real.pi * (c.roots.map', '      Lp - Lm = 2 * Real.pi * (c.roots.map', 'a false statement'),
    ('A6d-1b-P counting every arctan (false on path_floor_period: Σ Im α = 0 there, the period 2π/√3)',
     'trig_period_rioboo', 'α.im * ((Ps rs α).map oddSign).sum', 'α.im * ((Ps rs α).length : ℝ)', 'a false statement'),
    ('A6d-1b-P without hbound (false: e = 1, G_ℝ = x has no limits)', 'trig_period_rioboo',
     '\n    (hbound : ∃ M, ∀ t, |realValAt t e| ≤ M / (1 + t ^ 2))', '', 'a false statement'),
'''
g = W / 'scripts/test_adr69_statements.py'
p = g.read_text()
assert 'A6d-1b pin' not in p
p = p.replace(']\nHONEST = [', rows + ']\nHONEST = [', 1)
t1 = (W / 'Test/Adr69A6d1b.lean').read_text()
t2 = (W / 'Test/Kernel/Adr66Trig.lean').read_text()
def stmt(text, name):
    i = text.index(f'theorem {name} ')
    j = text.index(':=', i)
    return text[i:j + 2]
p1 = [stmt(t1, n) for n in ['cos_floor', 'cos_naive_jump', 'cos_period', 'cos_chart_value', 'oddSign_X', 'oddSign_neg_X', 'oddSign_X_sq']]
p2 = [stmt(t2, 'path_floor_period')]
add = ("T3 = 'Test/Adr69A6d1b.lean'\nPATHS += [(T3, s) for s in " + repr(p1) + "]\n"
       "T4 = 'Test/Kernel/Adr66Trig.lean'\nPATHS += [(T4, s) for s in " + repr(p2) + "]\n")
p = p.replace('FILES = sorted(', add + 'FILES = sorted(', 1)
p = p.replace('**The path-test statement check.**', 'Stage A6d-1b adds pins of D-FF `floorForm` and D-OS `oddSign`, its four statements, and path pins on\n`Test/Adr69A6d1b.lean` and `Test/Kernel/Adr66Trig.lean` (`path_floor_period`).\n\n**The path-test statement check.**', 1)
g.write_text(p)
print('applied')
