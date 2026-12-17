"""Add U4's rows (ADR 0069 §25, signed off §25.8) to Test/Adr69Statements.lean and scripts/test_adr69_statements.py
(rows only; logic unchanged). Pins are extracted verbatim from the sources (stmt_r2k_apply.py's helpers)."""
import re
import sys
from pathlib import Path

W = Path(sys.argv[1])
k_src = (Path(__file__).with_name('stmt_r2k_apply.py')).read_text()
ns = {'__name__': 'helpers', '__file__': str(Path(__file__).with_name('stmt_r2k_apply.py'))}
argv0 = sys.argv[:]
sys.argv = [sys.argv[0], str(W)]
exec(k_src[:k_src.index("defs = [")], ns)
OPENS = ns['OPENS']
sig_of = ns['sig_of']
B = (W / 'Risch/Analytic/RiobooBoundedQ.lean').read_text()
T = (W / 'Risch/Analytic/TrigCellQ.lean').read_text()
ns['SRC'] = B
def_pin = ns['def_pin']
OPENS_T = OPENS + ' Risch.Analytic.A6d Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I'


def copy(src, name, opens):
    binders, concl = sig_of(src, name)
    concl = '\n'.join(('  ' + l if l.strip() else l) for l in concl.split('\n'))
    return (f'-- {name}\nopen {opens} in\ntheorem {name} :\n    ∀ {binders},\n{concl} :=\n'
            f'  @_root_.Risch.Analytic.A6r.{name}\n'
            f'example : type_of% @{name} = type_of% @_root_.Risch.Analytic.A6r.{name} := rfl\n'
            f'#same_binders {name} _root_.Risch.Analytic.A6r.{name}\n')


pins = '\n'.join(def_pin(n) for n in ['moebP', 'checkPosB', 'checkNzB', 'RiobooCertQB.toQ', 'checkRiobooQB'])
pins += ('open Risch.Analytic.A6r Risch.Build in\nexample (a : Expr) (b1 b2 : ℚ) (w : NzWH) : checkCondB (.logArg a) b1 b2 w =\n'
         '    match polyOf a with | some p => !w.neg && checkPosB p b1 b2 w.w | none => false := rfl\n'
         'open Risch.Analytic.A6r Risch.Build in\nexample (a : Expr) (b1 b2 : ℚ) (w : NzWH) : checkCondB (.nonzero a) b1 b2 w =\n'
         '    match polyOf a with | some p => checkNzB p b1 b2 w | none => false := rfl\n')
lean = ('-- U4\'s checkers: bodies (ADR 0069 §25, signed off §25.8)\n' + pins + '\n'
        + '\n'.join(copy(B, n, OPENS) for n in ['evalR_moebP', 'checkPosB_sound', 'checkNzB_sound', 'checkCondB_sound',
                                                  'integrateExpr_boundedQ'])
        + '\n'.join(copy(T, n, OPENS_T) for n in ['trig_cell_lineQ', 'trig_cell_halfQ', 'trig_cell_boundedQ',
                                                    'trig_chart_cross']) + '\n')
f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'theorem trig_chart_cross' not in s
s = s.replace('import Risch.Analytic.RiobooCheckK\n', 'import Risch.Analytic.RiobooCheckK\nimport Risch.Analytic.TrigCellQ\n', 1)
s = s.replace('\nend Adr69Check\n', '\n-- ADR 0069 §25 (U4: R2-B, T-I, T-X; signed off §25.8)\n' + lean + 'end Adr69Check\n', 1)
f.write_text(s)
print('lean applied')
