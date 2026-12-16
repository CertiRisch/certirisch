"""Add R2-K's rows (ADR 0069 §23.3, signed off §23.7) to Test/Adr69Statements.lean and scripts/test_adr69_statements.py
(rows only; logic unchanged). Definitions are pinned by their bodies, extracted verbatim from the source."""
import re
import sys
from pathlib import Path

W = Path(sys.argv[1])
src_a6e = (Path(__file__).with_name('stmt_a6e1_apply.py')).read_text()
ns = {'__name__': 'helpers'}
sys.argv = [sys.argv[0], str(W)]
exec(src_a6e[:src_a6e.index('PINS = ')], ns)
sig_of = ns['sig_of']
SRC = (W / 'Risch/Analytic/RiobooCheckK.lean').read_text()
OPENS = 'Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c'


def def_pin(name):
    """`example BINDERS : NAME args = (BODY) := rfl` from `def NAME BINDERS : TYPE :=\\n BODY`."""
    m = re.search(rf'^(?:noncomputable )?(?:def|abbrev) {re.escape(name)} ', SRC, re.M)
    rest = SRC[m.end():]
    depth = 0
    for i, ch in enumerate(rest):
        if ch in '([{⦃':
            depth += 1
        elif ch in ')]}⦄':
            depth -= 1
        elif ch == ':' and depth == 0 and rest[i + 1] in ' \n':
            colon = i
            break
    binders = rest[:colon].strip()
    j = rest.index(':=', colon)
    body = rest[j + 2:]
    body = body[:body.index('\n\n')].strip('\n')
    args = []
    for grp in re.finditer(r'\(([^():]+):', binders):
        args += grp.group(1).split()
    head = f'example {binders} :\n    {name} {" ".join(args)} =\n'
    bl = body.split('\n')
    ind = min(len(l) - len(l.lstrip()) for l in bl if l.strip())
    body = '\n'.join('      ' + l[ind:] if l.strip() else l for l in bl)
    return f'open {OPENS} in\n{head}    (\n{body}) := rfl\n'


def copy(name):
    binders, concl = sig_of(SRC, name)
    concl = '\n'.join(('  ' + l if l.strip() else l) for l in concl.split('\n'))
    return (f'-- {name}\nopen {OPENS} in\ntheorem {name} :\n    ∀ {binders},\n{concl} :=\n'
            f'  @_root_.Risch.Analytic.A6r.{name}\n'
            f'example : type_of% @{name} = type_of% @_root_.Risch.Analytic.A6r.{name} := rfl\n'
            f'#same_binders {name} _root_.Risch.Analytic.A6r.{name}\n')


defs = ['smul', 'kmul', 'kEval', 'nonSq', 'toS', 'toCK', 'checkRootsK', 'partAK', 'partBK', 'checkRootWK',
        'nonzeroPolysK', 'RiobooCertK.vq', 'checkRiobooK', 'RiobooCertKL.toK', 'checkRiobooKL', 'RiobooCertKH.toK',
        'checkRiobooKH']
PINS = ('-- R2-K\'s checkers: bodies (ADR 0069 §23.3, signed off §23.7)\n'
        'open Risch.Analytic.A6r in\nexample (d : ℚ) (u : KE) : kpow d u 0 = ((1, 0), (0, 0)) := rfl\n'
        'open Risch.Analytic.A6r in\nexample (d : ℚ) (u : KE) (k : ℕ) : kpow d u (k + 1) = kmul d (kpow d u k) u := rfl\n'
        + '\n'.join(def_pin(n) for n in defs) + '\n')
names = ['toCK_injective', 'checkRootsK_sound', 'svalK_ne_zero', 'integrateExpr_definiteK', 'integrateExpr_lineK',
         'integrateExpr_halfK']
lean = PINS + '\n'.join(copy(n) for n in names) + '\n'
if __name__ == '__main__' and len(sys.argv) > 2 and sys.argv[2] == '--print':
    print(lean)
    sys.exit(0)
f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'theorem integrateExpr_lineK' not in s
s = s.replace('import Risch.Analytic.RiobooHalfQ\n', 'import Risch.Analytic.RiobooHalfQ\nimport Risch.Analytic.RiobooCheckK\n', 1)
s = s.replace('\nend Adr69Check\n', '\n-- ADR 0069 stage R2-K (§23.3, signed off §23.7)\n' + lean + 'end Adr69Check\n', 1)
f.write_text(s)
print('lean applied')
