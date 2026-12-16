"""Add R2-H's rows (ADR 0069 §23.2, signed off §23.7) to Test/Adr69Statements.lean and scripts/test_adr69_statements.py
(rows only; logic unchanged)."""
import sys
from pathlib import Path

W = Path(sys.argv[1])
src_a6e = (Path(__file__).with_name('stmt_a6e1_apply.py')).read_text()
ns = {'__name__': 'helpers'}
sys.argv = [sys.argv[0], str(W)]
exec(src_a6e[:src_a6e.index('PINS = ')], ns)
sig_of = ns['sig_of']
SRC = (W / 'Risch/Analytic/RiobooHalfQ.lean').read_text()
OPENS = 'Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c'


def copy(name):
    binders, concl = sig_of(SRC, name)
    concl = '\n'.join(('  ' + l if l.strip() else l) for l in concl.split('\n'))
    return (f'-- {name}\nopen {OPENS} in\ntheorem {name} :\n    ∀ {binders},\n{concl} :=\n'
            f'  @_root_.Risch.Analytic.A6r.{name}\n'
            f'example : type_of% @{name} = type_of% @_root_.Risch.Analytic.A6r.{name} := rfl\n'
            f'#same_binders {name} _root_.Risch.Analytic.A6r.{name}\n')


PINS = r"""-- R2-H's checkers: bodies (ADR 0069 §23.2, signed off §23.7)
open Risch.Analytic.A6r in
example (p : Poly ℚ) (b : ℚ) (up : Bool) : shiftP p b up = CompPoly.CPolynomial.eval₂Hom CompPoly.CPolynomial.CHom
    (CompPoly.CPolynomial.C b + (if up then CompPoly.CPolynomial.X else -CompPoly.CPolynomial.X)) p := rfl
open Risch.Analytic.A6r in
example (l : List (ℚ × Poly ℚ)) : wsos l = (l.map fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2)).sum := rfl
open Risch.Analytic.A6r in
example (p : Poly ℚ) (b : ℚ) (up : Bool) (w : PosWH) : checkPosH p b up w =
    (decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&
    decide (shiftP p b up = CompPoly.CPolynomial.X ^ w.m *
      (CompPoly.CPolynomial.C w.w0.c + wsos w.w0.sq + CompPoly.CPolynomial.X * wsos w.w1))) := rfl
open Risch.Analytic.A6r in
example (b : ℚ) (up : Bool) : halfLine b up = if up then Set.Ioi (b : ℝ) else Set.Iio (b : ℝ) := rfl
open Risch.Analytic.A6r in
example (p : Poly ℚ) (b : ℚ) (up : Bool) (w : NzWH) :
    checkNzH p b up w = checkPosH (if w.neg then -p else p) b up w.w := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b : ℚ) (up : Bool) (w : NzWH) : checkCondH (.logArg a) b up w =
    match polyOf a with | some p => !w.neg && checkPosH p b up w.w | none => false := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b : ℚ) (up : Bool) (w : NzWH) : checkCondH (.nonzero a) b up w =
    match polyOf a with | some p => checkNzH p b up w | none => false := rfl
open Risch.Analytic.A6r in
example (cert : RiobooCertQH) : cert.toQ = ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩ := rfl
open Risch.Analytic.A6r Risch.Build in
example (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQH) :
    checkRiobooQH e c cert =
    (decide (c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2) &&
    c.logs.length == cert.logs.length &&
    (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2)) &&
    c.roots.length == cert.rootW.length &&
    (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d (Lvl.x n) p.1 p.2) &&
    (nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).length == cert.nzW.length &&
    ((nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).zip cert.nzW).all (fun p => checkNzH p.1 cert.b cert.up p.2) &&
    e.conditions.length == cert.condW.length &&
    (e.conditions.zip cert.condW).all (fun p => checkCondH p.1 cert.b cert.up p.2)) := rfl

"""
names = ['evalR_shiftP', 'checkPosH_sound', 'checkNzH_sound', 'checkCondH_sound', 'integrateExpr_halfQ']
lean = PINS + '\n'.join(copy(n) for n in names) + '\n'
f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'theorem integrateExpr_halfQ' not in s
s = s.replace('import Risch.Analytic.TrigRoutedX\n', 'import Risch.Analytic.TrigRoutedX\nimport Risch.Analytic.RiobooHalfQ\n', 1)
s = s.replace('\nend Adr69Check\n', '\n-- ADR 0069 stage R2-H (§23.2, signed off §23.7)\n' + lean + 'end Adr69Check\n', 1)
f.write_text(s)

rows = r"""    ('checkPosH pin without 0 < c (accepts F2: (x − 2)² on (1, ∞), zero at 2)', None,
     '    (decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&',
     '    (decide (0 ≤ w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&',
     'a different body'),
    ('checkPosH pin without the σ₁ signs (accepts F3: s² − s + 1/8)', None,
     '    (decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&',
     '    (decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) &&', 'a different body'),
    ('shiftP pin shifting the wrong way for up (accepts F4: the side flipped)', None,
     '    (CompPoly.CPolynomial.C b + (if up then CompPoly.CPolynomial.X else -CompPoly.CPolynomial.X)) p := rfl',
     '    (CompPoly.CPolynomial.C b + (if up then -CompPoly.CPolynomial.X else CompPoly.CPolynomial.X)) p := rfl',
     'a different body'),
    ('checkCondH pin accepting a negated witness for logArg (accepts F5)', None,
     '    match polyOf a with | some p => !w.neg && checkPosH p b up w.w | none => false := rfl',
     '    match polyOf a with | some p => checkNzH p b up w | none => false := rfl', 'a different body'),
    ('R2Q-H on the closed half-line (false: 1/(x² − 1) with b = 1, where its condition x² − 1 ≠ 0 fails)',
     'integrateExpr_halfQ', '    let J := halfLine cert.b cert.up',
     '    let J := if cert.up then Set.Ici (cert.b : ℝ) else Set.Iic (cert.b : ℝ)', 'a false statement'),
    ('checkPosH_sound with up implicit', 'checkPosH_sound', '{up : Bool}', '(up : Bool)', 'a binder change'),
"""
g = W / 'scripts/test_adr69_statements.py'
p = g.read_text()
assert 'checkPosH pin without' not in p
p = p.replace(']\nHONEST = [', rows + ']\nHONEST = [', 1)
t = (W / 'Test/Adr69R2H.lean').read_text()
guards = [l for l in t.split('\n') if l.startswith('#guard')]
stmts = []
for name in ['endpoint_not_mem', 'lin_pos']:
    i = t.index(f'theorem {name} '); j = t.index(':=', i); stmts.append(t[i:j + 2])
p = p.replace('FILES = sorted(', "PATHS += [('Test/Adr69R2H.lean', s) for s in " + repr(guards + stmts) + "]\nFILES = sorted(", 1)
p = p.replace('`Test/Adr69Statements.lean`, `scripts/test_adr69_statements.py`', '`Test/Adr69Statements.lean`, `scripts/test_adr69_statements.py`', 1)
p = p.replace('Stage A6d-2 (§22.4–§22.5', 'Stage R2-H (§23.2, signed off §23.7) adds pins of its checkers\' bodies (`shiftP`, `wsos`, `checkPosH`,\n'
              '`halfLine`, `checkNzH`, `checkCondH`, `RiobooCertQH.toQ`, `checkRiobooQH`), copies of `evalR_shiftP`, the three\n'
              'soundness lemmas and R2Q-H, 6 controls, and path pins on `Test/Adr69R2H.lean`.\n\nStage A6d-2 (§22.4–§22.5', 1)
g.write_text(p)
print('applied')
