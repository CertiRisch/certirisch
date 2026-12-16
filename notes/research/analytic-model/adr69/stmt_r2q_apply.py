"""Add R2-Q's rows (ADR 0069 §20, signed off §20.6) to Test/Adr69Statements.lean and scripts/test_adr69_statements.py
(rows only; logic unchanged)."""
import sys
from pathlib import Path

W = Path(sys.argv[1])
SRC = {'Q': (W / 'Risch/Analytic/RiobooCheckQ.lean').read_text(),
       'T': (W / 'Risch/Analytic/RiobooTrigQ.lean').read_text()}
OPENS = {'Q': '', 'T': 'Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I'}


def sig_of(text, name):
    i = text.index(f'theorem {name} ')
    body = text[i + len(f'theorem {name} '):]
    depth = 0
    colon = None
    for idx, ch in enumerate(body):
        if ch in '([{⦃':
            depth += 1
        elif ch in ')]}⦄':
            depth -= 1
        elif depth == 0 and colon is not None and body.startswith(':=', idx) and (
                body[idx + 2] == '\n' or body.startswith(' by', idx + 2)):
            end = idx
            break
        elif ch == ':' and depth == 0 and colon is None and body[idx + 1] in ' \n':
            colon = idx
    return body[:colon].rstrip(), body[colon + 1:end].strip('\n').rstrip()


def copy(file, name):
    binders, concl = sig_of(SRC[file], name)
    concl = '\n'.join(('  ' + l if l.strip() else l) for l in concl.split('\n'))
    head = f'open {OPENS[file]} in\n' if OPENS[file] else ''
    if binders.strip():
        return (f'-- {name}\n{head}theorem {name} :\n    ∀ {binders},\n{concl} :=\n'
                f'  @_root_.Risch.Analytic.A6r.{name}\n'
                f'example : type_of% @{name} = type_of% @_root_.Risch.Analytic.A6r.{name} := rfl\n'
                f'#same_binders {name} _root_.Risch.Analytic.A6r.{name}\n')
    return (f'-- {name}\n{head}theorem {name} :\n{concl} :=\n'
            f'  @_root_.Risch.Analytic.A6r.{name}\n'
            f'example : type_of% @{name} = type_of% @_root_.Risch.Analytic.A6r.{name} := rfl\n'
            f'#same_binders {name} _root_.Risch.Analytic.A6r.{name}\n')


PINS = r"""
/-! ## Stage R2-Q (§20, signed off §20.6): the checkers' definitions pinned, and their statements -/

namespace Adr69CheckR2Q

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6r Risch.Build
  Risch.Interval

-- D-QP, D-QR: `qmul`, `qnorm`, `toRd`
example (d : ℚ) (u v : QPoly) : qmul d u v =
    (u.1 * v.1 + CompPoly.CPolynomial.C d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1) := rfl
example (d : ℚ) (u : QPoly) : qnorm d u = u.1 * u.1 - CompPoly.CPolynomial.C d * (u.2 * u.2) := rfl
example (d : ℚ) (u : QPoly) : toRd d u = toR u.1 + Polynomial.C (Real.sqrt d) * toR u.2 := rfl

-- D-CCQ: `checkChainQ` (its three equations)
example (d : ℚ) (A B P : QPoly) :
    checkChainQ d A B (.div P) = if qnorm d B ≠ 0 ∧ A = qmul d P B then some [P] else none := rfl
example (d : ℚ) (A B : QPoly) (w : ChainWQ) : checkChainQ d A B (.swap w) = checkChainQ d (-B) A w := rfl
example (d : ℚ) (A B C D G P qa qb : QPoly) (w : ChainWQ) : checkChainQ d A B (.step C D G P qa qb w) =
    if qnorm d G ≠ 0 ∧ A = qmul d G qa ∧ B = qmul d G qb ∧ qmul d B D - qmul d A C = G ∧
        qmul d A D + qmul d B C = qmul d P G then
      (checkChainQ d D C w).map (P :: ·) else none := rfl

-- D-RTQ, D-QC: `checkRootsQ`, `dEval`, `dpow`, `dmul`, `toCd`
example (d : ℚ) (R : Poly ℚ) (rts : List (ℚ × ℚ)) : checkRootsQ d R rts =
    (decide (0 < d) && decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => dEval d R u == (0, 0)) :=
  rfl
example (d : ℚ) (R : Poly ℚ) (u : ℚ × ℚ) : dEval d R u =
    ((List.range (R.natDegree + 1)).map fun k => (R.coeff k * (dpow d u k).1, R.coeff k * (dpow d u k).2)).foldr
      (fun a b => (a.1 + b.1, a.2 + b.2)) (0, 0) := rfl
example (d : ℚ) (u : ℚ × ℚ) (k : ℕ) : dpow d u (k + 1) = dmul d (dpow d u k) u := rfl
example (d : ℚ) (u : ℚ × ℚ) : dpow d u 0 = (1, 0) := rfl
example (d : ℚ) (u v : ℚ × ℚ) : dmul d u v = (u.1 * v.1 - d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1) := rfl
example (d : ℚ) (u : ℚ × ℚ) : toCd d u = (u.1 : ℂ) + (u.2 : ℂ) * (Real.sqrt d : ℂ) * Complex.I := rfl

-- D-RKQ: `partAQ`, `partBQ`, `nonzeroPolysQ`, `checkRootWQ`, `checkRiobooQ`
example (d : ℚ) (qs : List (Poly ℚ)) (r : ℚ × ℚ) : partAQ d qs r =
    ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (dpow d r k).1 * qs.getD k 0).sum := rfl
example (d : ℚ) (qs : List (Poly ℚ)) (r : ℚ × ℚ) : partBQ d qs r =
    ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (dpow d r k).2 * qs.getD k 0).sum := rfl
example (d : ℚ) (v : Poly ℚ × Poly ℚ) (logs : List (Poly ℚ × Poly ℚ)) (rootW : List RootWQ) :
    nonzeroPolysQ d v logs rootW = [v.2] ++ logs.flatMap (fun w => [w.1, w.2]) ++
      rootW.flatMap fun w => w.roots.map fun r =>
        if r.2 = 0 then partAQ d w.qs r
        else partAQ d w.qs r * partAQ d w.qs r + CompPoly.CPolynomial.C d * (partBQ d w.qs r * partBQ d w.qs r) := rfl
example (n : ℕ) (d : ℚ) (θ : Lvl n) (rs : RootSumX n) (w : RootWQ) : checkRootWQ d θ rs w =
    (w.qs.length == rs.S.natDegree + 1 &&
      (List.range w.qs.length).all (fun k => decide (rs.S.coeff k = polyIn θ (w.qs.getD k 0))) &&
      checkRootsQ d rs.R w.roots && w.chains.length == w.roots.length &&
      (w.roots.zip w.chains).all fun rc => rc.1.2 == 0 ||
        (checkChainQ d (partAQ d w.qs rc.1, 0) (0, partBQ d w.qs rc.1) rc.2).isSome) := rfl
example (e : Expr) (n : ℕ) (vals : List (ℕ × Lvl n)) (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f)
    (cert : RiobooCertQ) (a b : ℚ) : checkRiobooQ e vals c cert a b =
    (checkGen e vals cert.gen &&
      decide (c.v = polyIn (genElt vals cert.gen) cert.v.1 / polyIn (genElt vals cert.gen) cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p =>
        decide (p.1.2 = polyIn (genElt vals cert.gen) p.2.1 / polyIn (genElt vals cert.gen) p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d (genElt vals cert.gen) p.1 p.2) &&
      decide (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) &&
      checkSubdiv cert.pts cert.l cert.u &&
      (pairs cert.pts).all (fun p =>
        (nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).all
          (fun q => noRootOn cert.prec q (genExpr e vals cert.gen) p.1 p.2) &&
        e.conditions.all (fun cd => checkRealAt cert.prec
          (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd) &&
        (genExpr e vals cert.gen).conditions.all (fun cd => checkRealAt cert.prec
          (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd))) := rfl

-- D-PW, D-PC, D-NW: `checkPos`, `checkNz`
example (p : Poly ℚ) (w : PosW) : checkPos p w =
    (decide (0 < w.c) && w.sq.all (fun x => decide (0 ≤ x.1)) &&
      decide (p = CompPoly.CPolynomial.C w.c + (w.sq.map fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2)).sum)) :=
  rfl
example (p : Poly ℚ) (w : NzW) : checkNz p w = checkPos (if w.neg then -p else p) w.w := rfl

-- D-PO: `polyOf` (its equations)
example : polyOf .x = some CompPoly.CPolynomial.X := rfl
example (q : ℚ) : polyOf (.rat q) = some (CompPoly.CPolynomial.C q) := rfl
example (a b : Expr) : polyOf (.add a b) = (polyOf a).bind fun p => (polyOf b).map fun q => p + q := rfl
example (a b : Expr) : polyOf (.mul a b) = (polyOf a).bind fun p => (polyOf b).map fun q => p * q := rfl
example (a : Expr) : polyOf (.neg a) = (polyOf a).map fun p => -p := rfl
example (a : Expr) (k : ℤ) : polyOf (.zpow a k) = if 0 ≤ k then (polyOf a).map fun p => p ^ k.toNat else none := rfl
example (a : Expr) : polyOf (.inv a) = none := rfl
example (a : Expr) : polyOf (.exp a) = none := rfl
example (a : Expr) : polyOf (.log a) = none := rfl

-- D-CL: `checkCondL`
example (a : Expr) (w : NzW) : checkCondL (.nonzero a) w =
    match polyOf a with | some p => checkNz p w | none => false := rfl
example (a : Expr) (w : NzW) : checkCondL (.logArg a) w =
    match polyOf a with | some p => !w.neg && checkPos p w.w | none => false := rfl
example (a : Expr) (w : NzW) : checkCondL (.expArg a) w = true := rfl

-- D-RCL, D-RKL: `RiobooCertQL.toQ`, `checkRiobooQL`
example (cert : RiobooCertQL) : cert.toQ = ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩ := rfl
example (e : Expr) (n : ℕ) (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) (cert : RiobooCertQL) :
    checkRiobooQL e c cert =
    (decide (c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d (Lvl.x n) p.1 p.2) &&
      (nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).length == cert.nzW.length &&
      ((nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).zip cert.nzW).all (fun p => checkNz p.1 p.2) &&
      e.conditions.length == cert.condW.length && (e.conditions.zip cert.condW).all (fun p => checkCondL p.1 p.2)) :=
  rfl

"""

names = [('Q', 'checkChainQ_sound'), ('Q', 'checkRootsQ_sound'), ('Q', 'checkPos_sound'), ('Q', 'checkNz_sound'),
         ('Q', 'polyOf_sound'), ('Q', 'checkCondL_sound'), ('Q', 'integrateExpr_definiteQ'),
         ('Q', 'integrateExpr_lineQ'), ('T', 'trig_floor_checked')]
POLYOF = '''-- polyOf_sound
theorem polyOf_sound :
    ∀ {a : Expr} {p : Poly ℚ}, polyOf a = some p → ∀ t, realValAt t a = evalR p t :=
  @_root_.Risch.Analytic.A6r.polyOf_sound
example : type_of% @polyOf_sound = type_of% @_root_.Risch.Analytic.A6r.polyOf_sound := rfl
#same_binders polyOf_sound _root_.Risch.Analytic.A6r.polyOf_sound
'''
lean = PINS + '\n'.join(POLYOF if n == 'polyOf_sound' else copy(f, n) for f, n in names) + '\nend Adr69CheckR2Q\n'
f = W / 'Test/Adr69Statements.lean'
s = f.read_text()
assert 'Adr69CheckR2Q' not in s
s = s.replace('import Risch.Analytic.HypAlong\n', 'import Risch.Analytic.HypAlong\nimport Risch.Analytic.RiobooTrigQ\n', 1)
s = s.rstrip('\n') + '\n' + lean
f.write_text(s)

rows = r"""    ('checkChainQ pin: div without the norm check (accepts a divisor with zero image: d = 4, 2 − √4)', None,
     'checkChainQ d A B (.div P) = if qnorm d B ≠ 0 ∧ A = qmul d P B then some [P] else none := rfl',
     'checkChainQ d A B (.div P) = if A = qmul d P B then some [P] else none := rfl', 'a different body'),
    ('checkRootsQ pin without 0 < d', None,
     '    (decide (0 < d) && decide rts.Nodup && rts.length == R.natDegree',
     '    (decide rts.Nodup && rts.length == R.natDegree', 'a different body'),
    ('dmul pin with (√d·i)² = +d', None,
     'dmul d u v = (u.1 * v.1 - d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1) := rfl',
     'dmul d u v = (u.1 * v.1 + d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1) := rfl', 'a different body'),
    ('checkPos pin without 0 < c (would certify x² ≠ 0)', None,
     '    (decide (0 < w.c) && w.sq.all (fun x => decide (0 ≤ x.1)) &&',
     '    (decide (0 ≤ w.c) && w.sq.all (fun x => decide (0 ≤ x.1)) &&', 'a different body'),
    ('polyOf pin reading an inverse', None, 'example (a : Expr) : polyOf (.inv a) = none := rfl',
     'example (a : Expr) : polyOf (.inv a) = (polyOf a).map fun p => p := rfl', 'a different body'),
    ('checkCondL pin accepting a negated witness for logArg', None,
     '    match polyOf a with | some p => !w.neg && checkPos p w.w | none => false := rfl',
     '    match polyOf a with | some p => checkNz p w | none => false := rfl', 'a different body'),
    ('nonzeroPolysQ pin without d (A² + B′² instead of A² + d·B′²)', None,
     '        else partAQ d w.qs r * partAQ d w.qs r + CompPoly.CPolynomial.C d * (partBQ d w.qs r * partBQ d w.qs r) := rfl',
     '        else partAQ d w.qs r * partAQ d w.qs r + partBQ d w.qs r * partBQ d w.qs r := rfl', 'a different body'),
    ('R2Q-I with the endpoints swapped on the right (false on cert81: ∫₋₁¹ eˣ/(e²ˣ + 1) > 0)',
     'integrateExpr_definiteQ',
     ['(gFn e o.vals cert.gen x)) b -\n', '(gFn e o.vals cert.gen x)) a :=\n'],
     ['(gFn e o.vals cert.gen x)) a -\n', '(gFn e o.vals cert.gen x)) b :=\n'], 'a false statement'),
    ('R2Q-T with 2π (false on path_floor_checked: Lp − Lm = 2π/√3, the sum is 2/√3)', 'trig_floor_checked',
     '        Lp - Lm = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,',
     '        Lp - Lm = 2 * Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,', 'a false statement'),
    ('R2Q-L with cert implicit', 'integrateExpr_lineQ', '(cert : RiobooCertQL)', '{cert : RiobooCertQL}',
     'a binder change'),
"""
g = W / 'scripts/test_adr69_statements.py'
p = g.read_text()
assert 'checkChainQ pin' not in p
p = p.replace(']\nHONEST = [', rows + ']\nHONEST = [', 1)
tq = (W / 'Test/Adr69R2Q.lean').read_text()
guards = [l for l in tq.split('\n') if l.startswith('#guard')]
tk = (W / 'Test/Kernel/Adr66Trig.lean').read_text()


def stmt(text, name):
    i = text.index(f'theorem {name} ')
    j = text.index(':=', i)
    return text[i:j + 2]


add = ("T7 = 'Test/Adr69R2Q.lean'\nPATHS += [(T7, s) for s in " + repr(guards) + "]\n"
       "PATHS += [(T4, s) for s in " + repr([stmt(tk, 'path_floor_checked'), 'theorem chkQL_ok : chkQL = true :=']) +
       "]\n")
p = p.replace('FILES = sorted(', add + 'FILES = sorted(', 1)
p = p.replace('**The path-test statement check.**',
              'Stage R2-Q (§20, signed off §20.6) adds pins of its checkers\' definitions (`qmul`, `qnorm`, `toRd`,\n'
              '`checkChainQ`, `dmul`, `dpow`, `dEval`, `toCd`, `checkRootsQ`, `partAQ`, `partBQ`, `nonzeroPolysQ`,\n'
              '`checkRootWQ`, `checkRiobooQ`, `checkPos`, `checkNz`, `polyOf`, `checkCondL`, `RiobooCertQL.toQ`,\n'
              '`checkRiobooQL`), copies of its soundness lemmas and of R2Q-I, R2Q-L, R2Q-T, 10 controls, and path pins on\n'
              '`Test/Adr69R2Q.lean` (its `#guard`s) and `path_floor_checked`.\n\n**The path-test statement check.**', 1)
g.write_text(p)
print('applied', len(guards), 'guards')
