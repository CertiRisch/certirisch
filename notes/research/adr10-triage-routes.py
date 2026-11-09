"""ADR 0010 draft (untrusted research): which radical-above-exp/log entries each route reaches.
Route A (descent lemma): integrand x-free after theta = e^{qx} (f/theta), or x*f x-free after theta = log x.
Route B (x as a stored step): the single radicand is rational in theta (theta = e^{x/k} or log x),
  every exp(r x) with r rational, every log x; x may appear anywhere else (it becomes a step).
Usage: ~/venvs/risch/bin/python -I notes/research/adr10-triage-routes.py corpus/explog_excluded.json notes/research/v2-scope-triage.py"""
import json, sys, importlib.util
from math import lcm
import sympy as sp
spec = importlib.util.spec_from_file_location("tri", sys.argv[2]); T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
x, u = T.x, sp.Symbol('u')

def route_b(e):
    rad = T.radicals(e)
    if len(rad) != 1: return None, 'radicals: %d' % len(rad)
    (b, n), = rad
    if T.is_ratfun_x(b): return None, 'bottom level (ADR 0009)'
    # exp case
    exps = [a for a in b.atoms(sp.exp)] + [a for a in e.atoms(sp.exp)]
    rs = []
    for a in set(exps):
        r = sp.simplify(a.args[0] / x)
        if r.is_Rational: rs.append(r)
    if b.has(sp.exp) and not b.has(sp.log):
        bad = [a for a in b.atoms(sp.exp) if not sp.simplify(a.args[0]/x).is_Rational]
        if bad: return None, 'radicand has exp of non-linear argument %s' % bad[0]
        k = lcm(*[int(r.q) for r in rs]) if rs else 1
        bb = sp.simplify(sp.powsimp(sp.expand_power_exp(b)).xreplace({a: u ** int(sp.simplify(a.args[0]/x) * k) for a in b.atoms(sp.exp)}))
        if bb.has(x): return None, 'radicand not rational in theta'
        kind = 'exp(x/%d)' % k if k != 1 else 'exp(x)'
    elif b.has(sp.log) and not b.has(sp.exp):
        bb = b.xreplace({sp.log(x): u})
        if bb.has(x) or bb.has(sp.log): return None, 'radicand has log of something other than x'
        kind = 'log(x)'
    else:
        return None, 'radicand mixes exp and log'
    g, info = T.genus_radical(bb.subs(u, x), n)
    if g is None: return None, info
    if g != 0: return None, 'genus %d' % g
    if n == 2 and not T.conic_point(bb.subs(u, x)): return None, 'n=2, no Q-point found'
    # other functions?
    if any(isinstance(s, sp.Function) and not isinstance(s, (sp.exp, sp.log)) for s in sp.preorder_traversal(e)):
        return None, 'non exp/log function'
    return kind, 'n=%d, a(theta)=%s' % (n, bb)

def route_a(e):
    for kind, fn in (('exp', T.try_exp), ('log', T.try_log)):
        g = fn(e)
        if g is not None:
            k = T.classify_one(g.subs(T.t, x), '')
            return k.startswith('genus 0') and 'no Q-point' not in k, kind + ': ' + k
    return False, 'not x-free'

rows = json.load(open(sys.argv[1]))
A = B = AB = 0
out = []
for r in rows:
    e = sp.sympify(r['f_sympy'], locals={'x': x})
    rad = T.radicals(e)
    if not rad or all(T.is_ratfun_x(b) for b, _ in rad): continue
    a_ok, a_why = route_a(e)
    b_kind, b_why = route_b(e)
    A += bool(a_ok); B += bool(b_kind); AB += bool(a_ok and b_kind)
    out.append((r['id'], r['f_sympy'], 'A' if a_ok else '-', 'B' if b_kind else '-', a_why, (b_kind or '') + ' ' + b_why))
for o in sorted(out, key=lambda o: (o[3], o[2], o[0])):
    print('%-12s %s%s  %-55s | A: %s | B: %s' % (o[0], o[2], o[3], o[1], o[4], o[5]))
print('radical above exp/log: %d; route A: %d; route B: %d; both: %d' % (len(out), A, B, AB))
