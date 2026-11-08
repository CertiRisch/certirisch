"""Triage (untrusted, research only): classify the radical-containing entries of
corpus/explog_excluded.json for notes/research/v2-scope.md (§2.4) and ADR 0009.

- Where the radicals sit: bottom level (radicand in Q(x)) or above an exp/log step.
- For one bottom-level radical y^n = a: the genus by Riemann-Hurwitz for the cyclic cover,
  and (n = 2, genus 0) whether a Q-point was found by a bounded search.
- For radicals above exp/log: whether the integrand is x-free after theta = exp(q x)
  (f dx = f/theta dtheta) or after theta = log x (x f), i.e. purely algebraic in theta.

SymPy does the algebra and nothing is proved. Genus is of the field, not of the smallest
field containing the integrand.

Usage: ~/venvs/risch/bin/python -I notes/research/v2-scope-triage.py corpus/explog_excluded.json
"""
import json
import sys
from collections import Counter
from functools import reduce
from math import gcd

import sympy as sp

x, t = sp.symbols('x t')


def radicals(e):
    out = set()
    for p in sp.preorder_traversal(e):
        if isinstance(p, sp.Pow) and p.exp.is_Rational and not p.exp.is_Integer:
            out.add((sp.simplify(p.base), p.exp.q))
    return out


def is_ratfun_x(b):
    return (not b.has(sp.exp, sp.log) and all(s == x for s in b.free_symbols)
            and b.is_rational_function(x))


def genus_radical(a, n):
    """Genus of y^n = a over Qbar(x), or (None, reason) if not geometrically irreducible."""
    num, den = sp.fraction(sp.together(a))
    facs = []
    for poly, sign in ((num, 1), (den, -1)):
        _, fl = sp.factor_list(sp.Poly(poly, x))
        for f, e in fl:
            if f.degree() > 0:
                facs.append((f.degree(), sign * e))
    es = [e for _, e in facs]
    vinf = -sum(d * e for d, e in facs)
    d = reduce(gcd, es + [n])
    if d != 1:
        return None, 'not absolutely irreducible (gcd %d)' % d
    s = sum(deg * (n - gcd(n, abs(e))) for deg, e in facs) + (n - gcd(n, abs(vinf)))
    return (-2 * n + s) // 2 + 1, facs


def conic_point(a):
    """n = 2: is there an obvious Q-point on y^2 = a? (odd degree or square leading
    coefficient: a point at infinity; else |x| <= 30). None = none found, not a proof."""
    num, den = sp.fraction(sp.together(a))
    q = sp.Poly(sp.expand(num * den), x)
    if q.degree() % 2 == 1 or sp.sqrt(q.LC()).is_Rational:
        return True
    for v in range(-30, 31):
        val = q.eval(v)
        if val >= 0 and sp.sqrt(val).is_Rational:
            return True
    return None


def classify_one(g, tag):
    rad = radicals(g)
    if len(rad) > 1:
        return 'several radicals' + tag
    (b, n), = rad
    gg, info = genus_radical(b, n)
    if gg is None:
        return info + tag
    if gg == 0 and n == 2:
        return 'genus 0, n=2, %s%s' % ('Q-point found' if conic_point(b) else
                                        'no Q-point found', tag)
    return 'genus %d, n=%d%s' % (gg, n, tag)


def try_exp(e):
    e2 = sp.powsimp(sp.expand_power_exp(e))
    rep = {}
    for a in e2.atoms(sp.exp):
        q = sp.simplify(a.args[0] / x)
        if not q.is_Rational:
            return None
        rep[a] = t ** q
    f = sp.simplify(e2.xreplace(rep) / t)
    return None if f.has(x) or f.has(sp.exp, sp.log) else f


def try_log(e):
    f = sp.simplify((x * e).xreplace({sp.log(x): t}))
    return None if f.has(x) or f.has(sp.exp, sp.log) else f


def main(path):
    rows = json.load(open(path))
    bottom, mixed, other = Counter(), Counter(), 0
    examples = {}
    for r in rows:
        e = sp.sympify(r['f_sympy'], locals={'x': x})
        rad = radicals(e)
        if not rad:
            other += 1
            continue
        if all(is_ratfun_x(b) for b, _ in rad):
            tag = ' + exp/log above' if e.has(sp.exp, sp.log) else ' (no exp/log node)'
            k = classify_one(e, tag)
            bottom[k] += 1
        else:
            g = None
            for kind, fn in (('exp', try_exp), ('log', try_log)):
                g = fn(e)
                if g is not None:
                    break
            k = ('x-free after theta = %s: ' % kind + classify_one(g.subs(t, x), '')
                 if g is not None else 'not x-free (genuinely mixed)')
            mixed[k] += 1
        examples.setdefault(k, []).append((r['id'], r['f_sympy']))
    print('entries: %d; no radical: %d' % (len(rows), other))
    for title, c in (('BOTTOM LEVEL (radicand in Q(x))', bottom),
                     ('RADICAL ABOVE AN EXP/LOG STEP', mixed)):
        print('%s: %d' % (title, sum(c.values())))
        for k in sorted(c):
            print('  %3d  %s   e.g. %s' % (c[k], k, examples[k][:2]))


if __name__ == '__main__':
    main(sys.argv[1])
