"""S0 report on the seeded stratified sample: stratified estimates of each group's share of the 17,484 parametric
algebraic entries, with 95% margins (1.96·sqrt(Σ W_h² p_h(1−p_h)/(n_h−1)·(1−n_h/N_h)); strata of one sampled entry
use p_h(1−p_h) ≤ 1/4 over n_h). Untrusted."""
import json, os, math
from collections import defaultdict, Counter
D = os.path.expanduser('~/scratch/adr65/params/s0')
S = json.load(open(D + '/s0_sample.json')); N = S['population']
rows = {f"{r['file'][:7]}:{r['line']}": r for r in json.load(open(D + '/s0_entries.json')) if r['cls'] == 'param-algebraic'}
runs = defaultdict(dict)
for l in open(D + '/s0_sample_runs_v2.jsonl'):
    x = json.loads(l); runs[x['id']][x['kind']] = x
def parse(x):
    if x is None: return None
    if x['rc'] == 124: return ('timeout',)
    if x['rc'] != 0: return ('error',)
    o = x['out']
    if o.startswith('none'): return ('none',)
    if 'notAccepted' in o: return ('notAccepted',)
    f = dict(kv.split('=', 1) for kv in o.split('\t')[1:] if '=' in kv)
    return ('acc', int(f['genus']), f['branch'])
import re
def const_only(r): return all(not re.search(r'(?<![A-Za-z_])x(?![A-Za-z_])', b) for b, q in r['radicals'])
BR = {'residueFree': 0, 'rat': 1, 'rb': 2}
def general(r, a, b):
    """The lead's rule (2026-12-23): of two classified draws the more general is right: higher genus, accepted
    (irreducible) over notAccepted; within a genus rb > rat > residueFree. accepted vs none: none if the entry's
    radicals are all of constants (a square value only looks like class C), else accepted. A timeout or error on
    one side: the other side."""
    if b is None or a == b: return a
    if a[0] in ('timeout', 'error'): return b
    if b[0] in ('timeout', 'error'): return a
    if a[0] == 'acc' and b[0] == 'acc':
        return max(a, b, key=lambda t: (t[1], BR[t[2]]))
    acc = a if a[0] == 'acc' else (b if b[0] == 'acc' else None)
    if acc is None: return a if a[0] == 'notAccepted' else b
    other = b if acc is a else a
    if other[0] == 'notAccepted': return acc
    return other if const_only(r) else acc
def cause(r, a, b):
    if a is None or b is None or a == b: return None
    if 'timeout' in (a[0], b[0]) or 'error' in (a[0], b[0]): return 'time limit on one side'
    if a[0] == 'acc' and b[0] == 'acc':
        return 'genus differs' if a[1] != b[1] else 'branch differs (rb/rat/residueFree)'
    if 'notAccepted' in (a[0], b[0]) and 'acc' in (a[0], b[0]): return 'accepted vs reducible'
    return 'class C input vs none' + (' (constant radicals)' if const_only(r) else '')
CR = json.load(open(D + '/s0_constant_radicals_v2.json')); CONST = set(CR['strict']) | set(CR['after powers'])
def label(i):
    r = rows[i]
    if not r['radicals']: return 'outside class C: no radical (rational in x)'
    if i in CONST: return 'outside class C: radicals only of constants (ℚ(a) with a root)'
    a = general(r, parse(runs[i].get('cls1')), parse(runs[i].get('cls2')))
    if a is None: return None
    if a[0] == 'timeout': return 'not classified in time (20 s)'
    if a[0] == 'error': return 'classification error'
    if a[0] == 'none': return 'outside class C: radicals only in constants' if const_only(r) else 'outside class C: no single curve'
    if a[0] == 'notAccepted': return 'outside class C: curve not accepted'
    return 'genus 0' if a[1] == 0 else 'genus >= 1'
def est(pred, cond=None):
    """Stratified estimate of P(pred | cond) over the population (ratio estimator when cond given)."""
    num = den = 0.0; var_terms = []; done = 0; tot = 0
    for h, ids in S['sample'].items():
        Nh = S['strata_sizes'][h]; lab = [(i, label(i)) for i in ids]; lab = [(i, l) for i, l in lab if l is not None]
        nh = len(lab); tot += len(ids); done += nh
        if nh == 0: continue
        c = [i for i, l in lab if cond is None or cond(i, l)]
        y = [1 if pred(i, l) else 0 for i, l in lab if cond is None or cond(i, l)]
        w = Nh / nh
        num += w * sum(y); den += w * (len(c) if cond else nh)
        var_terms.append((Nh, nh, [(1 if (cond is None or cond(i, l)) else 0, 1 if ((cond is None or cond(i, l)) and pred(i, l)) else 0) for i, l in lab]))
    if den == 0: return None
    R = num / den
    # linearized variance of the ratio (z = y − R·c per unit)
    V = 0.0
    for Nh, nh, uc in var_terms:
        z = [yv - R * cv for cv, yv in uc]
        if nh > 1:
            m = sum(z) / nh; s2 = sum((v - m) ** 2 for v in z) / (nh - 1)
        else:
            s2 = 0.25
        V += Nh ** 2 * s2 / nh * (1 - nh / Nh)
    moe = 1.96 * math.sqrt(V) / den
    return R, moe, done, tot, den
def show(name, pred, cond=None):
    r = est(pred, cond)
    if r: print(f'  {name:52s} {100*r[0]:5.1f}% ± {100*r[1]:4.1f}   (≈ {r[0]*r[4]:7.0f} entries)')
r = est(lambda i, l: True)
print(f'S0 sample: seed {S["seed"]}, {r[3]} sampled of {N}, {r[2]} classified so far; shares of the population, 95% margins')
labels = sorted({label(i) for h in S['sample'] for i in S['sample'][h]} - {None})
for L in labels: show(L, lambda i, l, L=L: l == L)
print('\nentries with two or more radicals:')
two = lambda i, l: len(rows[i]['radicals']) >= 2
for L in labels:
    if L.startswith('outside class C: no radical'): continue
    show(L, lambda i, l, L=L: l == L, two)
print('\nS3 alone (genus 0 over ℚ(a); no torsion):')
g0 = lambda i, l: l == 'genus 0'
show('genus 0 with one parameter (FQ 1)', lambda i, l: len(rows[i]['params']) == 1, g0)
show('genus 0, any number of parameters (FQ k)', lambda i, l: True, g0)
g1 = lambda i, l: l == 'genus >= 1'
br = lambda i: general(rows[i], parse(runs[i].get('cls1')), parse(runs[i].get('cls2')))[2]
show('genus >= 1 residue-free (no torsion needed), FQ k', lambda i, l: br(i) == 'residueFree', g1)
show('genus >= 1 residue-free, one parameter (FQ 1)', lambda i, l: br(i) == 'residueFree' and len(rows[i]['params']) == 1, g1)
for b in ('rat', 'rb'): show(f'genus >= 1, branch {b} (needs torsion: S4/S5)', lambda i, l, b=b: br(i) == b, g1)
# disagreement between the two draws (radical entries with both draws done)
cz = Counter(); both = 0
for h, ids in S['sample'].items():
    for i in ids:
        r = rows[i]
        if not r['radicals'] or 'cls1' not in runs[i] or 'cls2' not in runs[i]: continue
        both += 1; c = cause(r, parse(runs[i]['cls1']), parse(runs[i]['cls2']))
        if c: cz[c] += 1
n = sum(cz.values())
if both:
    print(f'\ndraws disagree on {n} of {both} sampled entries with a radical ({100*n/both:.1f}%), by cause:', dict(cz.most_common()))
    g = sum(v for k, v in cz.items() if k in ('genus differs', 'accepted vs reducible') or k.startswith('class C input'))
    print(f'  affecting the group (genus 0 / genus >= 1 / outside): {g} ({100*g/both:.1f}%); resolved by the rule above')
tool = Counter()
for h, ids in S['sample'].items():
    for i in ids:
        t = runs[i].get('tool'); l = label(i)
        if t and l: tool[(l, t.get('verdict'))] += 1
print('\nthe tool today on the sampled raw text (counts):')
for (l, v), n in sorted(tool.items()): print(f'  {l:48s} {str(v):14s} {n}')
