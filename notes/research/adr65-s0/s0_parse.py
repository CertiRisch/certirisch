"""ADR 0065 §28.56 S0 (untrusted measurement): Rubi's algebraic test files as they are.
Every entry {integrand, x, steps, result}; integrands with a free symbol besides x are the parametric ones.
Classes: 'param-algebraic' (only +,*,^ with rational exponents; parameters only in coefficients/bases),
'symbolic exponent' (a parameter in an exponent), 'not algebraic' (another function), 'parse error'.
No entry is chosen or rewritten: the integrand text is converted to the tool's syntax mechanically (sympy str, ** -> ^).
Usage: ~/venvs/risch/bin/python -I s0_parse.py RUBI_ALG_DIR OUT.json"""
import json, sys
from collections import Counter
from pathlib import Path
import sympy as sp
from sympy.parsing.mathematica import parse_mathematica
x = sp.Symbol('x')

def split_top(s):
    s = s.strip()[1:-1]; out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([{': depth += 1
        if ch in ')]}': depth -= 1
        if ch == ',' and depth == 0: out.append(cur.strip()); cur = ''
        else: cur += ch
    out.append(cur.strip()); return out

def classify(f):
    params = sorted(str(s) for s in f.free_symbols - {x})
    for e in sp.preorder_traversal(f):
        if isinstance(e, sp.Function) or (e.is_Function if hasattr(e, 'is_Function') else False):
            return 'not algebraic', params
        if isinstance(e, sp.Pow) and not e.exp.is_Rational:
            if e.exp.free_symbols: return 'symbolic exponent', params
            return 'not algebraic', params
    return 'param-algebraic', params

def radicals(f):
    """The distinct (base, denominator) pairs of fractional powers."""
    rs = set()
    for e in sp.preorder_traversal(f):
        if isinstance(e, sp.Pow) and e.exp.is_Rational and e.exp.q != 1:
            rs.add((str(e.base), int(e.exp.q)))
    return sorted(rs)

rows, cnt = [], Counter()
for path in sorted(Path(sys.argv[1]).glob('*.m')):
    for lineno, ln in enumerate(open(path, encoding='utf-8'), start=1):
        ln = ln.strip()
        if not (ln.startswith('{') and ln.endswith('}')): continue
        p = split_top(ln)
        if len(p) != 4 or p[1] != 'x': continue
        try:
            f = parse_mathematica(p[0])
        except Exception:
            cnt['parse error'] += 1; continue
        if f.free_symbols - {x} == set():
            cnt['parameter-free'] += 1; continue
        cls, params = classify(f)
        cnt[cls] += 1
        r = dict(file=path.name, line=lineno, raw=p[0], f=str(f), cls=cls, params=params)
        if cls == 'param-algebraic':
            r['radicals'] = radicals(f)
            r['tool'] = str(f).replace('**', '^')
        rows.append(r)
json.dump(rows, open(sys.argv[2], 'w'), indent=0)
print(dict(cnt))
pa = [r for r in rows if r['cls'] == 'param-algebraic']
print('param-algebraic by number of parameters:', dict(sorted(Counter(len(r['params']) for r in pa).items())))
print('param-algebraic by number of distinct radicals:', dict(sorted(Counter(len(r['radicals']) for r in pa).items())))
print('param-algebraic by radical denominators:', dict(Counter(tuple(sorted({q for _, q in r['radicals']})) for r in pa).most_common(8)))
print('param-algebraic by file:'); 
for k, v in sorted(Counter(r['file'][:7] for r in pa).items()): print('  ', k, v)
