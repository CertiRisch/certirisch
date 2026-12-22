import json, sympy as sp
x=sp.Symbol('x')
R=json.load(open('notes/research/analytic-model/adr68/qi/s1/results.json'))
TR=(sp.sin,sp.cos,sp.tan,sp.cot,sp.sec,sp.csc)
rows=[]
for r in R:
    if r['id'].startswith('x:') or r.get('stage')!='ran': continue
    e=sp.sympify(r['tool'].replace('^','**'),locals={'x':x})
    args=set()
    for f in e.atoms(sp.Function):
        if isinstance(f,TR): args.add(f.args[0])
    bad=[]
    for a in args:
        if a.is_polynomial(x) and all(c.is_rational for c in sp.Poly(a,x).all_coeffs()): continue
        bad.append(a)
    rows.append((r['id'],r['tool'],r['result'],[str(a) for a in args],[str(a) for a in bad]))
for row in rows:
    if row[4]: print(row[0],'|',row[1],'|',row[2],'| nonpoly args:',row[4])
import collections
print(len(rows), collections.Counter(r[2] for r in rows), collections.Counter((r[2],bool(r[4])) for r in rows))
print('no trig:', [r[0]+' '+r[1] for r in rows if not r[3]])
