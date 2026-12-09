"""Corpus reach of the three S2bInR narrowings (debt 27 scoping). Reuses the ported predicates of
~/scratch/s2bp/narrow/measure.py (cross-checked against Lean there)."""
import sys, json, collections, importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location("m", "/home/claude/scratch/s2bp/narrow/measure.py")
m = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(m)
def xfreeExpArgHasExp(t):
    return any(s[0]=='exp' and m.xfree(s[1]) and any(u[0]=='exp' for u in m.subterms(s[1])) for s in m.subterms(t))
def logKinds(t):
    k=set()
    for s in m.subterms(t):
        if s[0]=='exp':
            for u in m.subterms(s[1]):
                if u[0]=='log': k.add('xfree-log' if m.xfree(u) else 'x-log')
    return k
c=collections.Counter(); ex=collections.defaultdict(list)
for r in m.rows:
    t=m.parse(r['lean'])
    c['all entries with a Lean form']+=1
    if not m.sfIn(t): continue
    c['sfIn']+=1
    el=m.eal(t); n1=m.xfreeExpInside(t); n2=xfreeExpArgHasExp(t)
    if el:
        c['sfIn, expArgHasLog']+=1
        ks=logKinds(t)
        key='only x-free logs in exp args' if ks=={'xfree-log'} else ('only x-dependent logs' if ks=={'x-log'} else 'both')
        c['  expArgHasLog: '+key]+=1; ex[key].append(r['src']+' '+r['id'])
        if not n1 and not n2: c['  expArgHasLog alone (no other narrowing)']+=1
    if n1: c['sfIn, expArgHasXFreeExp']+=1; ex['n1'].append(r['id'])
    if n2: c['sfIn, xFreeExpArgHasExp']+=1; ex['n2'].append(r['id'])
    if not el and not n1 and not n2: c['S2bInR (all three false)']+=1
for k,v in c.items(): print(f"{k}: {v}")
for k in ex: print(k, collections.Counter(x.split()[0] for x in ex[k]), ex[k][:5])

def show(t):
    k=t[0]
    if k=='x': return 'x'
    if k=='cst': return f"{t[1][1]}" if t[1][2]==1 or t[1][0]=='p' else f"{t[1][1]}/{t[1][2]}"
    if k in('add','mul'): return '('+show(t[1])+(' + ' if k=='add' else '*')+show(t[2])+')'
    if k=='neg': return '-'+show(t[1])
    if k=='inv': return '1/'+show(t[1])
    if k=='zpow': return show(t[1])+'^'+str(t[2])
    return k+'('+show(t[1])+')'
import random; random.seed(1)
def argshape(t):
    out=set()
    for s in m.subterms(t):
        if s[0]=='exp' and any(u[0]=='log' for u in m.subterms(s[1])):
            a=s[1]
            if a[0]=='mul' and (a[1][0]=='cst' and a[2][0]=='log' or a[2][0]=='cst' and a[1][0]=='log'):
                cst=a[1] if a[1][0]=='cst' else a[2]
                out.add('c*log, c integer' if cst[1][0]=='q' and cst[1][2]==1 else 'c*log, c fractional')
            elif a[0]=='log': out.add('log alone')
            else: out.add('other (x-dependent coefficient or sums)')
    return out
cc=collections.Counter(); samp=collections.defaultdict(list)
for r in m.rows:
    t=m.parse(r['lean'])
    if m.sfIn(t) and m.eal(t):
        for a in argshape(t): cc[a]+=1; samp[a].append(show(t)[:110])
print(cc)
for k,v in samp.items():
    print('==',k)
    for s in random.sample(v,min(4,len(v))): print('  ',s)
