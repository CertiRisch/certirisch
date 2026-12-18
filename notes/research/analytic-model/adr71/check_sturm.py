from fractions import Fraction as F
import itertools, random
def trim(p):
    while p and p[-1]==0: p.pop()
    return p
def sub(a,b):
    n=max(len(a),len(b)); return trim([(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0) for i in range(n)])
def mul(a,b):
    if not a or not b: return []
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return trim(r)
def mod(a,b):
    a=a[:]
    while len(a)>=len(b) and a:
        c=a[-1]/b[-1]; d=len(a)-len(b)
        a=sub(a,[F(0)]*d+[c*x for x in b])
    return a
def der(p): return trim([i*p[i] for i in range(1,len(p))])
def ev(p,x): return sum(c*x**i for i,c in enumerate(p))
def sturm(p,q):
    out=[]
    while p:
        out.append(p); p,q=q,[-c for c in mod(p,q)] if q else []
    return out
def sgnvar(vals):
    s=[1 if v>0 else -1 for v in vals if v!=0]
    return sum(1 for i in range(len(s)-1) if s[i]!=s[i+1])
def V(S,x): return sgnvar([ev(q,x) for q in S])
bad=0
random.seed(1)
for trial in range(3000):
    roots=[F(random.randint(-4,4),random.choice([1,2])) for _ in range(random.randint(1,4))]
    mults=[random.randint(1,3) for _ in roots]
    p=[F(random.choice([1,-1,2,-3]))]
    for r,m in zip(roots,mults):
        for _ in range(m): p=mul(p,[-r,F(1)])
    if random.random()<0.3: p=mul(p,[F(1),F(0),F(1)])  # x^2+1
    S=sturm(p,der(p)); rs=set(roots)
    pts=sorted(set([F(k,4) for k in range(-20,21)]))
    for a in pts:
        if ev(p,a)==0: continue
        for b in pts:
            if b<=a: continue
            n=len([r for r in rs if a<r<=b])
            if n!=V(S,a)-V(S,b):
                bad+=1
                if bad<5: print("Ioc FAIL", roots,mults,a,b,n,V(S,a),V(S,b))
print("Ioc failures:",bad)
# minimal counterexample search for Ioc, and checks of Ioo and S-infinity
best=None
for roots_m in [((0,2),(1,1)),((0,2),(2,1)),((0,2),(-1,1)),((0,3),(1,1)),((0,2),(1,2))]:
    p=[F(1)]; rs=[]
    for r,m in roots_m:
        rs.append(F(r))
        for _ in range(m): p=mul(p,[-F(r),F(1)])
    S=sturm(p,der(p))
    for a in [F(k,2) for k in range(-6,7)]:
        if ev(p,a)==0: continue
        for b in rs:
            if b<=a: continue
            n=len([r for r in set(rs) if a<r<=b])
            if n!=V(S,a)-V(S,b): print("Ioc counterexample: roots",roots_m,"a",a,"b",b,"count",n,"V(a)-V(b)",V(S,a)-V(S,b)); break
        else: continue
        break
bi=0; bs=0
random.seed(2)
for trial in range(3000):
    roots=[F(random.randint(-4,4),random.choice([1,2])) for _ in range(random.randint(1,4))]
    mults=[random.randint(1,3) for _ in roots]
    p=[F(random.choice([1,-1,2,-3]))]
    for r,m in zip(roots,mults):
        for _ in range(m): p=mul(p,[-r,F(1)])
    if random.random()<0.3: p=mul(p,[F(1),F(0),F(1)])
    S=sturm(p,der(p)); rs=set(roots)
    pts=[F(k,4) for k in range(-20,21)]
    for a in pts:
        for b in pts:
            if b<=a or ev(p,a)==0 or ev(p,b)==0: continue
            if len([r for r in rs if a<r<b])!=V(S,a)-V(S,b): bi+=1
    top=sgnvar([q[-1] for q in S]); bot=sgnvar([(-1)**(len(q)-1)*q[-1] for q in S])
    if len(rs)!=bot-top: bs+=1
print("Ioo failures:",bi,"Sinf failures:",bs)
ba=0; sq=0; tested=0
random.seed(3)
for trial in range(3000):
    roots=[F(random.randint(-4,4),random.choice([1,2])) for _ in range(random.randint(1,4))]
    mults=[random.randint(1,3) for _ in roots]
    p=[F(random.choice([1,-1,2,-3]))]
    for r,m in zip(roots,mults):
        for _ in range(m): p=mul(p,[-r,F(1)])
    if random.random()<0.3: p=mul(p,[F(1),F(0),F(1)])
    S=sturm(p,der(p)); rs=set(roots); dp=der(p)
    pts=sorted(set([F(k,4) for k in range(-20,21)]+list(rs)))
    for a in pts:
        if ev(p,a)==0: continue
        for b in pts:
            if b<=a: continue
            if ev(p,b)!=0 and ev(dp,b)==0 and False: pass
            if ev(p,b)==0 and ev(dp,b)==0: continue   # b a multiple root: excluded by the amendment
            tested+=1
            if len([r for r in rs if a<r<=b])!=V(S,a)-V(S,b): ba+=1
print("amended Ioc (b not a multiple root) failures:",ba,"of",tested)
