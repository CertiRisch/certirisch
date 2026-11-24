"""ADR 0055 v3 reach on the seeded 200 sample: status, sfIn, sfB (trace), v2 comparison."""
import json, collections
R='/home/claude/scratch/tb-scope/rt/'
v3={}
for l in open(R+'p_tbdraft_s200v3.jsonl'):
    r=json.loads(l); a=r.get('answer') or {}
    v3[r['id']]=(a.get('status') if a else r['status'], a)
v2={}
for f in ['p_tbdraft_s200.jsonl','p_tbdraft_slow10.jsonl']:
    for l in open(R+f):
        r=json.loads(l); a=r.get('answer') or {}
        st=a.get('status') if a else r['status']
        if r['id'] not in v2 or st in ('abs','gen'): v2[r['id']]=(st,a)
print('sample', len(v3))
print('v3 status', collections.Counter(s for s,_ in v3.values()).most_common())
built={i:a for i,(s,a) in v3.items() if s in ('abs','gen')}
print('built', len(built))
print('v2 -> v3', collections.Counter((v2[i][0], v3[i][0]) for i in v3).most_common())
print('sfIn on built', collections.Counter((a['status'], a['sfIn'], a['sf']) for a in built.values()).most_common())
print('sfIn on all answered', collections.Counter(a.get('sfIn') for s,a in v3.values() if a).most_common())
print('v2 conditional ids', [i for i,(s,a) in v2.items() if a and a.get('sf') is False and s in ('abs','gen')])
print('free', collections.Counter(a['free'] for a in built.values()))
print('nW>0', sum(1 for a in built.values() if a['nW']>0))
print('refusals', collections.Counter(s for s,a in v3.values() if s not in ('abs','gen','timeout')))
