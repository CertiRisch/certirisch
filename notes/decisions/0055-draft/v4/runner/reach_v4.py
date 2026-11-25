"""ADR 0055 v4 reach on the seeded 200 sample: status, sfIn (all entries), sfB, passes, v3 comparison."""
import json, collections
R='/home/claude/scratch/tb-scope/rt/'
def load(f):
    d={}
    for l in open(R+f):
        r=json.loads(l); a=r.get('answer') or {}
        d[r['id']]=(a.get('status') if a else r['status'], a)
    return d
v4=load('p_tbdraft_s200v4.jsonl'); v3=load('p_tbdraft_s200v3.jsonl')
sfin={i:a.get('sfIn') for i,(s,a) in load('p_tbsfin_s200v4.jsonl').items()}
print('sample', len(v4))
print('v4 status', collections.Counter(s for s,_ in v4.values()).most_common())
built={i:a for i,(s,a) in v4.items() if s in ('abs','gen')}
print('built', len(built))
print('v3 -> v4', collections.Counter((v3[i][0], v4[i][0]) for i in v4).most_common())
print('sfIn on all 200 (tbsfin)', collections.Counter(sfin.values()).most_common())
print('sfIn by v4 status', collections.Counter((v4[i][0], sfin[i]) for i in v4).most_common())
print('sfIn vs trace sf on built', collections.Counter((a['sfIn'], a['sf']) for a in built.values()).most_common())
print('v3 sfIn true, v4 false', [i for i,(s,a) in v3.items() if a and a.get('sfIn') and not sfin[i]])
print('passes used (built)', sorted(collections.Counter(a['passes'] for a in built.values()).items()))
print('passes <= fuel', all(a['passes'] <= a['fuel'] for a in built.values()), 'max passes/fuel', max((a['passes'], a['fuel']) for a in built.values()))
print('free', collections.Counter(a['free'] for a in built.values()), 'nW>0', sum(1 for a in built.values() if a['nW']>0))
print('refusals', collections.Counter(s for s,a in v4.values() if s not in ('abs','gen','timeout')))
