"""ADR 0055 v5 reach on the seeded 200 sample: status, sfIn (all entries), passes, charged, v4 comparison."""
import json, collections
R='/home/claude/scratch/tb-scope/rt/'
def load(f):
    d={}
    for l in open(R+f):
        r=json.loads(l); a=r.get('answer') or {}
        d[r['id']]=(a.get('status') if a else r['status'], a)
    return d
v5=load('p_tbdraft_s200v5.jsonl')
v4=load('p_tbdraft_s200v4.jsonl'); v4.update(load('p_tbdraft_slow8v4.jsonl'))  # v4 with its 8 re-runs
sfin={i:a.get('sfIn') for i,(s,a) in load('p_tbsfin_s200v5.jsonl').items()}
sfin4={i:a.get('sfIn') for i,(s,a) in load('p_tbsfin_s200v4.jsonl').items()}
print('sample', len(v5))
print('v5 status', collections.Counter(s for s,_ in v5.values()).most_common())
built={i:a for i,(s,a) in v5.items() if s in ('abs','gen')}
print('built', len(built))
print('v4 (with re-runs) -> v5', collections.Counter((v4[i][0], v5[i][0]) for i in v5).most_common())
print('answer changed on entries both built', [i for i in built if v4[i][0] in ('abs','gen') and v4[i][0]!=v5[i][0]])
print('sfIn on all 200 (tbsfin)', collections.Counter(sfin.values()).most_common(), 'same as v4', sfin==sfin4)
print('sfIn by v5 status', collections.Counter((v5[i][0], sfin[i]) for i in v5).most_common())
print('sfIn vs trace sf on built', collections.Counter((a['sfIn'], a['sf']) for a in built.values()).most_common())
print('passes used (built)', sorted(collections.Counter(a['passes'] for a in built.values()).items()))
print('passes <= fuel', all(a['passes'] <= a['fuel'] for a in built.values()), 'max passes/fuel', max((a['passes'], a['fuel']) for a in built.values()))
print('charged = passes - 1 (built)', all(a['charged'] == a['passes'] - 1 for a in built.values()), sorted(collections.Counter(a['charged'] for a in built.values()).items()))
print('free', collections.Counter(a['free'] for a in built.values()), 'nW>0', sum(1 for a in built.values() if a['nW']>0))
print('refusals', collections.Counter(s for s,a in v5.values() if s not in ('abs','gen','timeout')))
