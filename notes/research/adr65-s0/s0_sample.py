"""ADR 0065 §28.56 S0 (the lead, 2026-12-23): a seeded random sample of about 2,000 of Rubi's parametric algebraic
entries (as they are), stratified by Rubi file and number of radicals (0, 1, 2+), proportional allocation (at least
one per stratum). Writes s0_sample.json (seed, strata sizes, the sampled ids). Untrusted measurement."""
import json, os, random
from collections import defaultdict
D = os.path.expanduser('~/scratch/adr65/params/s0'); SEED = 20261223; N_TARGET = 2000
rows = [r for r in json.load(open(D + '/s0_entries.json')) if r['cls'] == 'param-algebraic']
def stratum(r):
    k = len(r['radicals']); return f"{r['file'][:7]}|{'0' if k == 0 else ('1' if k == 1 else '2+')}"
strata = defaultdict(list)
for r in rows: strata[stratum(r)].append(f"{r['file'][:7]}:{r['line']}")
N = len(rows); rnd = random.Random(SEED); sample = {}; sizes = {}
for h in sorted(strata):
    ids = sorted(strata[h]); n = max(1, round(N_TARGET * len(ids) / N)); n = min(n, len(ids))
    sample[h] = sorted(rnd.sample(ids, n)); sizes[h] = len(ids)
sub2 = sorted(random.Random(SEED + 1).sample([i for h in sample for i in sample[h] if not h.endswith('|0')], 300))
json.dump(dict(seed=SEED, population=N, strata_sizes=sizes, sample=sample, second_draw_subsample=sub2),
          open(D + '/s0_sample.json', 'w'), indent=0)
print('population', N, 'strata', len(strata), 'sample', sum(len(v) for v in sample.values()),
      'with radicals', sum(len(v) for h, v in sample.items() if not h.endswith('|0')), 'second-draw subsample', len(sub2))
