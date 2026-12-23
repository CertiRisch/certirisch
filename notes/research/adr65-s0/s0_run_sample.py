"""ADR 0065 §28.56 S0 on the seeded stratified sample (s0_sample.json; the lead, 2026-12-23). Per sampled entry with a
radical: class C classification at seeded specialization 1 (the second-draw subsample also at specialization 2); per
sampled entry: the tool today on the raw text. Separate processes (ProcessPoolExecutor), results written as they
complete; light jobs (heavy_run --light: the 2-CPU light slice, left as it is). Classification limit 20 s: slower
runs are recorded as "not classified in time" (rc 124), not dropped. Earlier runs (s0_cls.jsonl, s0_tool.jsonl) of
the same specializations are reused when they finished within the limit. Resumable."""
import json, os, random, subprocess, time
from concurrent.futures import ProcessPoolExecutor, as_completed
D = os.path.expanduser('~/scratch/adr65/params/s0'); W = os.path.expanduser('~/scratch/wt-gk6')
CLS = D + '/lean/.lake/build/bin/s0cls'; TOOL = W + '/.lake/build/bin/certirisch'; LIM = 20

def spec(r, seed):
    """Text substitution into the entry as written (each parameter name -> (p/q)): nothing is simplified or rewritten
    (v1's sympy substitution pulled constants out of radicals, e.g. (21x/49)^(3/2) -> 21^(3/2)/343 x^(3/2)).
    Draw 1: |p| <= 9, 1 <= q <= 7 (as v1). Draw 2: larger, less special values, 11 <= |p|, q <= 97."""
    import re
    rnd = random.Random(f"{seed}:{r['id']}")
    if seed == 1: val = lambda: (rnd.choice([1, -1]) * rnd.randint(1, 9), rnd.randint(1, 7))
    else: val = lambda: (rnd.choice([1, -1]) * rnd.randint(11, 97), rnd.randint(11, 97))
    sub = {p: val() for p in r['params']}
    t = r['tool']
    for p, (a, b) in sub.items(): t = re.sub(r'(?<![A-Za-z_0-9])' + re.escape(p) + r'(?![A-Za-z_0-9])', f'({a}/{b})', t)
    return t, {p: f'{a}/{b}' for p, (a, b) in sub.items()}

def run(cmd, lim):
    for _ in range(240):
        t0 = time.time()
        p = subprocess.run([W + '/scripts/heavy_run.sh', '--light', W + '/scripts/capped.sh', '16384', '--', 'timeout', str(lim)] + cmd,
                           cwd=W, capture_output=True, text=True)
        if p.returncode != 75 or 'heavy_run' not in (p.stdout + p.stderr): return p, round(time.time() - t0, 2)
        time.sleep(30)
    return p, None

def job(item):
    r, kind = item
    if kind.startswith('cls'):
        s, sub = spec(r, int(kind[-1])); p, w = run([CLS, s], LIM)
        return dict(id=r['id'], kind=kind, input=s, sub=sub, rc=p.returncode, wall=w, out=p.stdout.strip(), lim=LIM)
    p, w = run([TOOL, '--json', '--time-limit', '30', r['tool']], 45)
    try:
        d = json.loads(p.stdout); v = dict(verdict=d.get('verdict'), route=d.get('route'), reason=d.get('reason'))
    except Exception:
        v = dict(verdict=None, raw=p.stdout[-200:])
    return dict(id=r['id'], kind='tool', rc=p.returncode, wall=w, **v)

if __name__ == '__main__':
    rows = {f"{r['file'][:7]}:{r['line']}": r for r in json.load(open(D + '/s0_entries.json')) if r['cls'] == 'param-algebraic'}
    for i, r in rows.items(): r['id'] = i
    S = json.load(open(D + '/s0_sample.json'))
    ids = [i for h in S['sample'] for i in S['sample'][h]]; sub2 = set(S['second_draw_subsample'])
    out = D + '/s0_sample_runs_v2.jsonl'; have = set()
    if os.path.exists(out):
        for l in open(out): x = json.loads(l); have.add((x['id'], x['kind']))
    # reuse earlier runs that fit the limit (classification) or are complete (tool)
    reuse = []
    for fn in ('s0_sample_runs.jsonl', 's0_tool.jsonl'):
        if os.path.exists(D + '/' + fn):
            for l in open(D + '/' + fn):
                x = json.loads(l)
                if x['id'] not in rows or (x['id'], x['kind']) in have: continue
                if x['kind'].startswith('cls'): continue   # v2: classification re-run with text substitution
                elif x['id'] in set(ids) and x.get('verdict') is not None:
                    x['reused'] = True; reuse.append(x); have.add((x['id'], x['kind']))
    jobs = []
    for i in ids:
        r = rows[i]
        if r['radicals']:
            if (i, 'cls1') not in have: jobs.append((r, 'cls1'))
            if (i, 'cls2') not in have: jobs.append((r, 'cls2'))   # v2: the second draw on the full sample
        if (i, 'tool') not in have: jobs.append((r, 'tool'))
    print(len(ids), 'sampled;', len(reuse), 'reused;', len(jobs), 'jobs', flush=True)
    with open(out, 'a') as f, ProcessPoolExecutor(4) as ex:
        for x in reuse: f.write(json.dumps(x) + '\n')
        f.flush()
        for fu in as_completed([ex.submit(job, j) for j in jobs]):
            f.write(json.dumps(fu.result()) + '\n'); f.flush()
    print('done', flush=True)
