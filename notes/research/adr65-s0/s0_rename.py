"""ADR 0065 §28.56 S0 (the lead, 2026-12-23): Rubi's coefficient names `e` and `i` clash with the tool's reserved
constants (Euler's number, the imaginary unit). In every sampled entry that uses `e` or `i` as a parameter, rename it
to the first letter of RENAME_TO not used in that entry (whole-token text substitution), then rerun the tool (light
jobs, separate processes, results as they complete). Records the map per entry (rule 14: old text, new text, why)."""
import json, os, re, subprocess, time
from concurrent.futures import ProcessPoolExecutor, as_completed
D = os.path.expanduser('~/scratch/adr65/params/s0'); W = os.path.expanduser('~/scratch/wt-gk6')
TOOL = W + '/.lake/build/bin/certirisch'; RENAME_TO = ['k', 'q', 'r', 's', 'u', 'v', 'w', 'z']
def rename(r):
    used = set(r['params']) | {'x'}; m = {}
    for old in ('e', 'i'):
        if old in r['params']:
            new = next(c for c in RENAME_TO if c not in used and c not in m.values()); m[old] = new; used.add(new)
    t = r['tool']
    for old, new in m.items(): t = re.sub(r'(?<![A-Za-z_0-9])' + old + r'(?![A-Za-z_0-9])', new, t)
    return t, m
def run(item):
    i, t = item
    for _ in range(240):
        p = subprocess.run([W + '/scripts/heavy_run.sh', '--light', W + '/scripts/capped.sh', '16384', '--', 'timeout', '45',
                            TOOL, '--json', '--time-limit', '30', t], cwd=W, capture_output=True, text=True)
        if p.returncode != 75 or 'heavy_run' not in (p.stdout + p.stderr): break
        time.sleep(30)
    try:
        d = json.loads(p.stdout); v = dict(verdict=d.get('verdict'), route=d.get('route'), reason=d.get('reason'))
    except Exception:
        v = dict(verdict=None, raw=p.stdout[-200:])
    return dict(id=i, kind='tool-renamed', input=t, rc=p.returncode, **v)
if __name__ == '__main__':
    rows = {f"{r['file'][:7]}:{r['line']}": r for r in json.load(open(D + '/s0_entries.json')) if r['cls'] == 'param-algebraic'}
    S = json.load(open(D + '/s0_sample.json')); ids = [i for h in S['sample'] for i in S['sample'][h]]
    todo = []; recs = []
    for i in ids:
        r = rows[i]
        if 'e' in r['params'] or 'i' in r['params']:
            t, m = rename(r); todo.append((i, t)); recs.append(dict(id=i, old=r['tool'], new=t, map=m))
    json.dump(recs, open(D + '/s0_renamed_e_i.json', 'w'), indent=0)
    out = D + '/s0_renamed_runs.jsonl'; done = set()
    if os.path.exists(out):
        for l in open(out): done.add(json.loads(l)['id'])
    todo = [x for x in todo if x[0] not in done]
    print(len(recs), 'sampled entries renamed;', len(todo), 'to run', flush=True)
    with open(out, 'a') as f, ProcessPoolExecutor(4) as ex:
        for fu in as_completed([ex.submit(run, x) for x in todo]): f.write(json.dumps(fu.result()) + '\n'); f.flush()
    print('done', flush=True)
