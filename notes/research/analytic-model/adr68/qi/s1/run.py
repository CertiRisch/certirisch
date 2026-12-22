#!/usr/bin/env python3
"""S1 runner (measure only; light mode: one process at a time under heavy_run.sh --light, 290 s, 8 GB): the 76 mixed
entries (tool syntax) and S0's 16 extra inputs, through the tool's parser, Lean's lowerQ and the draft's runQ."""
import json, subprocess, time, os
D = os.path.dirname(os.path.abspath(__file__))
HR = os.path.expanduser('~/scratch/wt-qi/scripts/heavy_run.sh')
ent = json.load(open(os.path.expanduser('~/scratch/adr68/m4b/entries.json')))
s0 = {r['id']: r for r in json.load(open(os.path.expanduser('~/scratch/qi/s0/results.json')))}
items = [(r['id'], r['tool']) for r in ent] + [(i, r['tool']) for i, r in s0.items() if i.startswith('x:')]
out = []
for i, tool in items:
    t = time.time()
    try:
        p = subprocess.run([HR, '--light', 'systemd-run', '--user', '--scope', '-q', '-p', 'MemoryMax=8G',
                            '-p', 'MemorySwapMax=0', 'timeout', '290', f'{D}/.lake/build/bin/qis1', i, tool],
                           capture_output=True, text=True, timeout=330)
        lines = [l for l in p.stdout.splitlines() if l.startswith('{')]
        res = json.loads(lines[-1]) if lines else dict(err=(p.stderr or 'no output')[-200:], rc=p.returncode)
    except subprocess.TimeoutExpired:
        res = dict(err='timeout 300 s')
    res['wall_s'] = round(time.time() - t, 2)
    s0r = s0.get(i, {})
    res['s0'] = s0r.get('run') or s0r.get('report') or s0r.get('build') or s0r.get('err')
    out.append(dict(tool=tool, **res))
    print(json.dumps(out[-1]), flush=True)
    json.dump(out, open(f'{D}/results.json', 'w'), indent=0)
