#!/usr/bin/env python3
"""Q3a measurement runner (measure only, correctness run, no lock): every input of the given files through q3m, one
process each, 60 s and 8 GB per input, 4 at a time at nice 19. usage: run.py OUT.jsonl FILE..."""
import json, subprocess, sys, os, concurrent.futures as cf
D = os.path.dirname(os.path.abspath(__file__))
out, files = sys.argv[1], sys.argv[2:]
items = []
for f in files:
    for l in open(f):
        l = l.strip()
        if l and not l.startswith('#'): items.append((os.path.basename(f), l))
items = list(dict.fromkeys(items))
def one(it):
    src, s = it
    try:
        p = subprocess.run(['nice', '-n', '19', 'systemd-run', '--user', '--scope', '-q', '-p', 'MemoryMax=8G',
                            '-p', 'MemorySwapMax=0', 'timeout', '60', f'{D}/.lake/build/bin/q3m', s],
                           capture_output=True, text=True, timeout=90)
        ls = [x for x in p.stdout.splitlines() if x.startswith('{')]
        r = json.loads(ls[-1]) if ls else {'input': s, 'class': 'timeout' if p.returncode == 124 else f'rc{p.returncode}'}
    except subprocess.TimeoutExpired:
        r = {'input': s, 'class': 'timeout'}
    r['file'] = src
    return r
with open(out, 'w') as fo, cf.ThreadPoolExecutor(4) as ex:
    for r in ex.map(one, items):
        fo.write(json.dumps(r) + '\n'); fo.flush()
