"""ADR 0063 step 4.0: each entry alone, compiled; 300 s, 8 GB cap; 4 at a time (heavy_run --light)."""
import json, subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
D = Path('/home/claude/scratch/adr63/step4/m40')
E = Path('/home/claude/scratch/adr63/step0')
B = '/home/claude/scratch/fqperf/bench5/.lake/build/bin/p37'
HR = '/home/claude/scratch/wt-adr63/scripts/heavy_run.sh'; CAP = '/home/claude/scratch/wt-adr63/scripts/capped.sh'
rows = json.load(open(E / 'entries.json')) + [{'id': i, 'k': None} for i in ['I1-log2','I2-xlog3','I3-e','I4-log2log3','I5-eex+c','I6-l2-c','I7-root','I8-root0','W1-halflogx-ex','W2-halfloglog','W3-sf-halflog']]
outf = D / 'results.jsonl'
done = set()
if outf.exists():
    done = {json.loads(l)['id'] for l in outf.read_text().splitlines() if l.strip()}
def one(r):
    p = subprocess.run([HR, '--light', 'timeout', '300', CAP, '8192', '--', B, r['id']],
                       capture_output=True, text=True)
    rec = {'id': r['id'], 'k': r['k'], 'rc': p.returncode, 'expected': r.get('expected'),
           'out': p.stdout[-2000:], 'err': p.stderr[-1500:]}
    for ln in p.stdout.splitlines():
        a = ln.split('\t')
        if a[0] == 'RAW': rec['sfIn'], rec['raw'], rec['raw_ms'] = a[2], a[3], int(a[4])
        if a[0] == 'NWB': rec['nwb'], rec['nwb_ms'] = a[2], int(a[3])
    return rec
todo = [r for r in rows if r['id'] not in done]
print(f'{len(done)} done, {len(todo)} to run', flush=True)
with ThreadPoolExecutor(4) as ex, open(outf, 'a') as f:
    for i, rec in enumerate(ex.map(one, todo)):
        f.write(json.dumps(rec) + '\n'); f.flush()
        if i % 50 == 0: print(i, rec['id'], rec['rc'], rec.get('raw'), flush=True)
print('finished', flush=True)
