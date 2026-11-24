"""S2b reach, R2 (scratch): integrateP buildS over FQ k (speccorpus paramff, compiled, no lock)."""
import json, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path('/home/claude/scratch/wt-tb')
sys.path.insert(0, str(ROOT / 'scripts'))
import proclimit
EXE = ROOT / '.lake/build/bin/speccorpus'
ENT = Path(sys.argv[4])
secs = int(sys.argv[1]); par = int(sys.argv[2])
proclimit.gate_lock("tower-builder R-T prototype", take=False)
import threading
LOCK = threading.Lock()
LOG = open('/home/claude/scratch/tb-scope/rt/p_' + sys.argv[3] + '_' + sys.argv[5] + '.jsonl', 'a')
todo = [e for e in json.loads(ENT.read_text()) if 'e' in e]
def one(e):
    r = proclimit.run_limited_rusage([str(EXE), str(ENT), e['id'], sys.argv[3]], secs, rss_mb=6144, cwd=ROOT)
    out = r[4] or ''
    line = next((ln for ln in out.splitlines() if ln.startswith('{')), None)
    js = json.loads(line) if line else None
    rec = {"id": e['id'], "k": e['k'], "rubi_elementary": e['rubi_elementary'], "status": r[0],
            "rc": r[3], "secs": round(r[1], 1), "peak_rss_mb": round(r[2]),
            "answer": js, "err": (r[5] or '')[-300:] if not js else None}
    with LOCK:
        LOG.write(json.dumps(rec) + '\n'); LOG.flush()
    return rec
with ThreadPoolExecutor(par) as ex:
    res = list(ex.map(one, todo))
json.dump(res, open('/home/claude/scratch/tb-scope/rt/p_results_' + sys.argv[3] + '_' + sys.argv[5] + '.json', 'w'), indent=0)
import collections
print(collections.Counter((r['answer'] or {}).get('status', r['status']) for r in res).most_common(20))
