"""ADR 0044 reach (scratch): the compiled front end on the parametric entries. No lock (correctness)."""
import json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
W = Path.home() / "scratch" / "wt-ffreach"
sys.path.insert(0, str(W / "scripts"))
import proclimit
secs, par, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
ids = sys.argv[4:]
d = json.load(open(W / "corpus/param_entries.json"))
todo = [r for r in d if "e" in r and (not ids or r["id"] in ids)]
def one(r):
    st, s, mb, rc, o, err, cpu = proclimit.run_limited_rusage(
        [str(W / ".lake/build/bin/speccorpus"), "corpus/param_entries.json", r["id"], "paramff"], secs, rss_mb=6144, cwd=W)
    line = next((l for l in o.splitlines() if l.startswith("{")), None)
    return {"id": r["id"], "k": r["k"], "rubi_elementary": r["rubi_elementary"], "status": st, "rc": rc,
            "secs": round(s, 1), "mb": round(mb), "answer": json.loads(line)["answer"] if line else None,
            "err": err[-200:] if rc not in (0, None) else ""}
with ThreadPoolExecutor(par) as ex, open(out, "w") as fh:
    for res in ex.map(one, todo):
        fh.write(json.dumps(res) + "\n"); fh.flush()
print("done", len(todo))
