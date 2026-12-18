"""ADR 0070 §14.6 check (the lead, 2026-12-18): the textbook radical row T-q01..T-q14 through the routes.
For each input: the producers that apply to its problem (route_producers, untrusted), then a generated Lean file
(run_route_corpus.lean_file2) evaluates routeExpr2 pr pr2 e with their offers, checked by the signed-off checks.
Records which producer gave an offer and the routed answer (ROUTED tag), so the route class is measured, not guessed."""
import json, sys, subprocess, re, time
from pathlib import Path
W = Path.home() / "scratch/wt-adr70-u6"
sys.path.insert(0, str(W / "scripts"))
import route_producers as RP
import run_route_corpus as RC
OUT = Path.home() / "scratch/adr70/u6/rowq"
rows = []
for line in (OUT / "problems.jsonl").read_text().splitlines():
    if not line.startswith("{"): continue
    p = json.loads(line)
    got, why = {}, []
    xy, xyk = p.get("xy"), p.get("xyk")
    def tryp(name, f, arg):
        try:
            v = f(arg)
            if v: got[name] = v
        except Exception as ex:
            why.append(f"{name}: {type(ex).__name__}: {str(ex)[:100]}")
    if xy:
        if xy["kind"][0] == "g0":
            tryp("g0", RP.produce_g0, xy)
            if "g0" not in got: tryp("g0k", RP.produce_g0k, xy)
            if "g0" not in got and "g0k" not in got: tryp("hyp", RP.produce_hyp, xy)
        else:
            tryp("sub", RP.produce_sub, xy)
    elif xyk:
        tryp("sq", RP.produce_sq, xyk)
    src = RC.lean_file2(p["expr_lean"], None, g0=got.get("g0"), sub=got.get("sub"), hyp=got.get("hyp"),
                        g0k=got.get("g0k"), sq=got.get("sq"))
    f = OUT / f"{p['id'].replace('-', '_')}.lean"
    f.write_text(src)
    t = time.time()
    r = subprocess.run(["scripts/capped.sh", "8192", "--", "lake", "env", "lean", str(f)], cwd=W,
                       capture_output=True, text=True, timeout=900)
    routed = next((l[7:] for l in r.stdout.splitlines() if l.startswith("ROUTED ")), None)
    rows.append({"id": p["id"], "kind": (xy or {}).get("kind") if xy else ("xyk" if xyk else None),
                 "offers": sorted(got), "routed": routed, "secs": round(time.time() - t, 1),
                 "why": why, "err": None if routed else (r.stdout + r.stderr)[-400:]})
    print(json.dumps(rows[-1]), flush=True)
(OUT / "results.json").write_text(json.dumps(rows, indent=1))
