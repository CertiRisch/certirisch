"""Group A provenance tallies (read-only). Usage: python3 -I tally.py REPO_ROOT

Counting rule: every row of a results file is one entry. The provenance class of an entry is the
class of the producer path that supplied its witnesses (see the report); where a file records the
path per entry (route tag, G0-F factor path), the tally is per entry, otherwise per producer.
Answer kinds are taken from the file's own answer field, normalised as printed below.
"""
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(sys.argv[1])
C = ROOT / "corpus"


def load(n):
    return json.loads((C / n).read_text())


def show(title, cnt):
    print(f"\n## {title}  (total {sum(cnt.values())})")
    for k, v in sorted(cnt.items(), key=lambda kv: (str(kv[0]))):
        print(f"  {k}: {v}")


# ---- ADR 0026 const (CONST_RESULTS.md table + const_compiled.json)
md = (C / "CONST_RESULTS.md").read_text().splitlines()
rows = [ln for ln in md if ln.startswith("| R-")]
interp = {}
for ln in rows:
    cells = [c.strip() for c in ln.strip("|").split("|")]
    if len(cells) == 6:
        interp[cells[0]] = cells[4]
comp = {r["id"]: r["answer"] for r in load("const_compiled.json")}


def kind(a):
    a = a.replace("**", "")
    for k in ("integral", "refused", "undetermined", "error"):
        if a.startswith(k):
            return k
    return "other:" + a[:30]


cnt = Counter()
for i, a in interp.items():
    k = kind(a)
    if k == "undetermined" and i in comp:
        k = kind(comp[i]) + " (compiled run)"
    cnt[("hint-assisted: G = Rubi antiderivative", k)] += 1
show("CONST_RESULTS.md (const_frontend.py; interpreted table, compiled run where interpreted timed out)", cnt)
ents = load("const_entries.json")
print("  const_entries.json: entries", len(ents), "; entries whose G field is non-empty:",
      sum(1 for e in ents if e.get("G")), "; with rubi_antiderivative:",
      sum(1 for e in ents if e.get("rubi_antiderivative")))

# ---- ADR 0039 M5 constcorpus (risch on explog.json towers)
d = load("constcorpus_results.json")
cnt = Counter()
for r in d["rows"]:
    for w in ("risch", "k0", "k0pert"):
        cnt[(r["route"], w, r[w]["status"], r[w]["outcome"])] += 1
show("constcorpus_results.json (run_constcorpus.py; risch/k0/k0pert on the P10 entries) [hint-free]", cnt)

# ---- trig (ADR 0018 S4)
d = load("trig_results.json")
cnt = Counter()
for r in d["entries"]:
    src = "hand G (-csc x)" if r["id"] == "R-log-354" else "G = Rubi antiderivative"
    cnt[("hint-assisted: " + src, r.get("status"), (r.get("answer") or "")[:20])] += 1
show("trig_results.json (run_trig_corpus.py + trig_frontend.py)", cnt)

# ---- trig2
d = load("trig2_results.json")
cnt = Counter()
for r in d["entries"]:
    cnt[("hint-assisted: G = Rubi antiderivative", r.get("status"), r.get("answer"))] += 1
show("trig2_results.json (run_trig_corpus2.py)", cnt)

# ---- trig bq
d = load("trig_bq_results.json")
cnt = Counter()
for r in d["entries"]:
    ran = "Lean run" if r.get("answer") or r.get("status") not in (None, "producerRefused") else "no Lean run"
    cnt[("hint-assisted: G and d from Rubi antiderivative", r.get("status"), r.get("answer"),
         "refusal" if r.get("refusal") else "")] += 1
show("trig_bq_results.json (run_trig_corpus_bq.py)", cnt)

# ---- trig26
d = load("trig26_results.json")
cnt = Counter()
for r in d["entries"]:
    route = r.get("kind", "").split(":")[0]
    cnt[("hint-free witnesses (empty producers)", r.get("status"), r.get("verdict"), route)] += 1
show("trig26_results.json (run_trig26.py)", cnt)


# ---- routed trig / norm / route
def verdict(tag):
    if not tag:
        return None
    last = tag.split()[-1]
    return {"integral": "integral", "notElementary": "notElementary", "integralLog": "integral",
            "notElementaryLog": "notElementary", "integralLogK": "integral"}.get(last, "no verdict")


def route_of(tag):
    if not tag:
        return "-"
    # the tag's words are wrappers (`base`, `norm`), then the entry point, then its answer
    # (`hypB stage2a integral` keeps `hypB`); the entry point is the word before the answer
    w = [x for x in tag.split() if x != "stage2a"]
    return " ".join(w[:-1]) if len(w) > 1 else w[0]


for name, title in (("route_trig_results.json", "run_trig_route_corpus.py (routeTrig)"),
                    ("route_norm_results.json", "run_norm_route_corpus.py (routeTrig3)")):
    d = load(name)
    cnt = Counter()
    for r in d["rows"]:
        tag = (r.get("routed") or {}).get("routed", "")
        cnt[("hint-free", route_of(tag), verdict(tag) or tag or "not run", "rubi:" + r["answer"])] += 1
    show(f"{name} ({title}) [route, verdict, Rubi label]", cnt)

d = load("route_results.json")
cnt = Counter()
for r in d:
    tag = (r.get("routed") or {}).get("routed") if isinstance(r.get("routed"), dict) else None
    if tag:
        cnt[("hint-free", r["group"], "routed:" + route_of(tag), verdict(tag) or tag)] += 1
    else:
        cnt[("hint-free", r["group"], "not routed (integrateExpr)", r.get("outcome"))] += 1
show("route_results.json (run_route_corpus.py) [group, path, answer]", cnt)

d = load("route4_results.json")
cnt = Counter()
for r in d["rows"]:
    m = re.search(r"v4 (\S+) (\S+)", r["want"])
    cnt[("hint-free", "recorded producers file" if r["file"] else "empty producers (sugar)",
         m.group(2) if m else "?", m.group(1) if m else r["want"])] += 1
show("route4_results.json (run_route4_corpus.py) [producers, routeExpr4 constructor, verdict]", cnt)

d = load("route5_results.json")
cnt = Counter()
for r in d["rows"]:
    cnt[("hint-free (G0-F producer; phis from integrand front end)" if r.get("cert") else "no certificate",
         "phis non-empty" if r.get("phis") else "phis empty",
         r.get("want") or ("over the time limit" if r.get("over_limit") else None))] += 1
show("route5_results.json (run_route5_corpus.py) [cert, phis, routeExpr5 answer]", cnt)

# ---- g0f
d = load("g0f_results.json")
cnt = Counter()
for r in d["entries"]:
    paths = "".join(sorted({p for _, p in r.get("factors") or []})) or "-"
    cnt[("hint-free", r["status"], r.get("answer"), "path " + paths)] += 1
show("g0f_results.json (run_g0fcorpus.py) [status, answer, factor path: A binomial, D linear in x, E substitution phi]", cnt)
ents = {e["line"]: e for e in load("g0f_entries.json")}
cnt = Counter()
for r in d["entries"]:
    paths = "".join(sorted({p for _, p in r.get("factors") or []})) or "-"
    cnt[(paths, "phis non-empty" if ents[r["line"]]["phis"] else "phis empty")] += 1
show("g0f: factor path x whether the entry carries phis", cnt)
