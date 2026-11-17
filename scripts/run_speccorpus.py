"""ADR 0036 M5: the specification path against `risch` on the exp/log corpus (correctness mode).

Usage (after `lake build speccorpus`):
    python3 scripts/run_speccorpus.py [--secs S] [--jobs J] [--only ID,...] [--selftest]

For each entry of corpus/explog.json, three processes of the compiled runner
`.lake/build/bin/speccorpus corpus/explog.json ID WHICH` (Scripts/SpecCorpus.lean), WHICH in
`risch`, `spec` (the computable copy of `specAnswer p11bLevel`, equal to it by `rfl`) and `pert`
(the perturbed implementation, the negative control), each under `nice -n 19`, a per-entry time
limit (`--secs`, default 300 s) and a 6144 MB memory cap (scripts/proclimit.py), with its exact
peak RSS from `/usr/bin/time -f %M`. **No gate lock** (CLAUDE.md rule 12: a correctness run; the
times are information, not timing measurements).

It records, per entry: the `runUW` route (P10 log tower, P11a, P11b), the three outcomes, whether
each `integral` certificate passes `checkTowerIntegral`, and each process's wall time (the runner's
own in-process milliseconds too) and peak RSS. It reports agreement of `spec` with `risch` per
route, the spec's `unknown` count, certificate re-checks, timeouts (a timeout is not agreement),
and the entries whose verdict the perturbation changed. Results: corpus/speccorpus_results.json and
corpus/SPECCORPUS.md. Exit 0 iff spec agrees with risch on every entry, never answers `unknown`,
every certificate re-checks, no entry timed out, and the perturbation changed at least one verdict.

`--selftest` checks the summary logic on synthetic rows (negative controls: a disagreement, a spec
`unknown`, a failing certificate, a timeout and a perturbation that changes nothing must each make
the run fail; an honest table must pass).
"""

import argparse
import json
import os
import statistics
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proclimit  # noqa: E402

EXE = ROOT / ".lake" / "build" / "bin" / "speccorpus"
CORPUS = ROOT / "corpus" / "explog.json"
OUT_JSON = ROOT / "corpus" / "speccorpus_results.json"
OUT_MD = ROOT / "corpus" / "SPECCORPUS.md"
RSS_MB = 6144
WHICH = ("risch", "spec", "pert")


def run_one(eid, which, secs):
    cmd = ["nice", "-n", "19", "/usr/bin/time", "-f", "MAXRSS_KB %M", str(EXE), str(CORPUS), eid,
           which]
    st, t, rss, rc, out, err = proclimit.run_limited(cmd, secs, RSS_MB, cwd=ROOT)
    kb = [ln for ln in err.splitlines() if ln.startswith("MAXRSS_KB ")]
    peak = int(kb[-1].split()[1]) / 1024 if kb else rss
    base = {"wall_s": round(t, 3), "rss_mb": round(peak, 1)}
    if st != "ok":
        return {"status": st, **base}
    lines = [ln for ln in out.strip().splitlines() if ln.startswith("{")]
    if rc != 0 or not lines:
        return {"status": "runnerError", "detail": err.strip()[-300:], **base}
    return {"status": "ok", **json.loads(lines[-1]), **base}


def run_entry(eid, secs):
    row = {"id": eid}
    for w in WHICH:
        r = run_one(eid, w, secs)
        row["route"] = r.get("route", row.get("route"))
        row[w] = {"status": r["status"], "outcome": r.get(w), "cert": r.get(w + "_cert"),
                  "ms": r.get(w + "_ms"), "wall_s": r["wall_s"], "rss_mb": r["rss_mb"]}
    return row


def summarize(rows):
    """Return (ok, summary dict, problems list)."""
    probs, routes = [], {}
    changed = []
    for r in rows:
        rt = r.get("route") or "?"
        d = routes.setdefault(rt, {"n": 0, "agree": 0, "integral": 0, "notElementary": 0})
        d["n"] += 1
        rs, sp, pe = r["risch"], r["spec"], r["pert"]
        for w in WHICH:
            if r[w]["status"] != "ok":
                probs.append(f"{r['id']}: {w} {r[w]['status']}")
        if rs["status"] == "ok" and sp["status"] == "ok":
            if rs["outcome"] == sp["outcome"]:
                d["agree"] += 1
                if rs["outcome"] in ("integral", "notElementary"):
                    d[rs["outcome"]] += 1
            else:
                probs.append(f"{r['id']}: spec {sp['outcome']} != risch {rs['outcome']}")
        if sp["outcome"] == "unknown":
            probs.append(f"{r['id']}: spec answered unknown")
        for w in ("risch", "spec"):
            if r[w]["outcome"] == "integral" and r[w]["cert"] is not True:
                probs.append(f"{r['id']}: {w} certificate fails checkTowerIntegral")
        if pe["status"] == "ok" and sp["status"] == "ok" and pe["outcome"] != sp["outcome"]:
            changed.append(r["id"])
    if not changed:
        probs.append("the perturbation changed no verdict (the comparison could not fail)")
    certs = sum(1 for r in rows for w in ("risch", "spec") if r[w]["outcome"] == "integral")
    return (not probs), {"routes": routes, "changed": changed, "certs": certs}, probs


def stats(rows, w, key):
    out = {}
    for rt in sorted({r.get("route") or "?" for r in rows}):
        v = [r[w][key] for r in rows if r.get("route") == rt and r[w].get(key) is not None
             and r[w]["status"] == "ok"]
        if v:
            out[rt] = (round(statistics.median(v), 3), round(max(v), 3))
    return out


def selftest():
    def row(eid, rt, rs, sp, pe, cert=True, st="ok"):
        mk = lambda o: {"status": st if o == sp else "ok", "outcome": o,
                        "cert": cert if o == "integral" else None, "ms": 1.0, "wall_s": 0.1,
                        "rss_mb": 80.0}
        return {"id": eid, "route": rt, "risch": mk(rs), "spec": mk(sp), "pert": mk(pe)}
    honest = [row("a", "P10", "integral", "integral", "integral"),
              row("b", "P11a", "integral", "integral", "notElementary")]
    bad = {
        "disagreement": honest + [row("c", "P11b", "integral", "notElementary", "notElementary")],
        "spec unknown": honest + [row("c", "P11b", "unknown", "unknown", "unknown")],
        "failing certificate": [honest[0], row("b", "P11a", "integral", "integral",
                                               "notElementary", cert=False)],
        "timeout": honest + [row("c", "P11b", "notElementary", "notElementary", "notElementary",
                                 st="timeout")],
        "perturbation changes nothing": [honest[0]],
    }
    fails = []
    if not summarize(honest)[0]:
        fails.append("honest table rejected")
    for name, rows in bad.items():
        if summarize(rows)[0]:
            fails.append(f"negative control '{name}' accepted")
    print("selftest:", "passed (1 honest, %d negative controls)" % len(bad) if not fails
          else "FAILED: " + "; ".join(fails))
    return 0 if not fails else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--secs", type=float, default=300.0)
    ap.add_argument("--jobs", type=int, default=0)
    ap.add_argument("--only", default="")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    entries = json.loads(CORPUS.read_text())
    ids = [e["id"] for e in entries]
    if a.only:
        want = set(a.only.split(","))
        ids = [i for i in ids if i in want]
    # memory-aware job count: the per-process cap, against half of MemTotal (relative, rule 8)
    jobs = a.jobs or max(1, min(os.cpu_count() // 2, int(proclimit.total_mb() / 2 // RSS_MB)))
    with ThreadPoolExecutor(jobs) as ex:
        rows = list(ex.map(lambda i: run_entry(i, a.secs), ids))
    ok, summ, probs = summarize(rows)
    OUT_JSON.write_text(json.dumps({"secs": a.secs, "jobs": jobs, "rows": rows}, indent=1) + "\n")
    lines = [f"# ADR 0036 M5: specification path vs risch ({len(rows)} entries, "
             f"per-entry limit {a.secs:g} s, {jobs} jobs, no lock; times are information only)", "",
             "| route | entries | spec = risch | integral | notElementary |", "|---|---|---|---|---|"]
    for rt, d in sorted(summ["routes"].items()):
        lines.append(f"| {rt} | {d['n']} | {d['agree']} | {d['integral']} | {d['notElementary']} |")
    lines += ["", "| route | risch ms (median, max) | spec ms (median, max) | risch peak RSS MB "
              "(median, max) | spec peak RSS MB (median, max) |", "|---|---|---|---|---|"]
    rm, sm = stats(rows, "risch", "ms"), stats(rows, "spec", "ms")
    rr, sr = stats(rows, "risch", "rss_mb"), stats(rows, "spec", "rss_mb")
    for rt in sorted(set(rm) | set(sm)):
        lines.append(f"| {rt} | {rm.get(rt)} | {sm.get(rt)} | {rr.get(rt)} | {sr.get(rt)} |")
    lines += ["", f"integral certificates re-checked: {summ['certs']}",
              f"perturbation changed {len(summ['changed'])} verdicts: {', '.join(summ['changed'])}",
              f"problems: {len(probs)}"] + [f"- {p}" for p in probs]
    OUT_MD.write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
