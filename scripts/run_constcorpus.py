"""ADR 0039 M5: the run over K0 = Q against `risch` on P10's log-tower corpus entries.

Usage (after `lake build speccorpus`):
    python3 scripts/run_constcorpus.py [--secs S] [--jobs J] [--only ID,...]   # correctness
    flock ~/scratch/ci-local/lock timeout 1800 python3 scripts/run_constcorpus.py --time [--reps R]
    python3 scripts/run_constcorpus.py --selftest

The entries are P10's (the `runUW` route `P10`, log towers), read from ADR 0036 M5's recorded routes
(corpus/speccorpus_results.json): 57 entries. Each is run through the compiled runner
`.lake/build/bin/speccorpus corpus/explog.json ID WHICH` (Scripts/SpecCorpus.lean), WHICH in
`risch` (today's), `k0` (`rischK0 RunParamsK.ofQ checkQ`, the run over K0 at K0 = Q; the runner also
compares it with `(risch T f).toK`, verdict and certificate: S10c) and `k0pert` (every log stage
answering `no`: the negative control).

**Correctness mode** (default; CLAUDE.md rule 12: no gate lock, `nice -n 19`, a per-entry limit
`--secs`, default 300 s, and a 6144 MB cap per process via scripts/proclimit.py, peak RSS from
`/usr/bin/time -f %M`). Exit 0 iff on every entry `k0` gives `risch`'s verdict, the runner's
verdict-and-certificate comparison holds, every `integral` certificate re-checks (`risch`'s by
`checkTowerIntegral`, `k0`'s by `checkTowerIntegralK`), nothing times out, and the perturbation
changes at least one verdict. Results: corpus/constcorpus_results.json, corpus/CONSTCORPUS.md.

**Timing mode** (`--time`; a timing measurement, so run it under the gate lock with a time limit
inside the flock, as above): one process at a time, `risch` and `k0` alternated `--reps` times
(default 3) per entry; the runner's in-process milliseconds, the median per entry and path. Trigger 5
(ADR 0039 §6): the Q instance is more than 10% slower on the corpus, i.e. the sum over entries of
`k0`'s medians exceeds 1.10 x `risch`'s. Exit 0 iff it does not. Results:
corpus/constcorpus_timing.json, appended to corpus/CONSTCORPUS.md.

`--selftest` checks both summaries on synthetic rows: an honest table passes; a disagreement, a
failed certificate comparison, a failing certificate, a timeout, a perturbation that changes
nothing, and a timing table 11% slower must each fail.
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
ROUTES = ROOT / "corpus" / "speccorpus_results.json"
OUT_JSON = ROOT / "corpus" / "constcorpus_results.json"
OUT_TIME = ROOT / "corpus" / "constcorpus_timing.json"
OUT_MD = ROOT / "corpus" / "CONSTCORPUS.md"
RSS_MB = 6144
WHICH = ("risch", "k0", "k0pert")
THRESHOLD = 1.10


def p10_ids():
    rows = json.loads(ROUTES.read_text())["rows"]
    return [r["id"] for r in rows if r.get("route") == "P10"]


def run_one(eid, which, secs, nice=True):
    cmd = (["nice", "-n", "19"] if nice else []) + [
        "/usr/bin/time", "-f", "MAXRSS_KB %M", str(EXE), str(CORPUS), eid, which]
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
        if w == "k0":
            row[w]["same"] = r.get("k0_same")
    return row


def summarize(rows):
    """Correctness: (ok, summary, problems)."""
    probs, changed = [], []
    agree = integral = notelem = 0
    for r in rows:
        for w in WHICH:
            if r[w]["status"] != "ok":
                probs.append(f"{r['id']}: {w} {r[w]['status']}")
        rs, k0, pe = r["risch"], r["k0"], r["k0pert"]
        if rs["status"] == "ok" and k0["status"] == "ok":
            if rs["outcome"] != k0["outcome"]:
                probs.append(f"{r['id']}: k0 {k0['outcome']} != risch {rs['outcome']}")
            elif k0.get("same") is not True:
                probs.append(f"{r['id']}: k0's certificate differs from risch's (toK)")
            else:
                agree += 1
                integral += rs["outcome"] == "integral"
                notelem += rs["outcome"] == "notElementary"
        for w in ("risch", "k0"):
            if r[w]["outcome"] == "integral" and r[w]["cert"] is not True:
                probs.append(f"{r['id']}: {w} certificate fails its check")
        if pe["status"] == "ok" and k0["status"] == "ok" and pe["outcome"] != k0["outcome"]:
            changed.append(r["id"])
    if not changed:
        probs.append("the perturbation changed no verdict (the comparison could not fail)")
    certs = sum(1 for r in rows for w in ("risch", "k0") if r[w]["outcome"] == "integral")
    return (not probs), {"n": len(rows), "agree": agree, "integral": integral,
                         "notElementary": notelem, "certs": certs, "changed": changed}, probs


def time_entries(ids, reps, secs):
    rows = []
    for eid in ids:
        ms = {"risch": [], "k0": []}
        status = "ok"
        for _ in range(reps):
            for w in ("risch", "k0"):
                r = run_one(eid, w, secs, nice=False)
                if r["status"] != "ok" or r.get(w + "_ms") is None:
                    status = f"{w} {r['status']}"
                else:
                    ms[w].append(r[w + "_ms"])
        rows.append({"id": eid, "status": status,
                     "risch_ms": statistics.median(ms["risch"]) if ms["risch"] else None,
                     "k0_ms": statistics.median(ms["k0"]) if ms["k0"] else None,
                     "risch_all": ms["risch"], "k0_all": ms["k0"]})
    return rows


def summarize_time(rows):
    probs = [f"{r['id']}: {r['status']}" for r in rows if r["status"] != "ok"]
    ok_rows = [r for r in rows if r["status"] == "ok"]
    s_r = sum(r["risch_ms"] for r in ok_rows)
    s_k = sum(r["k0_ms"] for r in ok_rows)
    ratio = s_k / s_r if s_r else float("inf")
    if ratio > THRESHOLD:
        probs.append(f"trigger 5: k0 is {100 * (ratio - 1):.1f}% slower than risch (> 10%)")
    return (not probs), {"risch_ms_sum": round(s_r, 3), "k0_ms_sum": round(s_k, 3),
                         "ratio": round(ratio, 4)}, probs


def selftest():
    def row(eid, rs, k0, pe, cert=True, same=True, st="ok"):
        mk = lambda o, w: {"status": st if w == "k0" else "ok", "outcome": o,
                           "cert": cert if o == "integral" else None, "ms": 1.0, "wall_s": 0.1,
                           "rss_mb": 80.0, **({"same": same} if w == "k0" else {})}
        return {"id": eid, "route": "P10", "risch": mk(rs, "risch"), "k0": mk(k0, "k0"),
                "k0pert": mk(pe, "k0pert")}
    honest = [row("a", "integral", "integral", "notElementary"),
              row("b", "notElementary", "notElementary", "notElementary")]
    bad = {
        "disagreement": honest + [row("c", "integral", "notElementary", "notElementary")],
        "certificate differs": honest + [row("c", "integral", "integral", "notElementary",
                                             same=False)],
        "failing certificate": honest + [row("c", "integral", "integral", "notElementary",
                                             cert=False)],
        "timeout": honest + [row("c", "integral", "integral", "notElementary", st="timeout")],
        "perturbation changes nothing": [honest[1]],
    }
    fails = []
    if not summarize(honest)[0]:
        fails.append("honest table rejected")
    for name, rows in bad.items():
        if summarize(rows)[0]:
            fails.append(f"negative control '{name}' accepted")
    t_ok = [{"id": "a", "status": "ok", "risch_ms": 100.0, "k0_ms": 105.0},
            {"id": "b", "status": "ok", "risch_ms": 10.0, "k0_ms": 10.0}]
    t_slow = [{"id": "a", "status": "ok", "risch_ms": 100.0, "k0_ms": 111.0},
              {"id": "b", "status": "ok", "risch_ms": 10.0, "k0_ms": 11.1}]
    t_to = t_ok + [{"id": "c", "status": "k0 timeout", "risch_ms": 1.0, "k0_ms": None}]
    if not summarize_time(t_ok)[0]:
        fails.append("honest timing table rejected")
    if summarize_time(t_slow)[0]:
        fails.append("negative control '11% slower' accepted")
    if summarize_time(t_to)[0]:
        fails.append("negative control 'timing timeout' accepted")
    n = len(bad) + 2
    print("selftest:", f"passed (2 honest, {n} negative controls)" if not fails
          else "FAILED: " + "; ".join(fails))
    return 0 if not fails else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--secs", type=float, default=300.0)
    ap.add_argument("--jobs", type=int, default=0)
    ap.add_argument("--only", default="")
    ap.add_argument("--time", action="store_true")
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    ids = p10_ids()
    if a.only:
        want = set(a.only.split(","))
        ids = [i for i in ids if i in want]
    if a.time:
        rows = time_entries(ids, a.reps, a.secs)
        ok, summ, probs = summarize_time(rows)
        OUT_TIME.write_text(json.dumps({"reps": a.reps, "summary": summ, "rows": rows}, indent=1)
                            + "\n")
        lines = ["", f"## Timing (trigger 5; {len(rows)} entries, {a.reps} alternated reps, one "
                 "process at a time, under the gate lock)", "",
                 f"sum of per-entry medians: risch {summ['risch_ms_sum']} ms, k0 "
                 f"{summ['k0_ms_sum']} ms, ratio {summ['ratio']} (trigger at {THRESHOLD})",
                 f"problems: {len(probs)}"] + [f"- {p}" for p in probs]
        with OUT_MD.open("a") as fh:
            fh.write("\n".join(lines) + "\n")
        print("\n".join(lines))
        return 0 if ok else 1
    jobs = a.jobs or max(1, min(os.cpu_count() // 2, int(proclimit.total_mb() / 2 // RSS_MB)))
    with ThreadPoolExecutor(jobs) as ex:
        rows = list(ex.map(lambda i: run_entry(i, a.secs), ids))
    ok, summ, probs = summarize(rows)
    OUT_JSON.write_text(json.dumps({"secs": a.secs, "jobs": jobs, "summary": summ, "rows": rows},
                                   indent=1) + "\n")
    def med(w, key):
        v = [r[w][key] for r in rows if r[w]["status"] == "ok" and r[w].get(key) is not None]
        return (round(statistics.median(v), 3), round(max(v), 3)) if v else None
    lines = [f"# ADR 0039 M5: the run over K0 = Q against risch on P10's entries ({len(rows)} "
             f"entries, per-entry limit {a.secs:g} s, {jobs} jobs, no lock; times are information "
             "only)", "",
             "| entries | k0 = risch (verdict and certificate) | integral | notElementary |",
             "|---|---|---|---|",
             f"| {summ['n']} | {summ['agree']} | {summ['integral']} | {summ['notElementary']} |",
             "", "| path | ms (median, max) | peak RSS MB (median, max) |", "|---|---|---|"]
    for w in WHICH:
        lines.append(f"| {w} | {med(w, 'ms')} | {med(w, 'rss_mb')} |")
    lines += ["", f"integral certificates re-checked: {summ['certs']}",
              f"perturbation changed {len(summ['changed'])} verdicts: {', '.join(summ['changed'])}",
              f"problems: {len(probs)}"] + [f"- {p}" for p in probs]
    OUT_MD.write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
