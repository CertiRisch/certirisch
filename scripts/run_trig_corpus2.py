"""ADR 0018 corpus extension: the 363 Rubi trig entries within M2-I's reach through `integrateK`.

Usage:
    ~/venvs/risch/bin/python -I scripts/run_trig_corpus2.py --run [--limit N]
    ~/venvs/risch/bin/python -I scripts/run_trig_corpus2.py --rerun-long
    ~/venvs/risch/bin/python -I scripts/run_trig_corpus2.py --write-tests
    ~/venvs/risch/bin/python -I scripts/run_trig_corpus2.py --time-tests
    ~/venvs/risch/bin/python -I scripts/run_trig_corpus2.py --selftest

Entries: the parameter-free entries of sources/rubi-trig/ (MIT; sources/SOURCES.md) that the
untrusted triage (notes/research/rubi-trig-triage.py) classifies "M2-I reach": Rubi's
antiderivative is elementary and ADR 0018's producer (scripts/trig_frontend.py: from_sympy and
check, log parts combined) certifies it over Q(i). Ids are `T-<file number>-<line>`.

`--run`: one Lean file per entry (in ~/scratch/m2i/trig2/, not in the repo), run as in
scripts/run_trig_corpus.py (S4): proclimit, the 300 s default and 6 GB, under the gate lock, one
entry per lock hold. Resumable: entries already recorded are skipped. **Stop:** any answer other
than `integral` (a refusal, or no parseable answer from a finished run) prints STOP and exits 2
(the lead, 2026-11-11). An entry over 300 s is recorded as `timeout` (no answer: not a stop).
`--rerun-long`: each 300 s timeout is re-run once with 900 s (outer `timeout 960` inside the
flock, as in S4), to get its answer for the record; still a candidate for the compiled routed
check, not a `Test/` entry.

`--write-tests`: Test/M2ITrig<NN>.lean, self-contained (`import Risch.M2I.Run` only), one
`#guard … == "integral"` per entry whose recorded run finished under the 300 s default, packed
by recorded time (at most PACK_SECS per file). `--time-tests` measures each file's time and peak
memory under the lock.

Records: corpus/trig2_results.json and corpus/TRIG2_RESULTS.md.
Untrusted: the triage, the producer and this script. Trusted: only the Lean run's `integral`
(ADR 0018 K17).
"""

import argparse
import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proclimit  # noqa: E402
import run_trig_corpus as RTC  # noqa: E402
import trig_frontend as TF  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "rubi_trig_triage", ROOT / "notes" / "research" / "rubi-trig-triage.py")
TRI = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(TRI)

RUBI = ROOT / "sources" / "rubi-trig"
SCRATCH = Path.home() / "scratch" / "m2i" / "trig2"
RESULTS_JSON = ROOT / "corpus" / "trig2_results.json"
RESULTS_MD = ROOT / "corpus" / "TRIG2_RESULTS.md"
DEFAULT_SECS, LONG_SECS = RTC.DEFAULT_SECS, RTC.LONG_SECS
PACK_SECS = 90.0
EXPECTED = 363


def eid(fname, line):
    return f"T-{fname.split()[0]}-{line}"


def produce(fs, Fs):
    """The producer on one entry, as the triage's M2-I reach class (raises on any failure)."""
    f, F = parse_mathematica(fs), parse_mathematica(Fs)
    e = TF.from_sympy(TRI.acot_rw(TRI.rewrite_hyp(f)))
    G = TF.from_sympy(TRI.acot_rw(TRI.rewrite_hyp(F)))
    res = TF.check(e, G)
    ef = TF.numeric_vs_sympy(e, f)
    ok = res["ok"] and ef < 1e-15
    return {"ok": ok, "e_lean": TF.to_lean(e), "G_lean": TF.to_lean(G),
            "size_e": TF.size(e), "size_G": TF.size(G),
            "numeric_max_rel_residual": res["numeric_max_rel_residual"], "e_vs_rubi_f": ef}


def reach_entries():
    out = []
    for fname, line, fs, Fs in TRI.entries(RUBI):
        if not TRI.is_param_free(fs, Fs):
            continue
        k, _ = TRI.classify(fs, Fs, 60)
        if k == "M2-I reach":
            out.append({"id": eid(fname, line), "file": fname, "line": line,
                        "rubi_integrand": fs, "rubi_antiderivative": Fs})
    return out


def P_of(row):
    return {"id": row["id"], "rubi_integrand": row["rubi_integrand"],
            "rubi_antiderivative": row["rubi_antiderivative"], "notes": [],
            "e_lean": row["e_lean"], "G_lean": row["G_lean"]}


def load():
    return json.loads(RESULTS_JSON.read_text()) if RESULTS_JSON.exists() else {"entries": []}


def save(data):
    data["about"] = ("ADR 0018 corpus extension: integrateK on the Rubi trig entries within "
                     "M2-I's reach (scripts/run_trig_corpus2.py; producer scripts/trig_frontend.py "
                     "and triage notes/research/rubi-trig-triage.py, untrusted)")
    data["limits"] = {"default_secs": DEFAULT_SECS, "rerun_secs": LONG_SECS, "rss_mb": RTC.RSS_MB}
    RESULTS_JSON.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n")


def is_stop(r):
    """A finished run whose answer is not `integral` (timeouts are not answers)."""
    return r["status"] != "timeout" and r["answer"] != "integral"


def run(limit):
    data = load()
    done = {r["id"]: r for r in data["entries"]}
    ents = reach_entries()
    print(f"{len(ents)} entries within reach (expected {EXPECTED})", flush=True)
    if len(ents) != EXPECTED:
        print("STOP: the triage's count changed")
        return 2
    SCRATCH.mkdir(parents=True, exist_ok=True)
    n = 0
    for ent in ents:
        if ent["id"] in done:
            continue
        if limit is not None and n >= limit:
            break
        n += 1
        P = produce(ent["rubi_integrand"], ent["rubi_antiderivative"])
        row = dict(ent, **{k: P[k] for k in ("e_lean", "G_lean", "size_e", "size_G",
                                               "numeric_max_rel_residual", "e_vs_rubi_f")})
        if not P["ok"]:
            row.update(answer=None, status="producer-rejected", secs=None, rss_mb=None, runs=[])
        else:
            f = SCRATCH / f"{RTC.ident(row['id'])}.lean"
            f.write_text(RTC.run_file_text(P_of(row)))
            r = RTC.locked(f, DEFAULT_SECS)
            r["limit_secs"] = DEFAULT_SECS
            row.update(answer=r["answer"], status=r["status"], secs=r["secs"], rss_mb=r["rss_mb"],
                       limit_secs=DEFAULT_SECS, over_default=r["status"] == "timeout", runs=[r])
        data["entries"].append(row)
        save(data)
        print(f"{row['id']}: {row['answer']} {row['status']} {row['secs']} s {row['rss_mb']} MB "
              f"size {row['size_e']}+{row['size_G']}", flush=True)
        if row["status"] == "producer-rejected" or is_stop(row):
            print(f"STOP: {row['id']} answered {row['answer']!r} ({row['status']})")
            return 2
    return 0


PAR_SECS = 900

DIAG = """
def bkind (e : E) : String :=
  match buildK e with
  | .rep _ => "rep"
  | .report w => match checkReportK e w with
    | .ok o => s!"report {repr o.kind}"
    | .error m => s!"report rejected: {m}"
  | .failed m => s!"failed: {m}"
"""


def exp_args(fs, Fs):
    """exp arguments (SymPy) of the producer's trees for e and G."""
    import sympy as sp
    f, F = parse_mathematica(fs), parse_mathematica(Fs)
    trees = [TF.from_sympy(TRI.acot_rw(TRI.rewrite_hyp(f))),
             TF.from_sympy(TRI.acot_rw(TRI.rewrite_hyp(F)))]

    def to_sp(t):
        k = t[0]
        if k == "x":
            return TF.x
        if k == "cst":
            return sp.Rational(t[1].numerator, t[1].denominator) + \
                sp.I * sp.Rational(t[2].numerator, t[2].denominator)
        if k == "add":
            return to_sp(t[1]) + to_sp(t[2])
        if k == "mul":
            return to_sp(t[1]) * to_sp(t[2])
        if k == "neg":
            return -to_sp(t[1])
        if k == "inv":
            return 1 / to_sp(t[1])
        if k == "zpow":
            return to_sp(t[1]) ** t[2]
        if k == "exp":
            return sp.exp(to_sp(t[1]))
        if k == "log":
            return sp.log(to_sp(t[1]))
        raise ValueError(k)

    out = []

    def walk(t):
        if t[0] == "exp":
            out.append(sp.expand(to_sp(t[1])))
        for a in t[1:]:
            if isinstance(a, tuple):
                walk(a)
    for t in trees:
        walk(t)
    return out


def noninteger_ratio(fs, Fs):
    """A pair of exp arguments whose ratio is a rational q with neither q nor 1/q an integer
    (e.g. 2ix and 3ix): the builder over K then needs a common generator (exp(ix)) it lacks."""
    import sympy as sp
    args = []
    for a in exp_args(fs, Fs):
        if a != 0 and all(sp.simplify(a - b) != 0 for b in args):
            args.append(a)
    for i, a1 in enumerate(args):
        for a2 in args[i + 1:]:
            q = sp.nsimplify(sp.simplify(a1 / a2))
            if q.is_Rational and not q.is_Integer and not (1 / q).is_Integer:
                return f"{sp.sstr(a1)} : {sp.sstr(a2)} = {q}"
    return None


def classify_refusal(row):
    """The cause of a refusal: the builder's report kind on e + G (a Lean run, no lock) and the
    exp-ratio test. Returns (cause, explained)."""
    f = SCRATCH / f"diag_{RTC.ident(row['id'])}.lean"
    i = RTC.ident(row["id"])
    doc = f"/-! diagnostic for {row['id']} (scripts/run_trig_corpus2.py) -/\n"
    f.write_text(RTC.PRELUDE.format(doc=doc, ns="Risch.M2I.TrigDiag") + DIAG + "\n" +
                 RTC.entry_defs(P_of(row)) +
                 f"\n#eval bkind (.add e_{i} G_{i})\n#eval bkind e_{i}\n\nend Risch.M2I.TrigDiag\n")
    st, t, rss, rc, out, err = proclimit.run_limited(
        ["lake", "env", "lean", str(f)], PAR_SECS, RTC.RSS_MB, cwd=ROOT)
    kinds = [ln.strip().strip('"') for ln in out.splitlines() if ln.strip().startswith('"')]
    ratio = noninteger_ratio(row["rubi_integrand"], row["rubi_antiderivative"])
    row["refusal"] = {"report_eG": kinds[0] if kinds else None,
                      "report_e": kinds[1] if len(kinds) > 1 else None,
                      "noninteger_ratio": ratio, "diag_status": st}
    rep_eG = row["refusal"]["report_eG"] or ""
    if "expPair" in rep_eG and ratio:
        return "expPair: exp arguments in a non-integer ratio", True
    if rep_eG.startswith("report Risch.M2I.ReportKind."):
        return f"other: {rep_eG.split('.')[-1]}" + (f" (ratio {ratio})" if ratio else ""), True
    return f"unexplained: {rep_eG or st}", False


def par_run(jobs):
    """Correctness pass (the lead, 2026-11-11: correctness needs no lock, only timing does): every
    entry without an answer, `jobs` at a time, under proclimit (900 s, 6,144 MB), no gate lock.
    Times are recorded as `par_secs` (loaded machine: not timings). Stop: any finished run whose
    answer is not `integral` (no new entries are started; running ones finish)."""
    import threading
    from concurrent.futures import ThreadPoolExecutor
    data = load()
    rows = {r["id"]: r for r in data["entries"]}
    ents = reach_entries()
    print(f"{len(ents)} entries within reach (expected {EXPECTED})", flush=True)
    if len(ents) != EXPECTED:
        print("STOP: the triage's count changed")
        return 2
    SCRATCH.mkdir(parents=True, exist_ok=True)
    todo = []
    for ent in ents:
        old = rows.get(ent["id"])
        if old is not None and (old.get("answer") == "integral" or
                                old.get("status") == "timeout" and any(x.get("limit_secs") == PAR_SECS for x in old.get("runs", []))
                                or "refusal" in old):
            continue
        if old is not None and old.get("answer", "") and old["answer"].startswith("refused"):
            cause, explained = classify_refusal(old)
            old["refusal"]["cause"] = cause
            print(f"  {old['id']} refusal (earlier run): {cause}", flush=True)
            if not explained:
                print(f"STOP: {old['id']}: unexplained refusal")
                return 2
            continue
        P = produce(ent["rubi_integrand"], ent["rubi_antiderivative"])
        row = dict(old or ent, **{k: P[k] for k in ("e_lean", "G_lean", "size_e", "size_G",
                                                      "numeric_max_rel_residual", "e_vs_rubi_f")})
        row.setdefault("runs", [])
        if not P["ok"]:
            row.update(answer=None, status="producer-rejected")
            rows[row["id"]] = row
            print(f"STOP: producer rejects {row['id']}")
            return 2
        f = SCRATCH / f"{RTC.ident(row['id'])}.lean"
        f.write_text(RTC.run_file_text(P_of(row)))
        todo.append((row, f))
    print(f"{len(todo)} to run, {jobs} at a time", flush=True)
    lock = threading.Lock()
    stop = threading.Event()

    def one(item):
        row, f = item
        if stop.is_set():
            return
        st, t, rss, rc, out, err = proclimit.run_limited(
            ["lake", "env", "lean", str(f)], PAR_SECS, RTC.RSS_MB, cwd=ROOT)
        ans = RTC.parse_answer(out) if st == "ok" and rc == 0 else None
        r = {"status": st, "rc": rc, "par_secs": round(t, 1), "rss_mb": round(rss), "answer": ans,
             "limit_secs": PAR_SECS, "mode": "parallel, no lock",
             "detail": None if ans else (out + err)[-800:]}
        with lock:
            row["runs"].append(r)
            row.update(answer=ans, status=st, par_secs=r["par_secs"], rss_mb=r["rss_mb"],
                       mode=r["mode"])
            rows[row["id"]] = row
            data["entries"] = list(rows.values())
            save(data)
            print(f"{row['id']}: {ans} {st} {r['par_secs']} s {r['rss_mb']} MB "
                  f"size {row['size_e']}+{row['size_G']}", flush=True)
        if st == "ok" and ans is not None and ans.startswith("refused: the certificate does not build"):
            cause, explained = classify_refusal(row)
            with lock:
                row["refusal"]["cause"] = cause
                save(data)
                print(f"  {row['id']} refusal: {cause}", flush=True)
                if not explained:
                    print(f"STOP: {row['id']}: unexplained refusal", flush=True)
                    stop.set()
        elif st != "timeout" and ans != "integral":
            # a refused identity (the producer checked it), a failed run, no answer: unexplained
            print(f"STOP: {row['id']} answered {ans!r} ({st}): unexplained loss", flush=True)
            stop.set()

    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(one, todo))
    data["entries"] = list(rows.values())
    save(data)
    return 2 if stop.is_set() else 0


def rerun_long():
    data = load()
    for row in data["entries"]:
        if row["status"] != "timeout" or row.get("limit_secs") == LONG_SECS:
            continue
        f = SCRATCH / f"{RTC.ident(row['id'])}.lean"
        f.write_text(RTC.run_file_text(P_of(row)))
        r = RTC.locked(f, LONG_SECS)
        r["limit_secs"] = LONG_SECS
        row["runs"].append(r)
        row.update(answer=r["answer"], status=r["status"], secs=r["secs"], rss_mb=r["rss_mb"],
                   limit_secs=LONG_SECS)
        save(data)
        print(f"{row['id']}: {row['answer']} {row['status']} {row['secs']} s (900 s)", flush=True)
        if is_stop(row):
            print(f"STOP: {row['id']} answered {row['answer']!r} ({row['status']})")
            return 2
    return 0


def packs():
    data = load()
    ok = [r for r in data["entries"] if r["answer"] == "integral" and best_secs(r) < DEFAULT_SECS]
    out, cur, tot = [], [], 0.0
    for r in ok:
        if cur and tot + best_secs(r) > PACK_SECS:
            out.append(cur)
            cur, tot = [], 0.0
        cur.append(r)
        tot += best_secs(r)
    if cur:
        out.append(cur)
    return out


def best_secs(r):
    """The entry's time: its locked run if it has one, else its parallel (unlocked) run."""
    if r.get("mode"):
        return r.get("par_secs", float("inf"))
    return r["secs"] if r.get("secs") is not None and r.get("status") != "timeout" \
        else float("inf")


SAMPLE_GROUPS = [("4.1", lambda f: f.startswith("4.1.")), ("4.2", lambda f: f.startswith("4.2.")),
                 ("4.3", lambda f: f.startswith("4.3.")), ("4.4", lambda f: f.startswith("4.4.")),
                 ("4.7.1-4.7.6", lambda f: f.startswith("4.7.") and not f.startswith("4.7.7")),
                 ("4.7.7", lambda f: f.startswith("4.7.7"))]
SAMPLE_SECS, SAMPLE_MAX = 40.0, 8


def sample():
    """The lead's sample (2026-11-11): about 6 files covering each Rubi section with entries
    (4.5, 4.6 have none within reach). Per group: entries under 60 s, round-robin over the group's
    Rubi files (fastest first), up to SAMPLE_SECS recorded or SAMPLE_MAX entries."""
    data = load()
    ok = [r for r in data["entries"] if r["answer"] == "integral" and best_secs(r) < 60]
    out = []
    for name, pred in SAMPLE_GROUPS:
        files = {}
        for r in sorted(ok, key=lambda r: (best_secs(r), r["id"])):
            fn = r["file"].split()[0]
            if pred(fn):
                files.setdefault(fn, []).append(r)
        pick, tot = [], 0.0
        while files and len(pick) < SAMPLE_MAX:
            progressed = False
            for fn in sorted(files):
                if files[fn] and len(pick) < SAMPLE_MAX and tot + best_secs(files[fn][0]) <= SAMPLE_SECS:
                    r = files[fn].pop(0)
                    pick.append(r)
                    tot += best_secs(r)
                    progressed = True
            if not progressed:
                break
        out.append((name, pick))
    return out


def write_tests():
    data = load()
    ps = [p for _n, p in sample()]
    tests = []
    for k, pack in enumerate(ps, start=1):
        doc = (f"/-! # ADR 0018 corpus extension: Rubi trig entries through `integrateK` "
               f"(part {k} of {len(ps)})\n\n"
               "Generated by `scripts/run_trig_corpus2.py --write-tests` from "
               "`corpus/trig2_results.json`; do not edit by hand. Entries of "
               "`sources/rubi-trig/` within M2-I's reach (untrusted triage); for each, the "
               "integrand `e` and the certificate `G` (Rubi's antiderivative rewritten by the "
               "untrusted `scripts/trig_frontend.py`, log parts combined), and one `#guard` on the "
               "run's answer. A sample (the lead, 2026-11-11): the other entries go to the compiled "
               "routed check (proposed). -/\n")
        body = [RTC.PRELUDE.format(doc=doc, ns=f"Risch.M2I.Trig{k:02d}")]
        for r in pack:
            i = RTC.ident(r["id"])
            body.append(RTC.entry_defs(P_of(r)) + f"#guard run e_{i} G_{i} == \"integral\"\n")
        body.append(f"end Risch.M2I.Trig{k:02d}\n")
        name = f"Test/M2ITrig{k:02d}.lean"
        (ROOT / name).write_text("\n".join(body))
        tests.append({"file": name, "ids": [r["id"] for r in pack],
                      "recorded_secs": round(sum(best_secs(r) for r in pack), 1)})
        print(f"{name}: {len(pack)} entries, recorded {tests[-1]['recorded_secs']} s")
    data["tests"] = tests
    save(data)
    write_md(data)


def time_tests():
    data = load()
    for t in data.get("tests", []):
        cmd = ["flock", str(RTC.LOCK), "timeout", "900", "/usr/bin/time", "-f", "%e s %M KB",
               "lake", "env", "lean", t["file"]]
        p = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT)
        m = re.search(r"([\d.]+) s (\d+) KB", p.stderr)
        t["rc"] = p.returncode
        t["secs"] = float(m.group(1)) if m else None
        t["rss_mb"] = round(int(m.group(2)) / 1024) if m else None
        t["output"] = (p.stdout + p.stderr)[-400:] if p.returncode else ""
        print(f"{t['file']}: rc {p.returncode}, {t['secs']} s, {t['rss_mb']} MB", flush=True)
        save(data)
    write_md(data)


def write_md(data):
    E = data["entries"]
    n_int = sum(r["answer"] == "integral" for r in E)
    tested = {i for t in data.get("tests", []) for i in t["ids"]}
    fast = [r for r in E if r["answer"] == "integral" and best_secs(r) < DEFAULT_SECS]
    slow = [r for r in E if r["answer"] == "integral" and best_secs(r) >= DEFAULT_SECS]
    noans = [r for r in E if r["status"] == "timeout"]
    refused = [r for r in E if r.get("refusal")]
    L = ["# ADR 0018 corpus extension: Rubi trig entries within M2-I's reach (`integrateK`)", "",
         "Generated by `scripts/run_trig_corpus2.py` from `corpus/trig2_results.json`; do not edit "
         "by hand.", "",
         "**Trusted:** only the Lean run's answer `integral` (`integrateK e G`, ADR 0018 K17). "
         "**Untrusted:** the triage (`notes/research/rubi-trig-triage.py`), the producer "
         "(`scripts/trig_frontend.py`, log parts combined) and this runner.", "",
         f"**{len(E)} entries run: {n_int} `integral`, {len(refused)} refused (cause below), "
         f"{len(noans)} without an answer within 900 s.** Of the `integral` entries, {len(fast)} "
         f"finished under 300 s and {len(slow)} over it. **Tests:** a sample of {len(tested)} "
         "entries in `Test/M2ITrig01`–`06.lean`, covering each Rubi section with entries within "
         "reach (4.5 and 4.6 have none); the lead's decision (2026-11-11). **The rest** (the other "
         "`integral` entries, the slow ones, and the no-answer ones for a longer run) are "
         "candidates for the compiled routed check, extended with a path filter on the M2-I code; "
         "that CI change is to be proposed with measured compiled times.", "",
         "**Runs:** 34 entries one at a time under the gate lock (proclimit 300 s, re-run at 900 s); "
         "the rest 8 at a time without the lock (proclimit 900 s and 6,144 MB; the lead, "
         "2026-11-11: correctness needs no lock). Times of the parallel runs are of a loaded "
         "machine, not timings; the sample files are timed under the lock. Time is the whole "
         "`lake env lean` process, import included.", ""]
    if refused:
        L += ["## Refusals and their cause", "",
              "**The `expPair` limitation costs " + str(sum(r['refusal']['cause'].startswith('expPair') for r in refused)) +
              " entries** (the lead, 2026-11-11: recorded, no builder ADR). ADR 0018's builder over `K` "
              "(ADR 0008's, ported) reports `expPair` when two exp arguments are in a non-integer "
              "rational ratio (`2ix`, `3ix`) and no argument divides the others: it does not introduce "
              "a common generator (`e^{ix}`). Among the `integral` entries, 25 have such a pair; in 24 "
              "an argument divides all the others, and 1 is unexplained by that test.", "",
              "| id | integrand (Rubi) | builder on `e + G` | builder on `e` | exp ratio | cause |",
              "|---|---|---|---|---|---|"]
        for r in refused:
            f = r["refusal"]
            L.append(f"| {r['id']} | `{r['rubi_integrand']}` | {f['report_eG']} | {f['report_e']} | "
                     f"{f['noninteger_ratio']} | {f['cause']} |")
        L.append("")
    if noans:
        L += ["## No answer within 900 s (for a longer run in the compiled check)", "",
              "| id | integrand (Rubi) | sizes `e`+`G` |", "|---|---|---|"]
        for r in noans:
            L.append(f"| {r['id']} | `{r['rubi_integrand']}` | {r['size_e']}+{r['size_G']} |")
        L.append("")
    if slow:
        L += ["## Over the 300 s default (candidates for the compiled routed check)", "",
              "| id | integrand (Rubi) | answer | time (s) | run | sizes `e`+`G` |",
              "|---|---|---|---|---|---|"]
        for r in slow:
            L.append(f"| {r['id']} | `{r['rubi_integrand']}` | {r['answer'] or r['status']} | "
                     f"{best_secs(r)} | {r.get('mode', 'locked')} | {r['size_e']}+{r['size_G']} |")
        L.append("")
    if data.get("tests"):
        L += ["## Test files", "", "| file | entries | recorded (s) | time (s) | peak RSS (MB) |",
              "|---|---|---|---|---|"]
        for t in data["tests"]:
            L.append(f"| `{t['file']}` | {len(t['ids'])} | {t['recorded_secs']} | "
                     f"{t.get('secs', '')} | {t.get('rss_mb', '')} |")
        L.append("")
    L += ["## All entries", "", "| id | integrand (Rubi) | answer | time (s) | peak RSS (MB) | "
          "sizes |", "|---|---|---|---|---|---|"]
    for r in E:
        L.append(f"| {r['id']} | `{r['rubi_integrand']}` | {r['answer'] or r['status']} | "
                 f"{best_secs(r)} | {r['rss_mb']} | {r['size_e']}+{r['size_G']} |")
    RESULTS_MD.write_text("\n".join(L) + "\n")


def selftest():
    bad = 0
    cases = [({"status": "ok", "answer": "integral"}, False),
             ({"status": "ok", "answer": "refused: the identity G′ = e fails"}, True),
             ({"status": "ok", "answer": None}, True),
             ({"status": "error", "answer": None}, True),
             ({"status": "timeout", "answer": None}, False)]
    for r, want in cases:
        ok = is_stop(r) == want
        bad += not ok
        print(("ok   " if ok else "FAIL ") + f"is_stop({r}) = {is_stop(r)}")
    # the producer on a forged certificate (Rubi's G doubled) is rejected
    P = produce("Cos[x]*Log[Sin[x]]", "2*(-Sin[x] + Log[Sin[x]]*Sin[x])")
    bad += P["ok"]
    print(("ok   " if not P["ok"] else "FAIL ") + "producer rejects G doubled")
    P = produce("Cos[x]*Log[Sin[x]]", "-Sin[x] + Log[Sin[x]]*Sin[x]")
    bad += not P["ok"]
    print(("ok   " if P["ok"] else "FAIL ") + "producer accepts the honest G")
    # the exp-ratio test: 2ix and 3ix (T-4.7.7-276's shape) flagged; 2ix and 4ix not; one exp not
    for fs, Fs, want in [("Cos[3*x]^2*Sin[2*x]^3", "Cos[2*x]", True),
                         ("Cos[2*x]*Sin[4*x]", "Cos[2*x]", False),
                         ("Cos[x]*Log[Sin[x]]", "-Sin[x] + Log[Sin[x]]*Sin[x]", False),
                         ("Sin[x/2]*Cos[x/3]", "x", True)]:
        got = noninteger_ratio(fs, Fs) is not None
        bad += got != want
        print(("ok   " if got == want else "FAIL ") + f"noninteger_ratio({fs}) = {got}")
    cases += [None] * 4
    print(f"run_trig_corpus2 selftest: {len(cases) + 2} cases, {bad} failure(s)")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--rerun-long", action="store_true")
    ap.add_argument("--par", type=int)
    ap.add_argument("--write-tests", action="store_true")
    ap.add_argument("--time-tests", action="store_true")
    ap.add_argument("--write-md", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return 1 if selftest() else 0
    if a.run:
        rc = run(a.limit)
        write_md(load())
        return rc
    if a.par:
        rc = par_run(a.par)
        write_md(load())
        return rc
    if a.rerun_long:
        rc = rerun_long()
        write_md(load())
        return rc
    if a.write_tests:
        write_tests()
    if a.time_tests:
        time_tests()
    if a.write_md:
        write_md(load())
    return 0


if __name__ == "__main__":
    sys.exit(main())
