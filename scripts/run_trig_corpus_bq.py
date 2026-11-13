"""ADR 0021 S2: the Rubi trig entries over ℚ(i, √d) through `integrateK` (K = BQ (−1) d).

Usage:
    ~/venvs/risch/bin/python -I scripts/run_trig_corpus_bq.py --par N
    ~/venvs/risch/bin/python -I scripts/run_trig_corpus_bq.py --write-tests
    ~/venvs/risch/bin/python -I scripts/run_trig_corpus_bq.py --time-tests
    ~/venvs/risch/bin/python -I scripts/run_trig_corpus_bq.py --selftest

Entries: the parameter-free entries of sources/rubi-trig/ (MIT) that the untrusted triage
(notes/research/rubi-trig-triage.py) classifies "elementary, no certificate" because Rubi's
antiderivative has constants outside ℚ(i), and whose constants (integrand and antiderivative) are
all square roots of rationals with one squarefree part d up to sign: the constant field is the
biquadratic ℚ(i, √d) (ADR 0021, "Consumers": 72 entries). Ids are `B-<file number>-<line>`.

The producer is ADR 0018's (`scripts/trig_frontend.py`, untrusted) with the field set to ℚ(i, √d)
(`set_field`): constants `u₀ + u₁i + u₂√d + u₃i√d`, printed as `BQ.mk4`; each log part printed
combined; its exact check (reducing √d and i), numeric check and log-relation flag.

`--par N`: correctness pass, one Lean file per entry (in ~/scratch/adr21/bq/), N at a time, under
proclimit (900 s, 6,144 MB), **without the gate lock** (the lead, 2026-11-11: correctness needs no
lock, only timing does). Stop: an `integral`↔`notElementary` flip (impossible here: the run has
no `notElementary`) or an unexplained loss: a refusal whose builder report is not explained, a
refused identity, a failed run. Refusals with a builder report on `e + G` are recorded with their
report kind. Entries the producer refuses are recorded with its reason (no Lean run).

`--write-tests`: Test/M2IBQ<NN>.lean, one field per file (each file its own `Fact`s), entries
whose run finished under TEST_SECS (60 s), packed by time (at most PACK_SECS per file). Slower ones
go to the record, as candidates for the compiled routed check. `--time-tests`: each file's time and peak
memory under the lock.

Records: corpus/trig_bq_results.json and corpus/TRIG_BQ_RESULTS.md.
Untrusted: the triage, the producer and this script. Trusted: only the Lean run's `integral`
(ADR 0018 K17 at K = BQ (−1) d; ADR 0021 Q1 gives the field's `Fact`s).
"""

import argparse
import importlib.util
import json
import re
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import sympy as sp
from sympy.parsing.mathematica import parse_mathematica

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proclimit  # noqa: E402
import run_trig_corpus as RTC  # noqa: E402
import trig_frontend as TF  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "rubi_trig_triage", ROOT / "notes" / "research" / "rubi-trig-triage.py")
TRI = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(TRI)

RUBI = ROOT / "sources" / "rubi-trig"
SCRATCH = Path.home() / "scratch" / "adr21" / "bq"
RESULTS_JSON = ROOT / "corpus" / "trig_bq_results.json"
RESULTS_MD = ROOT / "corpus" / "TRIG_BQ_RESULTS.md"
DEFAULT_SECS, PAR_SECS, RSS_MB = 300, 900, 6144
PACK_SECS = 60.0
TEST_SECS = 60.0       # Test/ takes entries whose run finished under 60 s (files well under 120 s);
                       # slower ones go to the record, for the compiled routed check
EXPECTED = 72
x = TF.x

PRELUDE = """import Risch.M2I.Run
import Risch.Const.Biquadratic

{doc}
namespace {ns}
open Risch Risch.M2I

instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (⟨{d}, 0⟩ : QF (-1))) := checkBQ_fact_b (by decide +kernel)

abbrev Ki := BQ (-1) {d}
abbrev E := ExprK Ki
def iK : Ki := BQ.mk4 0 1 0 0
def qK (r : ℚ) : Ki := BQ.mk4 r 0 0 0
def X : E := .x
def I : E := .cst iK
def q (r : ℚ) : E := .cst (qK r)
def c (k : Ki) : E := .cst k

def kind {{K : Type}} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K] {{e G : ExprK K}} :
    IntResultK e G → String
  | .integral .. => "integral"
  | .refused m => s!"refused: {{m}}"

def run (e G : E) : String := kind (integrateK e G)

def bkind (e : E) : String :=
  match buildK e with
  | .rep _ => "rep"
  | .report w => match checkReportK e w with
    | .ok o => s!"report {{repr o.kind}}"
    | .error m => s!"report rejected: {{m}}"
  | .failed m => s!"failed: {{m}}"
"""


def eid(fname, line):
    return f"B-{fname.split()[0]}-{line}"


def ident(i):
    return re.sub(r"[^A-Za-z0-9]", "_", i)


def field_of(fs, Fs):
    """d when every algebraic constant of f and F is a square root of a rational and their
    squarefree parts are ±d (one d > 1); else None."""
    ds = set()
    for e in (parse_mathematica(fs), parse_mathematica(Fs)):
        if e.atoms(sp.NumberSymbol):
            return None
        for pw in e.atoms(sp.Pow):
            if pw.has(x) or pw.exp.is_Integer:
                continue
            if not (pw.base.is_Rational and abs(pw.exp) == sp.Rational(1, 2)):
                return None
            b = sp.Rational(pw.base)
            n = abs(b.p * b.q)
            sf = 1
            for p, k in sp.factorint(n).items():
                if k % 2:
                    sf *= p
            if sf > 1:
                ds.add(sf)
    return ds.pop() if len(ds) == 1 else None


def bq_entries():
    out = []
    for fname, line, fs, Fs in TRI.entries(RUBI):
        if not TRI.is_param_free(fs, Fs):
            continue
        k, data = TRI.classify(fs, Fs, 60)
        if k != "elementary, no certificate" or not data.get("why", "").startswith("constants"):
            continue
        d = field_of(fs, Fs)
        if d is not None:
            out.append({"id": eid(fname, line), "file": fname, "line": line, "d": d,
                        "rubi_integrand": fs, "rubi_antiderivative": Fs})
    return out


def produce(fs, Fs, d):
    TF.set_field(d)
    try:
        f, F = parse_mathematica(fs), parse_mathematica(Fs)
        e = TF.from_sympy(TRI.acot_rw(TRI.rewrite_hyp(f)))
        G = TF.from_sympy(TRI.acot_rw(TRI.rewrite_hyp(F)))
        res = TF.check(e, G)
        ef = TF.numeric_vs_sympy(e, f)
        gf = TF.numeric_vs_sympy(G, F, deriv=True)
        ok = res["ok"] and ef < 1e-15 and gf < 1e-15
        return {"ok": ok, "e_lean": TF.to_lean(e), "G_lean": TF.to_lean(G),
                "size_e": TF.size(e), "size_G": TF.size(G), "exact_ok": res["exact_ok"],
                "reject": res.get("reject"), "log_relations": res["log_relations"],
                "numeric_max_rel_residual": res["numeric_max_rel_residual"],
                "e_vs_rubi_f": ef, "G_prime_vs_rubi_G_prime": gf}
    except TF.Reject as ex:
        return {"ok": False, "reject": str(ex)}
    finally:
        TF.set_field(None)


def entry_defs(r):
    i = ident(r["id"])
    return (f"-- {r['id']}: ∫ {r['rubi_integrand']} = {r['rubi_antiderivative']}\n"
            f"def e_{i} : E :=\n  {r['e_lean']}\n"
            f"def G_{i} : E :=\n  {r['G_lean']}\n")


def run_file(r):
    i = ident(r["id"])
    doc = f"/-! ADR 0021 S2 run file for {r['id']} (scripts/run_trig_corpus_bq.py). -/\n"
    return (PRELUDE.format(doc=doc, ns="Risch.M2I.BQRun", d=r["d"]) + "\n" + entry_defs(r) +
            f"\n#eval run e_{i} G_{i}\n\nend Risch.M2I.BQRun\n")


def diag_file(r):
    i = ident(r["id"])
    doc = f"/-! ADR 0021 S2 diagnostic for {r['id']}. -/\n"
    return (PRELUDE.format(doc=doc, ns="Risch.M2I.BQDiag", d=r["d"]) + "\n" + entry_defs(r) +
            f"\n#eval bkind (.add e_{i} G_{i})\n#eval bkind e_{i}\n\nend Risch.M2I.BQDiag\n")


def load():
    return json.loads(RESULTS_JSON.read_text()) if RESULTS_JSON.exists() else {"entries": []}


def save(data):
    data["about"] = ("ADR 0021 S2: integrateK over Q(i, sqrt d) on the Rubi trig entries whose "
                     "constants are biquadratic (scripts/run_trig_corpus_bq.py; producer "
                     "scripts/trig_frontend.py with set_field(d); untrusted)")
    data["limits"] = {"default_secs": DEFAULT_SECS, "par_secs": PAR_SECS, "rss_mb": RSS_MB}
    RESULTS_JSON.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n")


def lean_strings(out):
    return [ln.strip().strip('"') for ln in out.splitlines()
            if ln.strip().startswith('"') and ln.strip().endswith('"')]


def par_run(jobs):
    ents = bq_entries()
    print(f"{len(ents)} entries over Q(i, sqrt d) (expected {EXPECTED})", flush=True)
    if len(ents) != EXPECTED:
        print("STOP: the count differs from ADR 0021's 72")
        return 2
    data = load()
    rows = {r["id"]: r for r in data["entries"]}
    SCRATCH.mkdir(parents=True, exist_ok=True)
    todo = []
    for ent in ents:
        old = rows.get(ent["id"])
        if old is not None and (old.get("answer") == "integral" or old.get("status") == "timeout"):
            continue                   # done, or no answer within 900 s already recorded
        P = produce(ent["rubi_integrand"], ent["rubi_antiderivative"], ent["d"])
        row = dict(ent, producer=P)
        row.update({k: P.get(k) for k in ("e_lean", "G_lean", "size_e", "size_G")})
        rows[row["id"]] = row
        if not P["ok"]:
            row.update(answer=None, status="producer-rejected")
            print(f"{row['id']}: producer rejects ({P.get('reject') or 'checks'})", flush=True)
            continue
        f = SCRATCH / f"{ident(row['id'])}.lean"
        f.write_text(run_file(row))
        todo.append((row, f))
    data["entries"] = list(rows.values())
    save(data)
    print(f"{len(todo)} to run, {jobs} at a time", flush=True)
    lock, stop = threading.Lock(), threading.Event()

    def one(item):
        row, f = item
        if stop.is_set():
            return
        st, t, rss, rc, out, err = proclimit.run_limited(
            ["lake", "env", "lean", str(f)], PAR_SECS, RSS_MB, cwd=ROOT)
        ss = lean_strings(out) if st == "ok" and rc == 0 else []
        ans = ss[0] if len(ss) == 1 and (ss[0] == "integral" or ss[0].startswith("refused: ")) \
            else None
        cause = None
        if ans and ans.startswith("refused: the certificate does not build"):
            g = SCRATCH / f"diag_{ident(row['id'])}.lean"
            g.write_text(diag_file(row))
            st2, _t2, _r2, rc2, out2, _e2 = proclimit.run_limited(
                ["lake", "env", "lean", str(g)], PAR_SECS, RSS_MB, cwd=ROOT)
            ks = lean_strings(out2) if st2 == "ok" and rc2 == 0 else []
            cause = {"report_eG": ks[0] if ks else None, "report_e": ks[1] if len(ks) > 1 else None}
        with lock:
            row.update(answer=ans, status=st, par_secs=round(t, 1), rss_mb=round(rss),
                       mode="parallel, no lock", refusal=cause,
                       detail=None if ans else (out + err)[-800:])
            save(data)
            print(f"{row['id']} (d={row['d']}): {ans} {st} {row['par_secs']} s {row['rss_mb']} MB "
                  f"size {row['size_e']}+{row['size_G']}" + (f" cause {cause}" if cause else ""),
                  flush=True)
            explained = cause is not None and (cause["report_eG"] or "").startswith(
                "report Risch.M2I.ReportKind.")
            if st != "timeout" and ans != "integral" and not explained:
                print(f"STOP: {row['id']}: unexplained loss ({ans!r}, {st})", flush=True)
                stop.set()

    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(one, todo))
    save(data)
    return 2 if stop.is_set() else 0


def packs():
    data = load()
    ok = sorted([r for r in data["entries"] if r.get("answer") == "integral" and
                 r.get("par_secs", 1e9) < TEST_SECS], key=lambda r: (r["d"], r["id"]))
    out = []
    for d in sorted({r["d"] for r in ok}):
        cur, tot = [], 0.0
        for r in [r for r in ok if r["d"] == d]:
            if cur and tot + r["par_secs"] > PACK_SECS:
                out.append((d, cur))
                cur, tot = [], 0.0
            cur.append(r)
            tot += r["par_secs"]
        if cur:
            out.append((d, cur))
    return out


def write_tests():
    data = load()
    ps = packs()
    tests = []
    for k, (d, pack) in enumerate(ps, start=1):
        doc = (f"/-! # ADR 0021 S2: Rubi trig entries over `ℚ(i, √{d})` through `integrateK` "
               f"(part {k} of {len(ps)})\n\n"
               "Generated by `scripts/run_trig_corpus_bq.py --write-tests` from "
               "`corpus/trig_bq_results.json`; do not edit by hand. For each entry: the integrand "
               "`e` and the certificate `G` (Rubi's antiderivative rewritten by the untrusted "
               "`scripts/trig_frontend.py` over `ℚ(i, √d)`, log parts combined), and one `#guard` "
               "on the run's answer. The field's `Fact`s come from ADR 0021's Q1 (`checkBQ`). -/\n")
        body = [PRELUDE.format(doc=doc, ns=f"Risch.M2I.BQ{k:02d}", d=d)]
        for r in pack:
            i = ident(r["id"])
            body.append(entry_defs(r) + f"#guard run e_{i} G_{i} == \"integral\"\n")
        body.append(f"end Risch.M2I.BQ{k:02d}\n")
        name = f"Test/M2IBQ{k:02d}.lean"
        (ROOT / name).write_text("\n".join(body))
        tests.append({"file": name, "d": d, "ids": [r["id"] for r in pack],
                      "recorded_secs": round(sum(r["par_secs"] for r in pack), 1)})
        print(f"{name}: d={d}, {len(pack)} entries, recorded {tests[-1]['recorded_secs']} s")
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
        print(f"{t['file']}: rc {p.returncode}, {t['secs']} s, {t['rss_mb']} MB", flush=True)
        save(data)
    write_md(data)


def write_md(data):
    E = sorted(data["entries"], key=lambda r: r["id"])
    n_int = sum(r.get("answer") == "integral" for r in E)
    tested = {i for t in data.get("tests", []) for i in t["ids"]}
    prod = [r for r in E if r.get("status") == "producer-rejected"]
    refused = [r for r in E if r.get("answer", "") and r["answer"] != "integral"]
    slow = [r for r in E if r.get("answer") == "integral" and r.get("par_secs", 0) >= TEST_SECS]
    noans = [r for r in E if r.get("status") == "timeout"]
    by_d = {}
    for r in E:
        by_d.setdefault(r["d"], []).append(r)
    L = ["# ADR 0021 S2: Rubi trig entries over `ℚ(i, √d)` (`integrateK`, `K = BQ (−1) d`)", "",
         "Generated by `scripts/run_trig_corpus_bq.py` from `corpus/trig_bq_results.json`; do not "
         "edit by hand.", "",
         "**Trusted:** only the Lean run's answer `integral` (ADR 0018 K17 at `K = BQ (−1) d`; the "
         "field's `Fact`s from ADR 0021 Q1). **Untrusted:** the triage, the producer "
         "(`scripts/trig_frontend.py` with `set_field(d)`, log parts combined) and this runner.", "",
         f"**{len(E)} entries: {n_int} `integral`, {len(refused)} refused, {len(prod)} not "
         f"produced (the producer refuses Rubi's antiderivative), {len(noans)} without an answer "
         f"within 900 s.** Tests: {len(tested)} entries in `Test/M2IBQ*.lean` (runs under 60 s, so "
         f"each file stays well under 120 s); {len(slow)} slower `integral` entries "
         f"({sum(r.get('par_secs', 0) >= DEFAULT_SECS for r in slow)} of them over 300 s) and the "
         "entries without an answer go to the record, as candidates for the compiled routed "
         "check.", "",
         "**Runs:** correctness 8 at a time without the gate lock (proclimit 900 s, 6,144 MB; the "
         "lead, 2026-11-11); times are of a loaded machine. Test files are timed under the lock.", "",
         "| d | entries | `integral` | refused | not produced | no answer |", "|---|---|---|---|---|---|"]
    for d in sorted(by_d):
        rs = by_d[d]
        L.append(f"| {d} | {len(rs)} | {sum(r.get('answer') == 'integral' for r in rs)} | "
                 f"{sum(r in refused for r in rs)} | {sum(r in prod for r in rs)} | "
                 f"{sum(r in noans for r in rs)} |")
    L.append("")
    if prod:
        L += ["## Not produced (the producer's reason)", "", "| id | d | integrand (Rubi) | reason |",
              "|---|---|---|---|"]
        for r in prod:
            P = r.get("producer", {})
            why = P.get("reject") or ("log relation flagged" if P.get("log_relations") else
                                      "exact check fails" if P.get("exact_ok") is False else
                                      "numeric check fails")
            L.append(f"| {r['id']} | {r['d']} | `{r['rubi_integrand']}` | {why} |")
        L.append("")
    if refused:
        L += ["## Refused (builder report on `e + G`)", "", "| id | d | integrand (Rubi) | answer | report on `e + G` | report on `e` |",
              "|---|---|---|---|---|---|"]
        for r in refused:
            c = r.get("refusal") or {}
            L.append(f"| {r['id']} | {r['d']} | `{r['rubi_integrand']}` | {r['answer']} | "
                     f"{c.get('report_eG')} | {c.get('report_e')} |")
        L.append("")
    if slow or noans:
        L += ["## Slower than 60 s, or without an answer (candidates for the compiled routed check)", "",
              "| id | d | integrand (Rubi) | answer | time (s) |", "|---|---|---|---|---|"]
        for r in slow + noans:
            L.append(f"| {r['id']} | {r['d']} | `{r['rubi_integrand']}` | "
                     f"{r.get('answer') or r.get('status')} | {r.get('par_secs')} |")
        L.append("")
    if data.get("tests"):
        L += ["## Test files", "", "| file | d | entries | recorded (s) | time (s) | peak RSS (MB) |",
              "|---|---|---|---|---|---|"]
        for t in data["tests"]:
            L.append(f"| `{t['file']}` | {t['d']} | {len(t['ids'])} | {t['recorded_secs']} | "
                     f"{t.get('secs', '')} | {t.get('rss_mb', '')} |")
        L.append("")
    L += ["## All entries", "", "| id | d | integrand (Rubi) | answer | time (s) | sizes |",
          "|---|---|---|---|---|---|"]
    for r in E:
        L.append(f"| {r['id']} | {r['d']} | `{r['rubi_integrand']}` | "
                 f"{r.get('answer') or r.get('status')} | {r.get('par_secs')} | "
                 f"{r.get('size_e')}+{r.get('size_G')} |")
    RESULTS_MD.write_text("\n".join(L) + "\n")


def selftest():
    bad, n = 0, 0

    def expect(label, got, want):
        nonlocal bad, n
        n += 1
        ok = got == want
        bad += not ok
        print(("ok   " if ok else "FAIL ") + f"{label}: {got} (want {want})")

    expect("field_of sqrt 2", field_of("Sin[x]", "ArcTanh[Sqrt[2]*Cos[x]]/Sqrt[2]"), 2)
    expect("field_of sqrt(-2) and sqrt 8 (same field)", field_of("Sin[x]", "Sqrt[-2] + Sqrt[8]*x"), 2)
    expect("field_of sqrt 2 and sqrt 3 (degree 8)", field_of("Sin[x]", "Sqrt[2] + Sqrt[3]"), None)
    expect("field_of nested", field_of("Sin[x]", "Sqrt[1 + Sqrt[2]]"), None)
    expect("field_of Pi", field_of("Sin[x]", "Pi*x"), None)
    # the producer over Q(i, sqrt 2): the review's C199 (sec 2x sin x), honest and forged
    hon = produce("Sec[2*x]*Sin[x]", "ArcTanh[Sqrt[2]*Cos[x]]/Sqrt[2]", 2)
    expect("producer accepts C199 over Q(i, sqrt 2)", hon["ok"], True)
    expect("producer rejects C199 with sqrt 2 -> -sqrt 2",
           produce("Sec[2*x]*Sin[x]", "-ArcTanh[Sqrt[2]*Cos[x]]/Sqrt[2]", 2)["ok"], False)
    expect("producer rejects C199 without the 1/sqrt 2",
           produce("Sec[2*x]*Sin[x]", "ArcTanh[Sqrt[2]*Cos[x]]", 2)["ok"], False)
    expect("producer rejects C199 over the wrong field (d = 3)",
           produce("Sec[2*x]*Sin[x]", "ArcTanh[Sqrt[2]*Cos[x]]/Sqrt[2]", 3)["ok"], False)
    expect("producer prints BQ.mk4 constants", "BQ.mk4" in hon["G_lean"], True)
    expect("producer leaves the field unset afterwards", TF.D, None)
    # the log-relation flag over Q(i, sqrt d): a true relation flagged; B-4.7.7-1380 (d = 195) not
    # flagged (sp.nsimplify had returned 0 for a nonzero value; exact evaluation since)
    expect("true relation log(sqrt2 sin x) - log(sin x) flagged",
           bool(produce("Sec[2*x]*Sin[x]", "ArcTanh[Sqrt[2]*Cos[x]]/Sqrt[2] + Log[Sqrt[2]*Sin[x]]"
                        " - Log[Sin[x]]", 2).get("log_relations")), True)
    expect("B-4.7.7-1380 produced (no spurious relation)",
           produce("Sec[x]^2/(11 - 5*Tan[x] + 5*Tan[x]^2)",
                   "(2*x)/Sqrt[195] - (2*ArcTan[(-5 + 10*Cos[x]^2 + 12*Cos[x]*Sin[x])/(10 + "
                   "Sqrt[195] + 12*Cos[x]^2 - 10*Cos[x]*Sin[x])])/Sqrt[195]", 195)["ok"], True)
    print(f"run_trig_corpus_bq selftest: {n} cases, {bad} failure(s)")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--par", type=int)
    ap.add_argument("--write-tests", action="store_true")
    ap.add_argument("--time-tests", action="store_true")
    ap.add_argument("--write-md", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return 1 if selftest() else 0
    if a.par:
        rc = par_run(a.par)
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
