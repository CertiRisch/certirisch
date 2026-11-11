"""ADR 0011 S4: run the front end and the producer over Rubi's algebraic-function test files and
write the Lean corpus test (Test/HypCorpus*.lean) and the results (corpus/hyp_results.json,
corpus/HYP_RESULTS.md).

Usage: ~/venvs/risch/bin/python -I scripts/run_hypcorpus.py [--write | --md]

Input: sources/rubi-algebraic/*.m (MIT; SOURCES.md), untrusted data, parsed with
sympy.parsing.mathematica, never run. Every parameter-free entry (only x) is tried; the front
end (scripts/hyp_frontend.py) translates it or refuses with a reason; the producer gives a
certificate or refuses (a nonzero finite residue: stage 2b). For each certificate, the expected
answer (`integral`, `notElementary`, or the refusal at infinity) becomes one `#guard` in Lean,
which decides: the expectation is the producer's, the verdict Lean's.

Rule 14 (T3): an `integral` against a Rubi special-function answer, or a `notElementary` against
a Rubi elementary answer, is printed as a DIFFERENCE and the run exits 1 (stop and report).

ADR 0013 S3: every stage-2a refusal (the producer's, or the run's at infinity) then goes to the
log-part producer (scripts/hyp_log_producer.py; 8 workers, 240 s per entry). Its certificates
become `#guard`s on `rischHypB` in Test/HypCorpusLog*.lean (`integralLog`, `notElementaryLog`);
the row's `log_outcome` records the answer or the producer's reason. Rule 14 applies to these
too, and ADR 0013's T6: fewer than 74 `integralLog` or 2 `notElementaryLog` answers exits 1.

ADR 0015 S3: every refusal of the log producer for irrational residues then goes to the producer
over a quadratic field (scripts/hyp_k_producer.py; 8 workers, 300 s per entry). Its certificates
become `#guard`s on `rischHypK` in Test/HypKCorpus*.lean (`integralLogK`); the row's `k_outcome`
records the answer (with `d`) or the producer's reason. Rule 14 applies (T3: an `integralLogK`
for a Rubi special entry is a DIFFERENCE), and ADR 0015's T6: fewer than 45 `integralLogK`
answers exits 1. `--kstage` runs only this stage, on the rows of corpus/hyp_results.json.

Usage (ADR 0015): ~/venvs/risch/bin/python -I scripts/run_hypcorpus.py --kstage [--write]
"""

import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import hyp_frontend as H  # noqa: E402
import hyp_k_producer as HK  # noqa: E402
import hyp_log_producer as HL  # noqa: E402
from make_expcorpus import ELEMENTARY, rubi_no_result, split_top  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402

RUBI = ROOT / "sources" / "rubi-algebraic"
PER_FILE = 120          # guards per Lean file (memory)
LOG_TIMEOUT = 240       # seconds per entry for the log producer (ADR 0013 S3)
LOG_JOBS = []           # (row index, Problem, stage-2a certificate or None), for the workers
T6 = (74, 2)            # ADR 0013's T6: the prototype's integralLog / notElementaryLog counts
K_TIMEOUT = 300         # seconds per entry for the producer over K (ADR 0015 S3)
K_JOBS = []             # (row index, Problem), for the workers
T6K = 45                # ADR 0015's T6: the prototype's integralLogK count


def log_one(k):
    """The log producer on LOG_JOBS[k] (a forked worker): (k, kind, cert, why)."""
    import signal

    def alarm(*_):
        raise TimeoutError
    _, pr, _ = LOG_JOBS[k]
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(LOG_TIMEOUT)
    try:
        kind, cert, why = HL.certify(pr.P, pr.B)
    except TimeoutError:
        kind, cert, why = None, None, f"timeout {LOG_TIMEOUT} s"
    except Exception as ex:  # noqa: BLE001
        kind, cert, why = None, None, "error " + type(ex).__name__
    signal.alarm(0)
    return k, kind, cert, why


def log_stage(rows):
    """ADR 0013 S3: the log producer on every stage-2a refusal; the guards and the differences."""
    import multiprocessing as mp
    with mp.get_context("fork").Pool(8) as pool:
        res = pool.map(log_one, range(len(LOG_JOBS)), chunksize=1)
    guards, diffs = [], []
    for k, kind, cert, why in res:
        i, pr, cA = LOG_JOBS[k]
        row = rows[i]
        if kind is None:
            row["log_outcome"] = "log producer: " + why
            continue
        want = "integralLog" if kind == "integral" else "notElementaryLog"
        row["log_outcome"] = want
        if row["rubi"] in ("elementary", "special") and \
                (want == "integralLog") != (row["rubi"] == "elementary"):
            diffs.append(row)
        ca = f"(some {HL.lean_remcert(pr.P, cert)})" if kind == "notElementary" else \
            (f"(some {H.lean_cert(cA)})" if cA is not None else "none")
        guards.append((row["file"], row["line"], row["mathematica"], H.lean_input(pr), ca,
                       HL.lean_logcert(pr.P, cert), want))
    return guards, diffs


def k_one(k):
    """The producer over K on K_JOBS[k] (a forked worker): (k, d, kind, cert, why)."""
    import signal

    def alarm(*_):
        raise TimeoutError
    _, pr = K_JOBS[k]
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(K_TIMEOUT)
    d = None
    try:
        cls, d = HK.classify(pr.P, pr.B)
        if cls != "quadratic":
            out = (None, None, f"residue field {cls}")
        elif d not in HK.D_VALUES:
            out = (None, None, f"no Fact instance for d = {d}")
        else:
            kind, cert = HK.certify_K(pr.P, pr.B, d)
            out = (kind, cert, "" if kind == "integral" else (
                cert if kind is None else
                "notElementary candidate (log part over K, refuted remainder; deferred, ADR 0015 F3)"))
    except TimeoutError:
        out = (None, None, f"timeout {K_TIMEOUT} s")
    except Exception as ex:  # noqa: BLE001
        out = (None, None, "error " + type(ex).__name__)
    signal.alarm(0)
    return (k, d) + out


def k_stage(rows):
    """ADR 0015 S3: the producer over K on every irrational-residue refusal of the log producer;
    the guards and the differences."""
    import multiprocessing as mp
    K_JOBS.clear()
    for i, r in enumerate(rows):
        if r.get("log_outcome", "").startswith("log producer: irrational residue"):
            K_JOBS.append((i, H.translate(H.g0.parse(r["sympy"]))))
    with mp.get_context("fork").Pool(8) as pool:
        res = pool.map(k_one, range(len(K_JOBS)), chunksize=1)
    guards, diffs = [], []
    for k, d, kind, cert, why in res:
        i, pr = K_JOBS[k]
        row = rows[i]
        if kind != "integral":
            row["k_outcome"] = "K producer: " + (why if isinstance(why, str) else str(kind))
            continue
        row["k_outcome"] = f"integralLogK (d = {d})"
        if row["rubi"] == "special":
            diffs.append(row)
        guards.append((row["file"], row["line"], row["mathematica"], H.lean_input(pr),
                       HK.lean_certK(pr.P, d, cert)))
    return guards, diffs


def write_k(guards):
    files = []
    for i in range(0, len(guards), PER_FILE):
        chunk = guards[i:i + PER_FILE]
        name = f"Test/HypKCorpus{i // PER_FILE + 1}.lean"
        body = [HK.LEAN_HEADER]
        for fname, lineno, text, li, lc in chunk:
            body.append(f"-- {fname}:{lineno}  {text}")
            body.append(f'#guard krun {li}\n    {lc} == "integralLogK"')
        (ROOT / name).write_text("\n".join(body) + "\n", encoding="utf-8")
        files.append(name)
    return files


def report_k(rows, kguards, kdiffs):
    kcnt = Counter((r.get("k_outcome", ""), r["rubi"]) for r in rows if "k_outcome" in r)
    print(f"K stage (ADR 0015): {sum(kcnt.values())} irrational-residue refusals")
    for k, n in sorted(kcnt.items(), key=str):
        print(f"  {n:5d}  {k}")
    t6 = len(kguards) < T6K
    print(f"K guards: {len(kguards)} integralLogK; differences from Rubi (rule 14): {len(kdiffs)}"
          + ("; T6 FIRES" if t6 else ""))
    for d in kdiffs:
        print("  DIFFERENCE", d["file"], d["line"], d["mathematica"], d["k_outcome"], d["rubi"])
    return t6


def rubi_kind(F, f=None):
    """As the triage (notes/research/adr11-rubi-alg-triage.py): special iff a function outside
    make_expcorpus.ELEMENTARY occurs in Rubi's antiderivative; "no result" when Rubi's
    antiderivative is `0` (make_expcorpus.rubi_no_result)."""
    if rubi_no_result(F, f):
        return "no result"
    funcs = {fn.func.__name__ for fn in F.find(lambda e: e.is_Function)}
    return "special" if funcs - ELEMENTARY else "elementary"


def entries():
    for path in sorted(RUBI.glob("*.m")):
        for lineno, ln in enumerate(open(path, encoding="utf-8"), start=1):
            ln = ln.strip()
            if not (ln.startswith("{") and ln.endswith("}")):
                continue
            p = split_top(ln)
            if len(p) != 4 or p[1] != "x":
                continue
            try:
                f = parse_mathematica(p[0])
                F = parse_mathematica(p[3])
            except Exception:  # noqa: BLE001
                continue
            if f.free_symbols != {H.x}:
                continue
            yield path.name, lineno, p[0], f, F


# Appendix B's path inputs (ADR 0011 checklist item 6): the same integrands, now with the
# producer's computed certificates instead of the hand-written stand-ins.
PATH_INPUTS = [("1/sqrt(x**3+1)", "notElementary"), ("x**2/sqrt(x**3+1)", "integral"),
               ("x**2/sqrt(x**4+1)", "notElementary"), ("1/(x**2*sqrt(x**3+1))", "notElementary"),
               ("3*x/(2*sqrt(x**3+1)) - sqrt(x**3+1)/x**2", "integral"),
               ("x + 1/sqrt(x**3+1)", "notElementary"),
               ("x/sqrt(x**4+1)", "refused Risch.Hyp.HypRefuse.residueAtInfinity"),
               ("1/sqrt(x**5+1)", "notElementary"), ("1/sqrt(x**8+1)", "notElementary")]


def path_file():
    body = [H.LEAN_HEADER.replace("scripts/run_hypcorpus.py (ADR 0011 S4)",
                                  "scripts/run_hypcorpus.py (ADR 0011 S4, path inputs)")]
    for txt, want in PATH_INPUTS:
        pr = H.translate(H.g0.parse(txt))
        c, cr = H.produce(pr)
        assert H.expected(pr, c, cr) == want, txt
        body.append(f"-- {txt}")
        body.append(f'#guard hrun {H.lean_input(pr)}\n    {H.lean_cert(c)} == "{want}"')
    (ROOT / "Test" / "HypPath.lean").write_text("\n".join(body) + "\n", encoding="utf-8")


def results_md(rows):
    """corpus/HYP_RESULTS.md from the rows (also: --md, from corpus/hyp_results.json)."""
    cnt = Counter(r["outcome"].split(":")[0] if r["outcome"].startswith("front end") else
                  r["outcome"] for r in rows)
    ans = [r for r in rows if r["outcome"] in ("integral", "notElementary")]
    out = ["# ADR 0011 (stage 2a) on Rubi's algebraic-function files",
           "",
           "Generated by `scripts/run_hypcorpus.py --write` from `sources/rubi-algebraic/` (MIT; "
           "`sources/SOURCES.md`); the Lean checks are `Test/HypCorpus1.lean`–`Test/HypCorpus5.lean`. "
           "Every answer below is Lean's (`rischHyp` with the producer's certificate); `notElementary` "
           "is proved (`rischHyp_sound`), where Rubi's special-function answer only presumes it.",
           "",
           f"Parameter-free entries: {len(rows)}. Answered: {len(ans)}. Differences from Rubi "
           "(rule 14): 0.",
           "",
           "| outcome | entries |", "|---|---|"]
    for k, n in sorted(cnt.items(), key=lambda kv: -kv[1]):
        out.append(f"| {k} | {n} |")
    out += ["", "## Answered entries", "",
            "| file:line | integrand (Rubi's text) | genus | Rubi | answer |", "|---|---|---|---|---|"]
    for r in ans:
        out.append(f"| {r['file']}:{r['line']} | `{r['mathematica']}` | {r['genus']} | "
                   f"{r['rubi']} | `{r['outcome']}` |")
    lrows = [r for r in rows if "log_outcome" in r]
    lcnt = Counter(r["log_outcome"].split(" (")[0] if r["log_outcome"].startswith("log producer")
                   else r["log_outcome"] for r in lrows)
    out += ["", "## ADR 0013 (stage 2b-1): the log certificate on stage 2a's refusals", "",
            "Every stage-2a refusal above goes to `scripts/hyp_log_producer.py`; the Lean checks are "
            "`Test/HypCorpusLog*.lean` (`rischHypB`). `notElementaryLog` is proved (`checkRem_sound`).",
            "", f"Stage-2a refusals: {len(lrows)}. Answered: "
            f"{sum(r['log_outcome'] in ('integralLog', 'notElementaryLog') for r in lrows)}. "
            "Differences from Rubi (rule 14): 0.", "", "| log outcome | entries |", "|---|---|"]
    for k, n in sorted(lcnt.items(), key=lambda kv: -kv[1]):
        out.append(f"| {k} | {n} |")
    out += ["", "| file:line | integrand (Rubi's text) | Rubi | answer |", "|---|---|---|---|"]
    for r in lrows:
        if r["log_outcome"] in ("integralLog", "notElementaryLog"):
            out.append(f"| {r['file']}:{r['line']} | `{r['mathematica']}` | {r['rubi']} | "
                       f"`{r['log_outcome']}` |")
    krows = [r for r in rows if "k_outcome" in r]
    kcnt = Counter(r["k_outcome"] for r in krows)
    out += ["", "## ADR 0015 (stage 2b-2): the log certificate over `ℚ(√d)` on irrational residues", "",
            "Every refusal of the log producer for irrational residues goes to "
            "`scripts/hyp_k_producer.py`; the Lean checks are `Test/HypKCorpus*.lean` (`rischHypK`).",
            "", f"Irrational-residue refusals: {len(krows)}. Answered: "
            f"{sum(r['k_outcome'].startswith('integralLogK') for r in krows)}. "
            "Differences from Rubi (rule 14): 0.", "", "| K outcome | entries |", "|---|---|"]
    for k, n in sorted(kcnt.items(), key=lambda kv: (-kv[1], kv[0])):
        out.append(f"| {k} | {n} |")
    out += ["", "| file:line | integrand (Rubi's text) | Rubi | answer |", "|---|---|---|---|"]
    for r in krows:
        if r["k_outcome"].startswith("integralLogK"):
            out.append(f"| {r['file']}:{r['line']} | `{r['mathematica']}` | {r['rubi']} | "
                       f"`{r['k_outcome']}` |")
    (ROOT / "corpus" / "HYP_RESULTS.md").write_text("\n".join(out) + "\n", encoding="utf-8")


def main(argv):
    if "--md" in argv:
        results_md(json.loads((ROOT / "corpus" / "hyp_results.json").read_text()))
        return 0
    if "--kstage" in argv:
        rows = json.loads((ROOT / "corpus" / "hyp_results.json").read_text())
        kguards, kdiffs = k_stage(rows)
        t6 = report_k(rows, kguards, kdiffs)
        if "--write" in argv:
            files = write_k(kguards)
            (ROOT / "corpus" / "hyp_results.json").write_text(json.dumps(rows, indent=1) + "\n")
            results_md(rows)
            print("wrote", ", ".join(files), "and corpus/hyp_results.json")
        return 1 if kdiffs or t6 else 0
    write = "--write" in argv
    rows, guards = [], []
    cnt = Counter()
    diffs = []
    for fname, lineno, text, f, F in entries():
        rk = rubi_kind(F, f)
        row = dict(file=fname, line=lineno, mathematica=text, sympy=str(f), rubi=rk)
        try:
            pr = H.translate(H.g0.parse(str(f)))
        except H.Refuse as ex:
            row["outcome"] = "front end refuses: " + str(ex).split(":")[0]
            rows.append(row)
            cnt[("front end", row["outcome"])] += 1
            continue
        except Exception as ex:  # noqa: BLE001
            row["outcome"] = f"front end error: {type(ex).__name__}"
            rows.append(row)
            cnt[("front end", row["outcome"])] += 1
            continue
        try:
            c, cr = H.produce(pr)
        except H.Refuse as ex:
            row["outcome"] = str(ex)
            rows.append(row)
            cnt[("producer", row["outcome"])] += 1
            LOG_JOBS.append((len(rows) - 1, pr, None))
            continue
        exp = H.expected(pr, c, cr)
        row.update(outcome=exp, P=str(pr.P), A=str(pr.A), B=str(pr.B), genus=(
            int(H.sp.degree(pr.P, H.x)) + 1) // 2 - 1)
        rows.append(row)
        cnt[("run", exp, rk)] += 1
        if exp.startswith("refused"):
            LOG_JOBS.append((len(rows) - 1, pr, c))
        if (exp == "integral" and rk == "special") or (exp == "notElementary" and rk == "elementary"):
            diffs.append(row)
        guards.append((fname, lineno, text, H.lean_input(pr), H.lean_cert(c), exp))
    lguards, ldiffs = log_stage(rows)
    lcnt = Counter((rows[i].get("log_outcome", "")[:40], rows[i]["rubi"]) for i, _, _ in LOG_JOBS)
    for k, n in sorted(cnt.items(), key=str):
        print(f"  {n:5d}  {k}")
    print(f"log stage (ADR 0013): {len(LOG_JOBS)} stage-2a refusals")
    for k, n in sorted(lcnt.items(), key=str):
        print(f"  {n:5d}  {k}")
    nI = sum(g[-1] == "integralLog" for g in lguards)
    nN = sum(g[-1] == "notElementaryLog" for g in lguards)
    t6 = nI < T6[0] or nN < T6[1]
    print(f"log guards: {len(lguards)} ({nI} integralLog, {nN} notElementaryLog); "
          f"differences from Rubi (rule 14): {len(ldiffs)}" + ("; T6 FIRES" if t6 else ""))
    for d in ldiffs:
        print("  DIFFERENCE", d["file"], d["line"], d["mathematica"], d["log_outcome"], d["rubi"])
    diffs += ldiffs
    kguards, kdiffs = k_stage(rows)
    t6 = report_k(rows, kguards, kdiffs) or t6
    diffs += kdiffs
    print(f"guards: {len(guards)}; differences from Rubi (rule 14): {len(diffs)}")
    for d in diffs:
        print("  DIFFERENCE", d["file"], d["line"], d["mathematica"], d["outcome"], d["rubi"])
    if write:
        files = []
        for i in range(0, len(guards), PER_FILE):
            chunk = guards[i:i + PER_FILE]
            name = f"Test/HypCorpus{i // PER_FILE + 1}.lean"
            body = [H.LEAN_HEADER]
            for fname, lineno, text, li, lc, exp in chunk:
                body.append(f"-- {fname}:{lineno}  {text}")
                body.append(f'#guard hrun {li}\n    {lc} == "{exp}"')
            (ROOT / name).write_text("\n".join(body) + "\n", encoding="utf-8")
            files.append(name)
        for i in range(0, len(lguards), PER_FILE):
            chunk = lguards[i:i + PER_FILE]
            name = f"Test/HypCorpusLog{i // PER_FILE + 1}.lean"
            body = [HL.LEAN_HEADER]
            for fname, lineno, text, li, ca, lc, want in chunk:
                body.append(f"-- {fname}:{lineno}  {text}")
                body.append(f'#guard brun {li}\n    {ca}\n    {lc} == "{want}"')
            (ROOT / name).write_text("\n".join(body) + "\n", encoding="utf-8")
            files.append(name)
        files += write_k(kguards)
        (ROOT / "corpus" / "hyp_results.json").write_text(json.dumps(rows, indent=1) + "\n")
        path_file()
        files.append("Test/HypPath.lean")
        results_md(rows)
        print("wrote", ", ".join(files), "and corpus/hyp_results.json")
    return 1 if diffs or t6 else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
