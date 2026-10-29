"""Run the task-11 corpus through the compiled integrator and the kernel checker.

Usage (from the repository root, after `lake build corpus`):
    python3 scripts/run_corpus.py

For each integrand of corpus/rational.json:
 1. `.lake/build/bin/corpus NUM DEN` under a 60 s wall-clock limit and a 4 GB
    resident-memory limit (the integrator itself has no time limit; see the
    module docs of Risch/Rational/Integrate.lean). Outcome, wall time and peak
    RSS are recorded.
 2. For an `integral` answer, the certificate is re-checked by the Lean kernel:
    a file with `checkIntegral f c = true := by decide +kernel` is run with
    `lake env lean` under a 120 s limit. The kernel time is the file's wall
    time minus the median of three runs of a baseline file with the same
    imports and no theorem.
 3. Certificates whose kernel check takes at most 10 s go into
    Test/CorpusCertificates.lean, in corpus order, while the total stays at
    most 300 s (the CI budget).

Results: corpus/results.json (full) and corpus/results.csv (one row per
integrand). Uses only the Python standard library.
"""

import csv
import json
import os
import statistics
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CORPUS = ROOT / "corpus" / "rational.json"
EXE = ROOT / ".lake" / "build" / "bin" / "corpus"
WORK = Path(os.path.expanduser("~/scratch/corpus-run"))

PRODUCER_SECS = 60
PRODUCER_RSS_MB = 4096
KERNEL_SECS = 120
CI_PER_CERT_SECS = 10
CI_TOTAL_SECS = 300


def run_limited(cmd, secs, rss_mb=None, cwd=ROOT):
    """Run cmd; kill it after `secs` seconds or above `rss_mb` MB resident."""
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         text=True, start_new_session=True)
    t0 = time.monotonic()
    peak = 0
    status = "ok"
    while p.poll() is None:
        try:
            with open(f"/proc/{p.pid}/status") as fh:
                for line in fh:
                    if line.startswith("VmRSS:"):
                        peak = max(peak, int(line.split()[1]) // 1024)
        except FileNotFoundError:
            pass
        if time.monotonic() - t0 > secs:
            status = "timeout"
        elif rss_mb is not None and peak > rss_mb:
            status = "memory"
        if status != "ok":
            os.killpg(p.pid, 9)
            break
        time.sleep(0.05)
    out, err = p.communicate()
    return status, time.monotonic() - t0, peak, p.returncode, out, err


def lean_rat(s):
    if "/" in s:
        n, d = s.split("/")
        return f"({n}:ℚ)/{d}"
    return f"({s}:ℚ)"


def lean_poly(cs):
    return "ofArray #[" + ", ".join(lean_rat(c) for c in cs) + "]"


def cert_decls(tag, entry, res):
    f = (f"def f_{tag} : RatFn ℚ := ⟨{lean_poly(entry['num'])}, "
         f"{lean_poly(entry['den'])}, by decide +kernel⟩")
    logs = ", ".join(f"({lean_rat(l['c'])}, {lean_poly(l['G'])})" for l in res["logs"])
    c = (f"def c_{tag} : IntegralCert ℚ := ⟨⟨{lean_poly(res['vnum'])}, "
         f"{lean_poly(res['vden'])}, by decide +kernel⟩, [{logs}]⟩")
    thm = (f"theorem cert_{tag} : checkIntegral f_{tag} c_{tag} = true := by\n"
           f"  decide +kernel")
    return f"{f}\n{c}\n", thm


HEADER = """import Risch.Certificate.Checker

open CompPoly CPolynomial Risch
"""


def tag_of(ident):
    return ident.replace("-", "_").replace(".", "_")


def main():
    corpus = json.loads(CORPUS.read_text())
    WORK.mkdir(parents=True, exist_ok=True)
    assert EXE.exists(), "run `lake build corpus` first"

    # kernel baseline: same imports, no theorem
    base = WORK / "baseline.lean"
    base.write_text(HEADER + "\n#check checkIntegral\n")
    base_times = [run_limited(["lake", "env", "lean", str(base)], KERNEL_SECS)[1]
                  for _ in range(3)]
    baseline = statistics.median(base_times)

    results = []
    for e in corpus:
        status, secs, rss, rc, out, err = run_limited(
            [str(EXE), ",".join(e["num"]), ",".join(e["den"])], PRODUCER_SECS, PRODUCER_RSS_MB)
        r = {"id": e["id"], "expected": e["expected"], "producer_status": status,
             "producer_secs": round(secs, 3), "producer_rss_mb": rss}
        if status == "ok" and rc == 0:
            r["result"] = json.loads(out)
            r["outcome"] = r["result"]["outcome"]
        else:
            r["outcome"] = status if status != "ok" else f"error rc={rc}: {err.strip()[:200]}"
        if r["outcome"] == "integral":
            tag = tag_of(e["id"])
            decls, thm = cert_decls(tag, e, r["result"])
            path = WORK / f"cert_{tag}.lean"
            path.write_text(HEADER + "\n" + decls + "\n" + thm + "\n")
            kst, ksecs, _, krc, _, kerr = run_limited(
                ["lake", "env", "lean", str(path)], KERNEL_SECS)
            r["kernel_status"] = "ok" if (kst == "ok" and krc == 0) else (
                kst if kst != "ok" else f"error: {kerr.strip()[:200]}")
            r["kernel_secs"] = round(max(ksecs - baseline, 0.0), 2)
            r["_decls"], r["_thm"] = decls, thm
        results.append(r)
        print(e["id"], r["outcome"], r["producer_secs"], r.get("kernel_status", ""),
              r.get("kernel_secs", ""), flush=True)

    # the CI file: certificates <= 10 s, total <= 300 s
    chosen, total = [], 0.0
    for r in results:
        if r.get("kernel_status") == "ok" and r["kernel_secs"] <= CI_PER_CERT_SECS \
                and total + r["kernel_secs"] <= CI_TOTAL_SECS:
            chosen.append(r)
            total += r["kernel_secs"]
    lines = [
        "import Risch.Certificate.Checker", "",
        "/-!", "# Corpus certificates (task 11)", "",
        "Generated by `scripts/run_corpus.py` from `corpus/rational.json`: the",
        "`integral` answers of `integrateRational` whose kernel check takes at most",
        f"{CI_PER_CERT_SECS} s ({len(chosen)} certificates, about {total:.0f} s in total). "
        "Each is",
        "checked by `decide +kernel`; nothing here trusts the producer.",
        "-/", "",
        "namespace Risch.CorpusTest", "",
        "open CompPoly CPolynomial Risch", ""]
    for r in chosen:
        lines += [f"-- {r['id']}", r["_decls"], r["_thm"], ""]
    lines.append("end Risch.CorpusTest")
    (ROOT / "Test" / "CorpusCertificates.lean").write_text("\n".join(lines) + "\n")

    for r in results:
        r.pop("_decls", None)
        r.pop("_thm", None)
    meta = {"baseline_secs": round(baseline, 2), "ci_certificates": len(chosen),
            "ci_kernel_secs": round(total, 1)}
    (ROOT / "corpus" / "results.json").write_text(
        json.dumps({"meta": meta, "results": results}, indent=1) + "\n")
    with open(ROOT / "corpus" / "results.csv", "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["id", "expected", "outcome", "producer_secs", "producer_rss_mb",
                    "kernel_status", "kernel_secs"])
        for r in results:
            w.writerow([r["id"], r["expected"], r["outcome"], r["producer_secs"],
                        r["producer_rss_mb"], r.get("kernel_status", ""), r.get("kernel_secs", "")])
    print("baseline", meta)


if __name__ == "__main__":
    main()
