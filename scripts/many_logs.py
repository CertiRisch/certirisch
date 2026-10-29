"""Kernel time against the number of logarithms (ADR 0003 §6, open point).

Usage (from the repository root, after `lake build corpus`):
    python3 scripts/many_logs.py

For f = 1/((x-1)(x-2)...(x-n)), n = 5, 10, 15, 20, the answer is
sum_i c_i log(x - i) with c_i = (-1)^(n-i) / ((i-1)! (n-i)!), so the
certificate has n logarithms and v = 0.
 1. The producer (`.lake/build/bin/corpus`) runs under the corpus limits
    (60 s, 4 GB). Its certificate is used when it answers `integral`;
    otherwise the closed-form certificate above is used, and the row says so.
 2. The certificate is kernel-checked (`decide +kernel`, 300 s limit); kernel
    time is wall time minus the median of three import-only runs.
 3. Negative control: the same certificate with the sign of the first log
    coefficient flipped must be rejected by the kernel (nonzero exit).
Results: corpus/many_logs.csv. Uses only the Python standard library.
"""

import csv
import json
import statistics
from fractions import Fraction
from math import factorial
from pathlib import Path

from run_corpus import EXE, HEADER, PRODUCER_RSS_MB, PRODUCER_SECS, ROOT, WORK, cert_decls, \
    run_limited

NS = [5, 10, 15, 20]
KERNEL_SECS = 300


def product_coeffs(n):
    """Coefficients (low degree first) of (x - 1)(x - 2)...(x - n)."""
    cs = [1]
    for i in range(1, n + 1):
        cs = [(cs[k - 1] if k > 0 else 0) - i * (cs[k] if k < len(cs) else 0)
              for k in range(len(cs) + 1)]
    return cs


def closed_form(n):
    logs = [{"c": str(Fraction((-1) ** (n - i), factorial(i - 1) * factorial(n - i))),
             "G": [str(-i), "1"]} for i in range(1, n + 1)]
    return {"outcome": "integral", "vnum": ["0"], "vden": ["1"], "logs": logs}


def kernel(tag, entry, res, baseline):
    decls, thm = cert_decls(tag, entry, res)
    path = WORK / f"cert_{tag}.lean"
    path.write_text(HEADER + "\n" + decls + "\n" + thm + "\n")
    st, secs, rss, rc, _, _ = run_limited(["lake", "env", "lean", str(path)], KERNEL_SECS)
    ok = st == "ok" and rc == 0
    return ("ok" if ok else (st if st != "ok" else "rejected")), round(max(secs - baseline, 0), 2), rss


def main():
    WORK.mkdir(parents=True, exist_ok=True)
    base = WORK / "baseline.lean"
    base.write_text(HEADER + "\n#check checkIntegral\n")
    baseline = statistics.median(
        run_limited(["lake", "env", "lean", str(base)], KERNEL_SECS)[1] for _ in range(3))
    rows = []
    for n in NS:
        entry = {"num": ["1"], "den": [str(c) for c in product_coeffs(n)]}
        st, psecs, _, rc, out, _ = run_limited(
            [str(EXE), ",".join(entry["num"]), ",".join(entry["den"])],
            PRODUCER_SECS, PRODUCER_RSS_MB)
        outcome = json.loads(out)["outcome"] if st == "ok" and rc == 0 else st
        if outcome == "integral":
            res, source = json.loads(out), "producer"
        else:
            res, source = closed_form(n), "closed form"
        kst, ksecs, krss = kernel(f"many_{n}", entry, res, baseline)
        bad = json.loads(json.dumps(res))
        bad["logs"][0]["c"] = str(-Fraction(bad["logs"][0]["c"]))
        nst, nsecs, _ = kernel(f"many_{n}_bad", entry, bad, baseline)
        deg_l = sum(len(l["G"]) - 1 for l in res["logs"])
        row = {"n": n, "logs": len(res["logs"]), "deg_L": deg_l, "producer": outcome,
               "producer_secs": round(psecs, 2), "certificate": source,
               "kernel_status": kst, "kernel_secs": ksecs, "kernel_rss_mb": krss,
               "negative_control": nst, "negative_secs": nsecs}
        rows.append(row)
        print(row, flush=True)
    with open(ROOT / "corpus" / "many_logs.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    print("baseline", round(baseline, 2))


if __name__ == "__main__":
    main()
