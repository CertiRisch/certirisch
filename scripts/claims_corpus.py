#!/usr/bin/env python3
"""The display-claims check (`Outcome.claimsOk`, both directions; the lead, 2026-12-23) over a list of inputs.

Runs `BINARY EXPR --internal-claims` for each input (one line of JSON: claims_ok, route, verdict, display,
theorem_form, answer, proved_form, holds, notes), with a wall-clock limit per input, JOBS at a time. Prints a count
per route and every violation. Exit 0 when no answer violates the rule. Heavy: start it with scripts/heavy_run.sh.

Usage: claims_corpus.py BINARY INPUTS.txt [--jobs N] [--limit SECS] [--out FILE.jsonl]
"""
import json
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor


def one(binary, expr, limit):
    try:
        p = subprocess.run([binary, expr, "--internal-claims"], capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        return {"input": expr, "status": "timeout"}
    try:
        j = json.loads(p.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"input": expr, "status": "unreadable", "stderr": p.stderr[-300:]}
    j["input"] = expr
    # the claims rule, and every formula inside a sentence reading back to its tree (the lead, 2026-12-24)
    # "exactly as shown" needs the integrand as shown and the answer as displayed to read back (the reviewer's finding,
    # 2026-12-24: x^2^3 shown as x²³)
    exact = (j.get("holds") or "").startswith("Proved in Lean, exactly as shown")
    shown_ok = j.get("integrand_ok") is not False and j.get("answer_ok") is not False
    # a printed formula two common conventions read differently (the final review 3, 2026-12-24)
    unambiguous = not j.get("ambiguous")
    j["status"] = ("ok" if j.get("claims_ok") and j.get("sentences_ok", True) and (shown_ok or not exact) and unambiguous
                   else "VIOLATION")
    return j


def main(argv):
    if len(argv) < 3:
        print(__doc__)
        return 2
    binary, inputs = argv[1], argv[2]
    jobs = int(argv[argv.index("--jobs") + 1]) if "--jobs" in argv else 8
    limit = float(argv[argv.index("--limit") + 1]) if "--limit" in argv else 120
    out = argv[argv.index("--out") + 1] if "--out" in argv else None
    exprs = [l.rstrip("\n") for l in open(inputs) if l.strip()]
    with ThreadPoolExecutor(max_workers=min(jobs, 8)) as ex:
        res = list(ex.map(lambda e: one(binary, e, limit), exprs))
    if out:
        with open(out, "w") as f:
            for r in res:
                f.write(json.dumps(r, ensure_ascii=False) + "\n")
    by = Counter((r.get("route", "-"), r.get("verdict", "-"), r["status"]) for r in res)
    for k, v in sorted(by.items()):
        print(f"{v:6d}  {k[0]:14s} {k[1]:14s} {k[2]}")
    bad = [r for r in res if r["status"] == "VIOLATION"]
    for r in bad:
        print(f"VIOLATION {r.get('route')}: {r['input']}\n  display {r.get('display')}\n  theorem {r.get('theorem_form')}"
              f"\n  notes {r.get('notes')}")
    amb = [(r["input"], r.get("ambiguous")) for r in res if r.get("ambiguous")]
    print(f"ambiguous texts: {len(amb)}" + (f" (e.g. {amb[:5]})" if amb else ""))
    for key in ("integrand_ok", "answer_ok"):
        nots = [r["input"] for r in res if r.get(key) is False]
        print(f"{key} false: {len(nots)}" + (f" (e.g. {nots[:5]})" if nots else ""))
    print(f"claims: {len(res) - len(bad)} of {len(res)} ok; {len(bad)} violations; "
          f"{sum(r['status'] == 'timeout' for r in res)} timeouts")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
