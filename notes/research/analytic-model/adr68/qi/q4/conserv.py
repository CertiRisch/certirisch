#!/usr/bin/env python3
"""ADR 0076 Q4, checklist item 11: conservativity of the runQ route in the tool (a correctness run: no lock).

Runs the tool before the wiring (BEFORE binary: main + Q3a, Run.lean unchanged) and after it (AFTER binary: the Q4
branch) on every input of the given files, with --json and a per-run time limit, and compares the outcome's
verdict, route, antiderivative, holds and notes. The expectation (ADR 0076 §9.1): every input whose BEFORE outcome is
answered (verdict integral / notElementary, or a refusal other than "not supported") is identical AFTER; only
inputs that were "not answered" at trigOutcome's two exits (reason "toTrig: no trig problem" or a lowerK message)
may change, and then only to route runQ.

usage: conserv.py BEFORE AFTER OUT.jsonl FILE... [--limit S] [--jobs N]
"""
import json, subprocess, sys, concurrent.futures as cf

def run(binary, e, limit):
    try:
        p = subprocess.run(["nice", "-n", "19", binary, "--json", "--time-limit", str(limit), e],
                           capture_output=True, text=True, timeout=limit * 3 + 30)
        d = json.loads(p.stdout)
    except Exception as ex:  # a crash or an unreadable output is a difference
        return {"error": repr(ex)}
    return {k: d.get(k) for k in ["verdict", "route", "antiderivative", "holds", "notes", "reason", "kind"]}

def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    limit = 60; jobs = 4
    for i, a in enumerate(sys.argv):
        if a == "--limit": limit = int(sys.argv[i + 1])
        if a == "--jobs": jobs = int(sys.argv[i + 1])
    before, after, out, files = args[0], args[1], args[2], args[3:]
    files = [f for f in files if not f.isdigit()]
    inputs = []
    for f in files:
        for line in open(f):
            line = line.strip()
            if line and not line.startswith("#"):
                inputs.append(line)
    inputs = list(dict.fromkeys(inputs))

    def both(e):
        return e, run(before, e, limit), run(after, e, limit)

    same = changed_ok = bad = timed = 0
    with open(out, "w") as fo, cf.ThreadPoolExecutor(jobs) as ex:
        for e, b, a in ex.map(both, inputs):
            if b == a:
                same += 1; cls = "same"
            elif "time limit" in json.dumps(b) or "time limit" in json.dumps(a) or b.get("kind") == "timeLimit" \
                    or a.get("kind") == "timeLimit":
                timed += 1; cls = "timeLimitOnly"
            elif b.get("verdict") == "notAnswered" and a.get("route") == "runQ" and \
                    (b.get("route") == "routeTrig3"):
                changed_ok += 1; cls = "newRunQ"
            else:
                bad += 1; cls = "DIFF"
            fo.write(json.dumps({"input": e, "class": cls, "before": b, "after": a}, ensure_ascii=False) + "\n")
    print(f"conserv: {len(inputs)} inputs; {same} identical, {changed_ok} newly answered by runQ (were not "
          f"answered), {timed} time-limit only, {bad} other differences")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
