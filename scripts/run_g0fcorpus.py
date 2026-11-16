"""ADR 0031 (G0-F), F5: corpus reach through the Lean entry point `runG0F`.

Usage:
    ~/venvs/risch/bin/python -I scripts/run_g0fcorpus.py [--write] [--write-test] [--no-lock]
        [--only LINE,...]

1. Entries: corpus/g0f_entries.json, the 71 genus-0 entries of sources/rubi-algebraic/*.m (the
   integration spike's triage, spike/gc-integrate; each text is checked against its source line
   here), with untrusted parametrization hints for the producer.
2. The producer (scripts/g0f_producer.py, untrusted) runs on each entry **in its own process
   under proclimit (600 s, 6 GB; ADR 0031 T7)**. A produced entry gets a `G0FInput` and a
   certificate as Lean text.
3. One Lean file (written under ~/scratch/g0fcorpus/, rule 8) holds every produced entry and
   prints `runG0F`'s tag, `checkG0F`, and the input as Lean holds it (`RExpr.toMath`); it runs
   under proclimit too (1,800 s, 6 GB; T7).
4. The source control (review M-2, re-review N-3): each printed input is compared numerically
   with the Rubi text at ten complex points, every quadrant (principal branches, mpmath, 30
   digits). Its controls (corpus/g0f_srcctl.json), printed through Lean like the entries:
   branch-combining forgeries and a perturbation must be flagged, same-function rewrites must
   agree.
5. **Stops (exit 1) before writing anything** on: an entry whose text is not at its source line;
   a produced entry whose answer is not `integral` or whose `checkG0F` is false; an entry or
   control whose source check is not as expected; a producer outcome outside `EXPECTED`; reach
   below 60 (T4); more than 5 producer failures other than 1833 (T6).
6. With --write: corpus/g0f_results.json and corpus/G0F_RESULTS.md. With --write-test:
   Test/G0FCorpus.lean, one `checkG0F` and one tag `#guard` per answered entry, and the
   Lean-level negative controls: forgeries near an honest certificate (one field of every factor
   perturbed: F, X, W, the coordinate map), each `certificateRejected` (checklist item 12).

Load-sensitive: takes the gate lock (proclimit.gate_lock), with its own limits inside, since its
recorded times are measurements. --no-lock is the correctness mode (CLAUDE.md rule 12: only timing
measurements take the gate lock); scripts/test_run_g0fcorpus.py uses it, so the self-test runs
inside fullsuite.sh, which already holds the lock.
"""

import argparse
import json
import re
import sys
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proclimit  # noqa: E402

ENTRIES = ROOT / "corpus" / "g0f_entries.json"
SRCCTL = ROOT / "corpus" / "g0f_srcctl.json"
RUBI = ROOT / "sources" / "rubi-algebraic"
RESULTS_JSON = ROOT / "corpus" / "g0f_results.json"
RESULTS_MD = ROOT / "corpus" / "G0F_RESULTS.md"
TEST_FILE = ROOT / "Test" / "G0FCorpus.lean"
WORK = Path.home() / "scratch" / "g0fcorpus"
PROD_SECS, PROD_MB = 600, 6144
LEAN_SECS, LEAN_MB = 1800, 6144

# ADR 0031 §7: the producer outcomes the signed-off reach measurement found. 1833 is out of scope
# (non-birational, the lead's answer); 1714 and 3982 exceed the producer's limits.
NOT_PRODUCED = {1833: "producer refuses", 1714: "producer timeout", 3982: "producer memory"}
MIN_REACH = 60          # T4
MAX_PRODUCER_FAIL = 5   # T6 (other than 1833)


def lean_header():
    import g0q_frontend as G
    hdr = G.LEAN_HEADER
    return hdr + "\nopen Risch.G0F\n"


def produce(entries):
    rows, blocks = [], []
    for e in entries:
        row = {"file": e["file"], "line": e["line"], "integrand": e["integrand"]}
        name = f"E{e['line']}"
        st, secs, rss, rc, out, err = proclimit.run_limited(
            [sys.executable, "-I", str(ROOT / "scripts" / "g0f_produce_one.py"), name,
             e["integrand"], json.dumps(e["phis"])], PROD_SECS, PROD_MB, cwd=ROOT)
        row["producer_secs"], row["producer_peak_mb"] = round(secs, 1), round(rss)
        if st != "ok":
            row["status"] = f"producer {st} ({PROD_SECS} s, {PROD_MB} MB)"
        elif rc != 0 or not out.strip():
            row["status"] = f"producer crash: {err.strip()[-150:]}"
        else:
            o = json.loads(out.strip().splitlines()[-1])
            row["status"] = o["status"]
            if o["status"] == "produced":
                row.update(nodes=o["nodes"], invs=o["invs"], factors=o["factors"])
                blocks.append((e, name, o["lean"]))
        rows.append(row)
        print(e["line"], row["status"][:80], row["producer_secs"], row["producer_peak_mb"],
              file=sys.stderr, flush=True)
    return rows, blocks


def lean_text(blocks, ctl):
    out = [lean_header(), "namespace Risch.G0F.Corpus", ""]
    for e, name, lean in blocks:
        out += [f"-- {e['file']}:{e['line']}  {e['integrand']}", lean,
                f'#eval IO.println s!"RES {e["line"]} {{(runG0F (fun _ => some {name}C) {name}I).tag}} '
                f'{{checkG0F {name}I {name}C}}"',
                f'#eval IO.println s!"SRC {e["line"]} {{{name}I.f.toMath {name}I.nodes}}"', ""]
    for key, f, nodes, _ref, _exp in ctl:
        out.append(f'#eval IO.println s!"SRC {key} {{(RExpr.toMath {f} {nodes})}}"')
    out += ["", "end Risch.G0F.Corpus", ""]
    return "\n".join(out)


def src_check(lines, entries, ctl):
    """The source control: {key: True/False} (agrees with the reference at all ten points)."""
    import mpmath as mp
    import sympy as sp
    from sympy.parsing.mathematica import parse_mathematica
    mp.mp.dps = 30
    x = sp.Symbol("x")
    pts = [mp.mpc("0.37", "0.21"), mp.mpc("1.9", "0.45"), mp.mpc("-0.6", "0.8"),
           mp.mpc("2.7", "-1.3"), mp.mpc("0.11", "-0.07"), mp.mpc("-3.1", "-0.4"),
           mp.mpc("-1.7", "1.1"), mp.mpc("-0.8", "-1.9"), mp.mpc("1.4", "-2.2"),
           mp.mpc("0.9", "2.6")]
    ref = {str(e["line"]): e["integrand"] for e in entries}
    ref.update({k: r for k, _f, _n, r, _x in ctl})

    def val(ex, z):
        return mp.mpc(sp.lambdify(x, ex, modules="mpmath")(z))

    res = {}
    for key, text in lines:
        a, b = parse_mathematica(text), parse_mathematica(ref[key])
        res[key] = all(abs(val(a, z) - val(b, z)) <= mp.mpf("1e-20") * max(1, abs(val(b, z)))
                       for z in pts)
    return res


def test_text(blocks):
    out = [lean_header().replace("import Risch\n", "import Risch\n\n"
           "/-! ADR 0031 (G0-F), F5: the corpus entries `runG0F` answers, generated by\n"
           "`scripts/run_g0fcorpus.py --write-test` (do not edit by hand). Per entry: the certificate\n"
           "passes `checkG0F`, and `runG0F` with it answers `integral`. Then the Lean-level negative\n"
           "controls: forgeries near an honest certificate (F, X, W or the coordinate map perturbed) are\n"
           "each refused; and no certificate is `noCertificate`. -/\n", 1),
           "namespace Risch.G0F.Corpus", ""]
    names = []
    for e, name, lean in blocks:
        out += [f"-- {e['file']}:{e['line']}  {e['integrand']}", lean,
                f"#guard checkG0F {name}I {name}C",
                f'#guard (runG0F (fun _ => some {name}C) {name}I).tag == "integral"', ""]
        names.append(name)
    a = names[0]
    out += ["/-! Negative controls (rules 9, 9b, checklist item 12): forgeries near the honest",
            f"certificate `{a}C` (which passes above), each changing one field of every factor so",
            "that a checked condition is genuinely false. -/", "",
            "def perturb (c : G0FCert) (g : Factor → Factor) : G0FCert := ⟨c.invs, c.factors.map g⟩",
            "-- F's constant coefficient plus 1: F(X, W) = 0 fails, and F no longer annihilates",
            f'#guard (runG0F (fun _ => some (perturb {a}C fun fa =>',
            '  { fa with F := (fa.F.headD 0 + 1) :: fa.F.tail })) ' + f'{a}I).tag == "refused:certificateRejected"',
            "-- X plus 1: F(X, W) = 0 fails",
            f'#guard (runG0F (fun _ => some (perturb {a}C fun fa => {{ fa with X := fa.X + 1 }})) {a}I).tag ==',
            '  "refused:certificateRejected"',
            "-- W plus 1: F(X, W) = 0 fails",
            f'#guard (runG0F (fun _ => some (perturb {a}C fun fa => {{ fa with W := fa.W + 1 }})) {a}I).tag ==',
            '  "refused:certificateRejected"',
            "-- the coordinate map plus 1: coord(X, W) = s fails",
            f'#guard (runG0F (fun _ => some (perturb {a}C fun fa =>',
            '  { fa with coord := (fa.coord.headD 0 + 1) :: fa.coord.tail })) ' + f'{a}I).tag ==',
            '  "refused:certificateRejected"',
            "-- (a path test, not a forgery) no certificate",
            f'#guard (runG0F (fun _ => none) {a}I).tag == "refused:noCertificate"',
            "", "end Risch.G0F.Corpus", ""]
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--write-test", action="store_true")
    ap.add_argument("--no-lock", action="store_true")
    ap.add_argument("--only")
    ap.add_argument("--entries", default=str(ENTRIES), help="(self-test fixtures only)")
    ap.add_argument("--srcctl", default=str(SRCCTL), help="(self-test fixtures only)")
    args = ap.parse_args()
    fixtures = args.entries != str(ENTRIES) or args.srcctl != str(SRCCTL)
    proclimit.gate_lock("run_g0fcorpus", take=not args.no_lock)
    entries = json.loads(Path(args.entries).read_text())
    ctl = json.loads(Path(args.srcctl).read_text())
    problems = []
    for e in entries:
        sf = RUBI / e["file"]
        src = sf.read_text().splitlines() if sf.is_file() else []
        if not (0 < e["line"] <= len(src) and e["integrand"] in src[e["line"] - 1]):
            problems.append(f"{e['line']}: text not at {e['file']}:{e['line']}")
    if args.only:
        keep = set(args.only.split(","))
        entries = [e for e in entries if str(e["line"]) in keep]
    t0 = time.time()
    rows, blocks = produce(entries)
    WORK.mkdir(parents=True, exist_ok=True)
    lf = WORK / "G0FCorpusRun.lean"
    lf.write_text(lean_text(blocks, ctl))
    st, secs, rss, rc, out, err = proclimit.run_limited(
        ["lake", "env", "lean", str(lf)], LEAN_SECS, LEAN_MB, cwd=ROOT)
    lean_run = {"status": st, "secs": round(secs, 1), "peak_mb": round(rss), "rc": rc}
    print("lean run:", lean_run, file=sys.stderr)
    if st != "ok" or rc != 0:
        print((out + err)[-3000:], file=sys.stderr)
        problems.append(f"Lean run: {lean_run}")
    res = {m.group(1): (m.group(2), m.group(3))
           for m in re.finditer(r"^RES (\d+) (\S+) (\S+)$", out, re.M)}
    srcl = [(m.group(1), m.group(2)) for m in re.finditer(r"^SRC (\S+) (.*)$", out, re.M)]
    sc = src_check(srcl, json.loads(Path(args.entries).read_text()), ctl) if srcl else {}
    for row in rows:
        k = str(row["line"])
        if row["status"] == "produced":
            tag, chk = res.get(k, (None, None))
            row["answer"], row["checkG0F"], row["source_agrees"] = tag, chk == "true", sc.get(k)
            if tag != "integral" or chk != "true":
                problems.append(f"{k}: answer {tag}, checkG0F {chk}")
            if sc.get(k) is not True:
                problems.append(f"{k}: source check {sc.get(k)}")
        else:
            exp = NOT_PRODUCED.get(row["line"])
            if exp is None or not row["status"].startswith(exp):
                problems.append(f"{k}: {row['status']} (expected {exp or 'produced'})")
    for key, _f, _n, _r, exp in ctl:
        if sc.get(key) is not (exp == "agree"):
            problems.append(f"control {key}: source check {sc.get(key)}, expected {exp}")
    answered = sum(r.get("answer") == "integral" for r in rows)
    fails = sum(r["status"] != "produced" and r["line"] != 1833 for r in rows)
    if not args.only:
        if answered < MIN_REACH:
            problems.append(f"T4: reach {answered} < {MIN_REACH}")
        if fails > MAX_PRODUCER_FAIL:
            problems.append(f"T6: {fails} producer failures other than 1833")
    summary = {"entries": len(rows), "integral": answered,
               "statuses": dict(Counter(r["status"].split(" (")[0].split(":")[0] for r in rows)),
               "controls_as_expected": sum(sc.get(k) is (x == "agree") for k, _f, _n, _r, x in ctl),
               "controls": len(ctl), "lean_run": lean_run, "total_secs": round(time.time() - t0)}
    print(json.dumps(summary), flush=True)
    if problems:
        print("STOP:\n  " + "\n  ".join(problems), file=sys.stderr)
        return 1
    if fixtures:
        return 0
    if args.write and not args.only:
        RESULTS_JSON.write_text(json.dumps({"summary": summary, "entries": rows}, indent=1,
                                           ensure_ascii=False) + "\n")
        md = ["# G0-F corpus results (ADR 0031)", "",
              "Generated by `scripts/run_g0fcorpus.py --write` (do not edit by hand). The 71 genus-0",
              "entries of `sources/rubi-algebraic` (the integration spike's triage), through",
              "`runG0F` with the untrusted producer's certificate; each input printed by Lean and",
              "compared with the Rubi text at ten complex points.", "",
              f"- **integral: {answered} of {len(rows)}**; producer outcomes: {summary['statuses']}",
              f"- source check: every answered entry agrees; controls as expected: "
              f"{summary['controls_as_expected']} of {summary['controls']}",
              f"- Lean run: {lean_run['secs']} s, peak {lean_run['peak_mb']} MB (`lake` and `lean`)",
              "", "| file | line | integrand | outcome | factors (deg, path) | producer s | MB |",
              "|---|---|---|---|---|---|---|"]
        for r in rows:
            md.append(f"| {r['file']} | {r['line']} | `{r['integrand']}` | "
                      f"{r.get('answer') or r['status']} | {r.get('factors', '')} | "
                      f"{r['producer_secs']} | {r['producer_peak_mb']} |")
        RESULTS_MD.write_text("\n".join(md) + "\n")
    if args.write_test and not args.only:
        TEST_FILE.write_text(test_text(blocks))
    return 0


if __name__ == "__main__":
    sys.exit(main())
