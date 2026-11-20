"""The 26 nested-radical trig entries through `routeTrig3` (compiled): a corpus record (lead, 2026-11-20).

Usage (after `lake build speccorpus`):
    ~/venvs/risch/bin/python -I scripts/run_trig26.py --write-entries
    ~/venvs/risch/bin/python -I scripts/run_trig26.py --run [--par N] [--secs S]
    ~/venvs/risch/bin/python -I scripts/run_trig26.py --selftest

Entries (`corpus/trig26_entries.json`): ADR 0021's "Consumers" split, recomputed with the trig
triage's own classifier (`notes/research/rubi-trig-triage.py`) and `run_trig_corpus_bq.py`'s
`field_of`: the parameter-free Rubi trig entries classified "elementary, no certificate" because of
constants outside Q(i), whose constants are not square roots of rationals with one squarefree part
(so not ADR 0021's 72 biquadratic ones), and which have an algebraic constant (not the no-surd
ones). There are 26 (ADR 0021:56); `--write-entries` stops otherwise. Each integrand has only rational
constants and is written as `ExprK Q(i)` by ADR 0018's front end (`scripts/trig_frontend.py`).

`--run`: one `lake exe speccorpus corpus/trig26_entries.json ID trig26` per entry (`routeTrig3` with
producers that offer nothing), N at a time under proclimit (S s, 6,144 MB), **without the gate
lock** (CLAUDE.md rule 12: correctness, the times are not measurements). Before running, each
entry's integrand is re-read from `sources/rubi-trig/` and compared with the record. Then the
negative controls (`CONTROLS`): a malformed tree must stop the executable (fail closed); `sin(x)/x`
(not a rational function of `e^{ix}`) must give `noRoute`; `sqrt(sin x)` with no producer offer
must give no verdict. Stop (exit 1): an entry whose verdict is not `integral` (Rubi's answer is
elementary: a `notElementary` is a flip, CLAUDE.md rule 14), a failed run, or a control that
behaves otherwise.

Records: corpus/trig26_results.json and corpus/TRIG26_RESULTS.md.
Untrusted: the triage, the front end and this script. Trusted: the Lean run's answer
(`routeTrig3`, ADR 0024; its `integral` carries `risch`'s checked certificate).
"""

import argparse
import importlib.util
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proclimit  # noqa: E402

ENTRIES = ROOT / "corpus" / "trig26_entries.json"
RESULTS_JSON = ROOT / "corpus" / "trig26_results.json"
RESULTS_MD = ROOT / "corpus" / "TRIG26_RESULTS.md"
EXPECTED = 26
RSS_MB = 6144
EXE = ROOT / ".lake" / "build" / "bin" / "speccorpus"


def tree_json(t):
    """trig_frontend's tree as the executable's JSON (`Trig26.parseK`)."""
    k = t[0]
    if k == "x":
        return "x"
    if k == "cst":
        if len(t) != 3:
            raise ValueError("constant outside Q(i)")
        return ["cst", f"{t[1].numerator}/{t[1].denominator}", f"{t[2].numerator}/{t[2].denominator}"]
    if k in ("add", "mul"):
        return [k, tree_json(t[1]), tree_json(t[2])]
    if k in ("neg", "inv", "exp", "log"):
        return [k, tree_json(t[1])]
    if k == "zpow":
        return ["zpow", tree_json(t[1]), str(t[2])]
    raise ValueError(k)


CONTROLS = [
    # (id, tree, expectation): "fail" = nonzero exit; otherwise the expected (toTrig, verdict)
    ("ctrl-badnode", ["frob", "x"], "fail"),
    ("ctrl-sinx-over-x", None, (False, "none")),      # sin(x)/x: filled in by `controls()`
    ("ctrl-sqrt-sin", None, (True, "none")),          # sqrt(sin x), no producer offer
]


def controls():
    import trig_frontend as TF
    import sympy as sp
    x = TF.x
    TF.set_field(None)
    out = []
    for cid, tree, want in CONTROLS:
        if cid == "ctrl-sinx-over-x":
            tree = tree_json(TF.from_sympy(sp.sin(x) / x))
        elif cid == "ctrl-sqrt-sin":
            # ADR 0008's sugar for a rational power: exp(c log b)
            s = TF.from_sympy(sp.sin(x))
            tree = ["exp", ["mul", ["cst", "1/2", "0/1"], ["log", tree_json(s)]]]
        out.append({"id": cid, "eK": tree, "want": want})
    return out


def triage():
    spec = importlib.util.spec_from_file_location(
        "run_trig_corpus_bq", ROOT / "scripts" / "run_trig_corpus_bq.py")
    B = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(B)
    return B


def write_entries():
    import sympy as sp
    from sympy.parsing.mathematica import parse_mathematica
    B = triage()
    TF = B.TF
    out = []
    for fname, line, fs, Fs in B.TRI.entries(B.RUBI):
        if not B.TRI.is_param_free(fs, Fs):
            continue
        k, data = B.TRI.classify(fs, Fs, 60)
        if k != "elementary, no certificate" or not data.get("why", "").startswith("constants"):
            continue
        if B.field_of(fs, Fs) is not None:
            continue
        f, F = parse_mathematica(fs), parse_mathematica(Fs)
        if not any(not p.has(B.x) and not p.exp.is_Integer for p in F.atoms(sp.Pow)):
            continue                                    # no surd: one of the 5
        TF.set_field(None)
        tree = TF.from_sympy(B.TRI.acot_rw(B.TRI.rewrite_hyp(f)))
        out.append({"id": B.eid(fname, line), "file": fname, "line": line,
                    "rubi_integrand": fs, "rubi_antiderivative": Fs, "eK": tree_json(tree)})
    if len(out) != EXPECTED:
        sys.exit(f"STOP: {len(out)} entries, expected {EXPECTED}")
    ENTRIES.write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n")
    print(f"wrote {len(out)} entries to {ENTRIES.relative_to(ROOT)}")


def run_one(path, eid, secs):
    r = proclimit.run_limited_rusage([str(EXE), str(path), eid, "trig26"], secs, rss_mb=RSS_MB, cwd=ROOT)
    return r


def parse_out(r):
    """(returncode, the JSON line or None, status, secs, peak MB) from proclimit's tuple
    (status, secs, peak_rss_mb, returncode, stdout, stderr, cpu)."""
    status, secs, peak, rc, out = r[0], r[1], r[2], r[3], r[4] or ""
    line = next((ln for ln in out.splitlines() if ln.startswith("{")), None)
    return rc, (json.loads(line) if line else None), status, round(secs, 1), round(peak)


def run(par, secs):
    proclimit.gate_lock("run_trig26.py --run", take=False)
    entries = json.loads(ENTRIES.read_text())
    B = triage()
    src = {}
    for fname, line, fs, _Fs in B.TRI.entries(B.RUBI):
        src[(fname, line)] = fs
    for e in entries:
        if src.get((e["file"], e["line"])) != e["rubi_integrand"]:
            sys.exit(f"STOP: {e['id']}: the source line differs from the record")
    ctl = controls()
    ctl_path = ROOT / ".lake" / "trig26_controls.json"
    ctl_path.write_text(json.dumps(ctl))
    with ThreadPoolExecutor(par) as ex:
        res = list(ex.map(lambda e: run_one(ENTRIES, e["id"], secs), entries))
        cres = list(ex.map(lambda c: run_one(ctl_path, c["id"], secs), ctl))
    rows, problems = [], []
    for e, r in zip(entries, res):
        rc, js, status, s, mb = parse_out(r)
        row = {"id": e["id"], "rubi_integrand": e["rubi_integrand"], "rc": rc, "status": status,
               "secs": s, "peak_rss_mb": mb, **({k: js[k] for k in ("toTrig", "kind", "verdict")} if js else {})}
        rows.append(row)
        if rc != 0 or not js:
            problems.append(f"{e['id']}: run failed ({status}, rc {rc})")
        elif js["verdict"] == "notElementary":
            problems.append(f"{e['id']}: STOP flip: notElementary where Rubi's answer is elementary")
        elif js["verdict"] != "integral":
            problems.append(f"{e['id']}: no verdict ({js['kind']})")
    crow = []
    for c, r in zip(ctl, cres):
        rc, js, status, s, mb = parse_out(r)
        if c["want"] == "fail":
            ok = rc not in (0, None) and js is None and status == "ok"
        else:
            ok = rc == 0 and js is not None and (js["toTrig"], js["verdict"]) == tuple(c["want"])
        crow.append({"id": c["id"], "want": c["want"], "rc": rc, "got": js, "ok": ok})
        if not ok:
            problems.append(f"control {c['id']}: expected {c['want']}, got rc {rc}, {js}")
    RESULTS_JSON.write_text(json.dumps({"about": "routeTrig3 on the 26 nested-radical trig entries "
                                        "(scripts/run_trig26.py; correctness, no lock)",
                                        "entries": rows, "controls": crow, "problems": problems},
                                       indent=1, ensure_ascii=False) + "\n")
    write_md(rows, crow, problems, secs)
    print(f"{sum(r.get('verdict') == 'integral' for r in rows)} of {len(rows)} integral; "
          f"controls {sum(c['ok'] for c in crow)} of {len(crow)}; problems {len(problems)}")
    for p in problems:
        print("  " + p)
    return 1 if problems else 0


def write_md(rows, crow, problems, secs):
    n_int = sum(r.get("verdict") == "integral" for r in rows)
    L = ["# The 26 nested-radical trig entries through `routeTrig3` (compiled)", "",
         "Generated by `scripts/run_trig26.py --run` (correctness: no gate lock; times are not "
         f"measurements; proclimit {secs} s, {RSS_MB} MB). Entries: `corpus/trig26_entries.json` "
         "(ADR 0021's 26, recomputed from the triage). Runner: `lake exe speccorpus FILE ID trig26` "
         "(`routeTrig3` with producers offering nothing; ADR 0024). Full record: "
         "`corpus/trig26_results.json`.", "",
         f"**{n_int} of {len(rows)} answered `integral`.** ADR 0021 counted these entries against "
         "`integrateK`'s certificate path (constants of degree 8 and more), before the trig route "
         "existed; `routeTrig3` pulls each back to a rational function of `t = tan(qx/2)` over `Q`, and "
         "`risch` integrates it with its algebraic constants implicit in root sums.", "",
         "| id | integrand | answer | verdict | s |", "|---|---|---|---|---|"]
    for r in rows:
        L.append(f"| {r['id']} | `{r['rubi_integrand']}` | {r.get('kind', '-')} | {r.get('verdict', '-')} "
                 f"| {r['secs']} |")
    L += ["", "**Negative controls:**", "", "| control | expected | rc | answer | ok |", "|---|---|---|---|---|"]
    for c in crow:
        got = c["got"] and f"{c['got']['kind']}, {c['got']['verdict']}"
        want = ("nonzero exit (fail closed)" if c["want"] == "fail" else
                f"toTrig {'some' if c['want'][0] else 'none'}, verdict {c['want'][1]}")
        L.append(f"| {c['id']} | {want} | {c['rc']} | {got or '-'} | {'yes' if c['ok'] else 'NO'} |")
    L += ["", f"**Problems:** {len(problems)}" + ("" if not problems else ": " + "; ".join(problems)), ""]
    RESULTS_MD.write_text("\n".join(L))


def selftest():
    import trig_frontend as TF
    import sympy as sp
    fails = 0

    def expect(name, cond):
        nonlocal fails
        if not cond:
            fails += 1
            print("FAIL", name)

    TF.set_field(None)
    t = tree_json(TF.from_sympy(1 / (1 + sp.sin(TF.x) ** 4)))
    expect("tree uses only the parser's nodes", json.dumps(t).count('"cst"') > 0)
    try:
        tree_json(("cst", 1, 0, 1, 0))
        expect("a constant outside Q(i) is refused", False)
    except ValueError:
        pass
    try:
        tree_json(("frob", ("x",)))
        expect("an unknown node is refused", False)
    except ValueError:
        pass
    c = controls()
    expect("three controls", len(c) == 3 and c[0]["want"] == "fail")
    rc, js, *_ = parse_out(("ok", 1.0, 10, 0, "noise\n{\"toTrig\": true, \"kind\": \"k\", \"verdict\": \"integral\"}\n", "", 1.0))
    expect("parse_out reads the JSON line", js and js["verdict"] == "integral")
    rc, js, *_ = parse_out(("ok", 1.0, 10, 2, "", "", 1.0))
    expect("parse_out: no line, no answer", js is None)
    print(f"selftest: {fails} failures")
    return 1 if fails else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--write-entries", action="store_true")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--par", type=int, default=4)
    ap.add_argument("--secs", type=int, default=300)
    a = ap.parse_args()
    if a.selftest:
        sys.exit(selftest())
    if a.write_entries:
        write_entries()
    if a.run:
        sys.exit(run(a.par, a.secs))


if __name__ == "__main__":
    main()
