"""ADR 0024 N4: Rubi's trig entries with one radical through the normalized trig route (`routeTrig3`).

Usage (after `lake build`; `--run` and `--time-tests` take the gate lock themselves):
    ~/venvs/risch/bin/python -I scripts/run_norm_route_corpus.py --run [--secs S] [--jobs J] [--no-lock]
    ~/venvs/risch/bin/python -I scripts/run_norm_route_corpus.py --report
    ~/venvs/risch/bin/python -I scripts/run_norm_route_corpus.py --write-tests
    ~/venvs/risch/bin/python -I scripts/run_norm_route_corpus.py --selftest

The same 107 entries as ADR 0022 S4 (`corpus/route_trig_entries.json`, each re-checked against
its line in `sources/rubi-trig/`), the same untrusted translation into `ExprK ℚ(i)` and the same
producers (`scripts/route_producers.py`), all imported from `scripts/run_trig_route_corpus.py`
(ADR 0022's runner, unchanged, so its own record stays reproducible). What changes is the run:

1. One Lean file (`import Risch`): `toTrig e`, `toXY e_t` and `normXY (toXY e_t)` (ADR 0024 Q3),
   as JSON.
2. The producers: G0, G0K on `toXY`'s problem; Hyp, HypB, HypK on `normXY`'s problem when there is
   one (else on `toXY`'s, as S4). HypK tries `ROUTE_D_VALUES` (with `d = −2`; review L-3).
3. One Lean file per entry: `Risch.Trig.routeTrig3 pr pr2 e` (ADR 0024 Q8; ROUTED),
   `Risch.Trig.routeTrig pr pr2 e` with the same producers (ROUTED2: ADR 0022's run), and the entry
   points' own answers on `toXY`'s problem (RAW, RAW0) and on the normalized problem (RAWN).
All under scripts/proclimit.py (`--secs`, default 300 s; 6 GB) and the gate lock. `--no-lock`
(correctness mode; lead, 2026-11-14) skips the lock: the run's answers are unaffected, its times
are not measurements. It is refused with `--time-tests`, a timing measurement.

Classification (ADR 0024's stop triggers 1, 2 and 6):
* a routed definite answer of the opposite kind to Rubi's (elementary vs special), or to the entry
  point's own answer on the normalized problem, or different from `routeTrig`'s definite answer,
  is a `STOP flip`; a definite answer of `routeTrig` that `routeTrig3` loses is a `STOP loss`;
* a routed run (the `routeTrig3` call itself) over 60 s is a `STOP slow` (stop trigger 6);
* any other entry without a definite routed answer is a `loss`, recorded with its reason;
* fewer than REACH_MIN (89, the lead's answer 5) entries answered is `STOP reach`.
Any STOP gives exit 1.

Results: corpus/route_norm_results.json and corpus/ROUTE_NORM_RESULTS.md.

`--write-tests`: the answered entries as Test/RouteNormNN.lean. Per entry, the producers' offers
as constants and three `#guard`s: `routeTrig3`'s tag and verdict as recorded, and two forgeries
(rule 9b) that must give the report back (verdict `none`): every stored part's last component
moved by 1 (`B ↦ B + 1`, G0's `f ↦ f + 1`), and every certificate's (`t ↦ t + 1`, G0's
`Y ↦ Y + 1`). Packed by the measured routed wall time (TEST_FILE_SECS per file).
`--time-tests` runs each file alone (time and peak memory); the suite's own measurement is
`scripts/run_tests.py --only Test/RouteNorm01.lean ...`.
`--selftest` runs the classifier's honest and negative controls and the test writer's (Python only).

Untrusted: the translation, the producers and this script. Trusted: the Lean run's answer.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402
import run_trig_route_corpus as RT  # noqa: E402

ROOT = RT.ROOT
ENTRIES = RT.ENTRIES
RESULTS_JSON = ROOT / "corpus" / "route_norm_results.json"
RESULTS_MD = ROOT / "corpus" / "ROUTE_NORM_RESULTS.md"
SCRATCH = Path.home() / "scratch" / "route-norm"
RSS_MB = 6144
REACH_MIN = 89
SLOW_SECS = 60.0
TEST_FILE_SECS = 110.0  # of routed-file wall time (each includes about 2.4 s of import); 8 files at 40 s measured 3.5-18 s each

# ---------------------------------------------------------------- Lean: the probe (step 1)

NORM_PROBE = """
namespace NormProbe
open Lean Risch Risch.Build Risch.Route TrigProbe

def xyObj (r : XYProblem) : Json :=
  Json.mkObj [("kind", kindJson r.kind), ("n", (r.n : Nat)), ("a", Json.str (showL0 r.a)),
    ("steps", Json.arr (r.src.steps.map fun st => Json.arr #[
      Json.str (match st.kind with | .log => "log" | .exp => "exp"), xyJson st.arg]).toArray),
    ("f", xyJson r.src.f)]

/-- `toTrig e`, `toXY e_t` and `normXY (toXY e_t)` (ADR 0024 Q3), as one JSON line. -/
def probe (id : String) (e : EK) : String :=
  match Risch.Trig.toTrig e with
  | none => (Json.mkObj [("id", id), ("toTrig", Json.null)]).compress
  | some t =>
    let tj : Json := Json.mkObj [("q", toString t.q), ("aT", showL0 t.aT), ("et", showExpr t.et)]
    match toXY t.et with
    | none => (Json.mkObj [("id", id), ("toTrig", tj), ("xy", Json.null)]).compress
    | some p =>
      let nj : Json := match normXY p with
        | none => Json.null
        | some nq => Json.mkObj [("q", xyObj nq.q), ("g", Json.str (showL0 nq.g))]
      (Json.mkObj [("id", id), ("toTrig", tj), ("xy", xyObj p), ("norm", nj)]).compress

end NormProbe
"""


def probe_file(rows):
    out = [RT.PROBE_HEADER.replace("scripts/run_trig_route_corpus.py (ADR 0022 S4, step 2)",
                                   "scripts/run_norm_route_corpus.py (ADR 0024 N4, step 1)", 1) + NORM_PROBE]
    for i, r in enumerate(rows):
        out.append(f"def e{i} : EK := {r['e_lean']}\n"
                   f"#eval IO.println (NormProbe.probe {json.dumps(r['id'])} e{i})\n")
    return "\n".join(out)


def run_probe(rows, secs):
    SCRATCH.mkdir(parents=True, exist_ok=True)
    src = SCRATCH / "Probe.lean"
    src.write_text(probe_file(rows))
    st, t, rss, rc, out, err = proclimit.run_limited(["lake", "env", "lean", str(src)], secs, RSS_MB, cwd=ROOT)
    if st != "ok" or rc != 0:
        raise SystemExit(f"probe failed ({st}, rc {rc}, {t:.0f} s):\n{(out + err)[:3000]}")
    res = {}
    for line in out.splitlines():
        if line.startswith("{"):
            j = json.loads(line)
            res[j["id"]] = j
    return res, round(t, 1), round(rss)


# ---------------------------------------------------------------- the producers (step 2)

def produce(row):
    """The keyword arguments of run_route_corpus.lean_file2 and the producers' refusal reasons:
    G0, G0K on `toXY`'s problem; Hyp, HypB, HypK on `normXY`'s when there is one."""
    import route_producers as RP
    kw, why = {}, []

    def attempt(key, fn, xy, tag=""):
        try:
            kw[key] = fn(xy)
        except RP.Refuse as ex:
            why.append(f"{tag}{ex}")
        except Exception as ex:  # noqa: BLE001 - an untrusted producer's crash is a refusal
            why.append(f"{tag}{key}: producer error {type(ex).__name__}: {str(ex)[:120]}")
    xy, nq = row.get("xy"), row.get("norm")
    if not xy:
        return kw, why
    if xy["kind"][0] != "g0":
        attempt("sub", RP.produce_sub, xy)
        return kw, why
    attempt("g0", RP.produce_g0, xy)
    attempt("g0k", RP.produce_g0k, xy)
    target, tag = (nq["q"], "normalized: ") if nq else (xy, "")
    attempt("hyp", RP.produce_hyp, target, tag)
    attempt("hypB", RP.produce_hypB, target, tag)
    attempt("hypK", RP.produce_hypK, target, tag)
    return kw, why


# ---------------------------------------------------------------- Lean: the routed run (step 3)

TAGS3 = """
/-- ADR 0024's answer: `base` with ADR 0017's tag, or the normalized route's. -/
def tag3 {e : Risch.Build.Expr} : Routed3 e → String
  | .base r => s!"base {tag2 r}"
  | .hyp _ _ _ _ _ r => s!"norm hyp {tagH r}"
  | .hypB _ _ _ _ _ r => s!"norm hypB {tagB r}"
  | .hypK _ _ _ _ _ _ (.integralLogK ..) => "norm hypK integralLogK"
  | .hypK _ _ _ _ _ _ _ => "norm hypK other"

/-- ADR 0024's trig answer: `noRoute`, or `tag3` on `e_t`. -/
def tagT3 {e : EK} : Risch.Trig.TrigRouted3 e → String
  | .noRoute => "noRoute"
  | .routed _ _ r => tag3 r

/-- ADR 0022's trig answer (the comparison run). -/
def tagT2 {e : EK} : Risch.Trig.TrigRouted e → String
  | .noRoute => "noRoute"
  | .routed _ _ r => tag2 r
"""

DEFS3 = RT.HELPERS + TAGS3

RAWN = ('(match toXY e with | some p => (match normXY p with | some nq => '
        's!"hyp {match pr.hyp nq.q with | some (s, c) => tagH (rischHyp (fun _ => some c) (nq.q.toHyp s)) | none => "none"} '
        'hypB {match pr2.hypB nq.q with | some (s, ca, cl) => tagB (rischHypB (fun _ => ca) (fun _ => some cl) (nq.q.toHyp s)) | none => "none"} '
        'hypK {match pr2.hypK nq.q with | some (s, o) => (match rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (nq.q.toHyp s) with '
        '| .integralLogK .. => "integralLogK" | .base _ => "base" | .refused .. => "refused") | none => "none"}" '
        '| none => "normXY none") | none => "toXY none")')

RAW0 = ('(match toXY e with | some p => s!"g0 {match pr.g0 p with | some (s, c) => '
        'tagG (rischG0With (fun _ => some c) (p.toG0 s)) | none => "none"} hyp {if p.n = 2 then '
        'match pr.hyp p with | some (s, c) => tagH (rischHyp (fun _ => some c) (p.toHyp s)) '
        '| none => "none" else "none"}" | none => "toXY none")')


def routed_file(row, kw):
    """The generated file: `eK`, `e` (its `e_t`, computed by `toTrig`), the producers' offers as
    constants, RAW/RAW0/RAWN, `routeTrig3 pr pr2 eK` (ROUTED, timed) and `routeTrig pr pr2 eK`
    (ROUTED2)."""
    import run_route_corpus as RRC
    base = {k: kw.get(k) for k in ("g0", "sub", "hyp")}
    new = {k: kw.get(k) for k in ("hypB", "g0k", "hypK", "sq")}
    text = RRC.lean_file2(RT.ET_EXPR, row["xy"]["kind"], **base, **new)
    text = text.replace("def e : Expr :=", DEFS3 + f"def eK : EK := {row['e_lean']}\n\ndef e : Expr :=", 1)
    text = text.replace("/-! Generated by scripts/run_route_corpus.py (ADR 0014, R3)",
                        "/-! Generated by scripts/run_norm_route_corpus.py (ADR 0024 N4, step 3)", 1)
    for needle in ("  let r := tag2 (routeExpr2 pr pr2 e)\n", '  IO.println s!"RAW {raw}"',
                   '  IO.println s!"MS {t2 - t1}"'):
        assert needle in text, needle
    text = text.replace("  let r := tag2 (routeExpr2 pr pr2 e)\n",
                        "  let r := tagT3 (Risch.Trig.routeTrig3 pr pr2 eK)\n", 1)
    text = text.replace('  IO.println s!"RAW {raw}"',
                        f'  IO.println s!"RAW {{raw}}"\n  IO.println s!"RAW0 {{{RAW0}}}"\n'
                        f'  IO.println s!"RAWN {{{RAWN}}}"', 1)
    text = text.replace('  IO.println s!"MS {t2 - t1}"',
                        '  IO.println s!"MS {t2 - t1}"\n'
                        '  IO.println s!"ROUTED2 {tagT2 (Risch.Trig.routeTrig pr pr2 eK)}"', 1)
    return text


def run_routed(eid, text, secs):
    SCRATCH.mkdir(parents=True, exist_ok=True)
    src = SCRATCH / (re.sub(r"[^A-Za-z0-9]", "_", eid) + ".lean")
    src.write_text(text)
    st, t, rss, rc, out, err = proclimit.run_limited(["lake", "env", "lean", str(src)], secs, RSS_MB, cwd=ROOT)
    res = {"status": st, "wall_secs": round(t, 2), "rss_mb": round(rss), "file": str(src)}
    if st != "ok" or rc != 0:
        res["routed"] = "leanError" if st == "ok" else st
        res["detail"] = (out + err).strip()[:800]
        return res
    for line in out.splitlines():
        for key in ("ROUTED2", "ROUTED", "RAWN", "RAW0", "RAW", "ENTRY_MS", "MS"):
            if line.startswith(key + " "):
                res[key.lower()] = line[len(key) + 1:]
                break
    res["routed_secs"] = int(res.get("ms", "0")) / 1000
    res["entry_secs"] = int(res.get("entry_ms", "0")) / 1000
    if "routed" not in res:
        res["routed"], res["detail"] = "leanError", (out + err).strip()[:800]
    return res


# ---------------------------------------------------------------- classification

verdict_of = RT.verdict_of


def own_norm(rawn):
    """The entry points' own definite answers on the normalized problem (RAWN); an unparsable
    line gives `{"parse": "error"}`, so every normalized answer is then a STOP."""
    if not rawn or rawn.startswith(("normXY", "toXY")):
        return {}
    m = re.match(r"hyp (\S+) hypB (.*) hypK (\S+)$", rawn)
    if not m:
        return {"parse": "error"}
    return {"hyp": verdict_of(m.group(1)), "hypB": verdict_of(m.group(2)), "hypK": verdict_of(m.group(3))}


def classify(row):
    """Issues for one row: `STOP flip`/`STOP loss`/`STOP slow`, or a `loss` with its reason."""
    rt = row.get("routed") or {}
    tag, tag2 = rt.get("routed", ""), rt.get("routed2", "")
    v, v2 = verdict_of(tag), verdict_of(tag2)
    want = {"elementary": "integral", "special": "notElementary"}.get(row.get("answer"))
    issues = []
    if rt.get("routed_secs", 0) > SLOW_SECS:
        issues.append(f"STOP slow: routeTrig3 took {rt['routed_secs']} s (over {SLOW_SECS:g} s)")
    if v is not None:
        if v != want:
            issues.append(f"STOP flip: routed {tag}, Rubi's answer is {row.get('answer')}")
        if v2 is not None and v2 != v:
            issues.append(f"STOP flip: routed {tag}, routeTrig answers {tag2}")
        if tag.startswith("norm "):
            route = tag.split()[1]
            own = own_norm(rt.get("rawn")).get(route)
            if own != v:
                issues.append(f"STOP flip: routed {tag}, the entry point's own answer on the "
                              f"normalized problem is {own}")
        elif v2 is None:
            issues.append(f"STOP: a base answer {tag} that routeTrig does not give ({tag2})")
        return issues
    if v2 is not None:
        return issues + [f"STOP loss: routeTrig answers {tag2}, routeTrig3 {tag}"]
    if not row.get("toTrig"):
        return issues + ["loss: toTrig refuses the integrand"]
    if not row.get("xy"):
        return issues + ["loss: toXY has no problem for e_t"]
    reason = "; ".join(row.get("refusals") or [])
    if not row.get("norm"):
        reason = "normXY none" + (f"; {reason}" if reason else "")
    if tag in ("leanError", "timeout", "memory"):
        reason = f"the routed run: {tag}" + (f"; {reason}" if reason else "")
    return issues + [f"loss: routed {tag or 'not run'}" + (f" ({reason})" if reason else "")]


# ---------------------------------------------------------------- the run and the record

NO_LOCK_MSG = ("run_norm_route_corpus: --no-lock (correctness mode): not taking the gate lock; the times "
               "in this run are not measurements (CLAUDE.md rule 12)")


def take_lock(no_lock):
    """The gate lock (CLAUDE.md rule 12), unless `no_lock` (correctness mode; lead, 2026-11-14).
    TODO: once origin/runners-nolock lands, switch to
    `proclimit.gate_lock("run_norm_route_corpus", take=not no_lock)`."""
    if no_lock:
        print(NO_LOCK_MSG, file=sys.stderr)
        return None
    return proclimit.gate_lock("run_norm_route_corpus")


def run(secs, jobs, only=None, no_lock=False):
    """Steps 1-3 on every entry; writes the record. Exit 1 on a STOP row or STOP reach."""
    from concurrent.futures import ThreadPoolExecutor
    entries = json.loads(ENTRIES.read_text())
    bad = RT.check_entries(entries)
    if bad:
        print("the entries do not match Rubi's lines:\n" + "\n".join(bad))
        return 1
    if only:
        entries = [en for en in entries if en["id"] in only]
    take_lock(no_lock)
    rows = []
    for en in entries:
        row = {"id": en["id"], "f": en["f"], "answer": en["answer"], "spike_class": en["spike_class"]}
        try:
            tree = RT.translate(en["f"])
            row["e_lean"] = RT.to_lean(tree)
            row["translation_residual"] = RT.translation_residual(en["f"], tree)
        except Exception as ex:  # noqa: BLE001
            row["translation_error"] = f"{type(ex).__name__}: {ex}"
        rows.append(row)
    ok = [r for r in rows if "e_lean" in r and r["translation_residual"] < 1e-12]
    res, pt, prss = run_probe(ok, secs)
    print(f"probe: {len(ok)} entries in one file, {pt} s, peak {prss} MB", file=sys.stderr)
    texts = {}
    for row in ok:
        pj = res.get(row["id"], {})
        row["toTrig"], row["xy"], row["norm"] = pj.get("toTrig"), pj.get("xy"), pj.get("norm")
        if not row["xy"]:
            continue
        kw, why = produce(row)
        row["producers"], row["refusals"] = sorted(kw), why
        texts[row["id"]] = routed_file(row, kw)
        print(row["id"], "norm" if row["norm"] else "-", sorted(kw), file=sys.stderr, flush=True)

    def go(row):
        if row["id"] in texts:
            row["routed"] = run_routed(row["id"], texts[row["id"]], secs)
        row["issues"] = classify(row) if "e_lean" in row else \
            [f"loss: translation ({row.get('translation_error')})"]
        print(row["id"], (row.get("routed") or {}).get("routed", ""), "; ".join(row["issues"]),
              file=sys.stderr, flush=True)
    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(go, rows))
    if only:
        print(json.dumps(rows, indent=1, ensure_ascii=False))
        return 0
    RESULTS_JSON.write_text(json.dumps({
        "about": "ADR 0024 N4: Rubi's trig entries with one radical through routeTrig3 "
                 "(scripts/run_norm_route_corpus.py; translation and producers untrusted)",
        "probe": {"secs": pt, "rss_mb": prss}, "reach_min": REACH_MIN, "rows": rows},
        indent=1, ensure_ascii=False) + "\n")
    return report()


def summary_lines(rows, probe):
    """The run's summary (printed, and the core of the human record)."""
    def key(r, field):
        rt = r.get("routed") or {}
        if rt.get(field):
            return rt[field]
        if "e_lean" not in r:
            return "translation fails"
        if not r.get("toTrig"):
            return "toTrig none"
        return "toXY none" if not r.get("xy") else "not run"
    by, by2 = {}, {}
    for r in rows:
        k = (r["answer"], key(r, "routed"))
        by[k] = by.get(k, 0) + 1
        k2 = (r["answer"], key(r, "routed2"))
        by2[k2] = by2.get(k2, 0) + 1
    answered = [r for r in rows if verdict_of((r.get("routed") or {}).get("routed"))]
    answered2 = [r for r in rows if verdict_of((r.get("routed") or {}).get("routed2"))]
    stop = [r for r in rows if any(i.startswith("STOP") for i in r.get("issues", []))]
    secs = sorted(((r.get("routed") or {}).get("routed_secs", 0) for r in rows), reverse=True)
    peak = max(((r.get("routed") or {}).get("rss_mb", 0) for r in rows), default=0)
    L = [f"entries {len(rows)}; toTrig some {len([r for r in rows if r.get('toTrig')])}; "
         f"toXY some {len([r for r in rows if r.get('xy')])}; normXY some {len([r for r in rows if r.get('norm')])}",
         f"answered by routeTrig3: {len(answered)}; by routeTrig (same producers): {len(answered2)}; "
         f"reach floor {REACH_MIN}",
         "routeTrig3 (Rubi's kind | tag): count"]
    L += [f"  {a} | {o} | {n}" for (a, o), n in sorted(by.items())]
    L += ["routeTrig, same producers (Rubi's kind | tag): count"]
    L += [f"  {a} | {o} | {n}" for (a, o), n in sorted(by2.items())]
    L += [f"STOP rows: {len(stop)}"] + [f"  {r['id']}: {r['issues']}" for r in stop]
    L += [f"probe {probe}; slowest routeTrig3 runs (s) {secs[:5]}; peak MB per routed file {peak}"]
    return L, by, by2, answered, answered2, stop, secs, peak


def report():
    d = json.loads(RESULTS_JSON.read_text())
    rows, probe = d["rows"], d["probe"]
    L, by, by2, answered, answered2, stop, secs, peak = summary_lines(rows, probe)
    reach_stop = len(answered) < REACH_MIN
    print("\n".join(L))
    if reach_stop:
        print(f"STOP reach: {len(answered)} answered, below {REACH_MIN}")
    M = ["# Rubi's trig entries with one radical through the normalized trig route (ADR 0024, N4)", "",
         "Generated by `scripts/run_norm_route_corpus.py --run`: ADR 0022 S4's "
         f"{len(rows)} entries (`corpus/route_trig_entries.json`,",
         "each checked against its line in `sources/rubi-trig/`), written as `ExprK ℚ(i)` in ADR 0018's "
         "spelling (S4's", "untrusted translation), through `toTrig`, `toXY`, `normXY` (ADR 0024 Q3), the "
         "producers (`scripts/route_producers.py`,", "untrusted; Hyp, HypB, HypK on the normalized problem; "
         "HypK over `d ∈ ROUTE_D_VALUES`), and `routeTrig3 pr pr2 e`", "(ADR 0024 Q8, Lean). Each routed "
         "file also runs ADR 0022's `routeTrig pr pr2 e` with the same producers. Full record:",
         "`corpus/route_norm_results.json`. Test files: `Test/RouteNormNN.lean`.", "",
         f"**Answered through the Lean entry points: {len(answered)} of {len(rows)}** by `routeTrig3`, "
         f"against {len(answered2)} by `routeTrig` with the", f"same producers (stop trigger 2: below "
         f"{REACH_MIN} is a stop unless a recorded reason explains each loss).", "",
         "| Rubi's answer | `routeTrig3`'s tag (or why none) | entries | `routeTrig`'s tag on the same entries |",
         "|---|---|---|---|"]
    for (a, o), n in sorted(by.items()):
        same = sorted({(r.get("routed") or {}).get("routed2", "-") for r in rows
                       if r["answer"] == a and ((r.get("routed") or {}).get("routed") or "") == o}
                      or {"-"})
        M.append(f"| {a} | {o} | {n} | {', '.join(same)} |")
    sc = {}
    for r in rows:
        k = (r.get("spike_class") or "-", "answered" if r in answered else "not answered")
        sc[k] = sc.get(k, 0) + 1
    M += ["", "**By the spike's class** (`route_trig_entries.json`'s `spike_class`):", "",
          "| spike class | answered | not answered |", "|---|---|---|"]
    for c in sorted({k[0] for k in sc}):
        M.append(f"| {c} | {sc.get((c, 'answered'), 0)} | {sc.get((c, 'not answered'), 0)} |")
    M += ["", "## Stop triggers", ""]
    M += [f"- {r['id']} (`{r['f']}`): {'; '.join(r['issues'])}" for r in stop] or \
        ["No STOP row: no flip against Rubi's kind, the entry point's own answer on the normalized "
         "problem, or `routeTrig`'s answer (stop trigger 1); no `routeTrig3` run over "
         f"{SLOW_SECS:g} s (stop trigger 6)."]
    if reach_stop:
        M += [f"- **STOP reach** (stop trigger 2): {len(answered)} answered, below {REACH_MIN}."]
    M += ["", "## Entries without an answer, with their reasons", ""]
    M += [f"- {r['id']} (`{r['f']}`; spike: {r['spike_class']}): {'; '.join(r['issues'])}"
          for r in rows if any(i.startswith("loss") for i in r["issues"])] or ["None."]
    M += ["", "## Time and memory", "",
          f"Probe (one file, {len([r for r in rows if 'e_lean' in r])} entries): {probe['secs']} s, "
          f"peak {probe['rss_mb']} MB. Slowest `routeTrig3` runs (s): {secs[:5]}; peak memory per routed "
          f"file {peak} MB.", "", "## The run's summary (verbatim)", "", "```"] + L + ["```"]
    RESULTS_MD.write_text("\n".join(M) + "\n")
    return 1 if stop or reach_stop else 0


# ---------------------------------------------------------------- Test/ files

FORGE = """
/-! The forgeries (rule 9b): each must give the report back. -/
/-- Every stored part's last component moved by 1 (`B ↦ B + 1`; G0's and Sub's `f ↦ f + 1`). -/
def prS : Producers := ⟨fun q => (pr.g0 q).map fun x => ({ x.1 with f := x.1.f + 1 }, x.2),
  fun q => (pr.sub q).map fun x => ({ x.1 with f := x.1.f + 1 }, x.2),
  fun q => (pr.hyp q).map fun x => (⟨x.1.A, x.1.B + 1⟩, x.2)⟩
def pr2S : Producers2 := ⟨pr2.g0k, fun q => (pr2.hypB q).map fun x => (⟨x.1.A, x.1.B + 1⟩, x.2),
  fun q => (pr2.hypK q).map fun x => (⟨x.1.A, x.1.B + 1⟩, x.2), pr2.sq⟩
/-- Every certificate's moved by 1 (`t ↦ t + 1`; G0's and Sub's `Y ↦ Y + 1`). -/
def prC : Producers := ⟨fun q => (pr.g0 q).map fun x => (x.1, ⟨x.2.X, x.2.Y + 1⟩),
  fun q => (pr.sub q).map fun x => (x.1, ⟨x.2.X, x.2.Y + 1⟩),
  fun q => (pr.hyp q).map fun x => (x.1, { x.2 with t := x.2.t + 1 })⟩
def pr2C : Producers2 := ⟨pr2.g0k,
  fun q => (pr2.hypB q).map fun x => (x.1, x.2.1.map fun c => { c with t := c.t + 1 }, { x.2.2 with t := x.2.2.t + 1 }),
  fun q => (pr2.hypK q).map fun x => (x.1, { x.2 with c := { x.2.c with t := x.2.c.t + 1 } }), pr2.sq⟩
"""


def test_rows(data):
    return [r for r in data["rows"] if verdict_of((r.get("routed") or {}).get("routed"))
            and not any(i.startswith("STOP") for i in r["issues"])]


def entry_block(r, text):
    """One entry's namespace: its definitions (from the routed file), the forgeries, the guards."""
    body = text[text.index("def eK : EK"):text.index("#eval show IO Unit")].rstrip()
    tag = r["routed"]["routed"]
    b = "true" if verdict_of(tag) == "integral" else "false"
    ns = "E" + re.sub(r"[^A-Za-z0-9]", "_", r["id"])  # a Lean name cannot start with a digit
    return (f"namespace {ns}\n\n-- {r['id']}: `{r['f']}` (Rubi: {r['answer']})\n{body}\n{FORGE}\n"
            f"#guard (let r := Risch.Trig.routeTrig3 pr pr2 eK; tagT3 r == \"{tag}\" && r.verdict == some {b})\n"
            f"#guard (Risch.Trig.routeTrig3 prS pr2S eK).verdict == none\n"
            f"#guard (Risch.Trig.routeTrig3 prC pr2C eK).verdict == none\n\nend {ns}\n")


def pack(rows):
    """First-fit decreasing by the measured routed wall time, TEST_FILE_SECS per file."""
    bins = []
    for r in sorted(rows, key=lambda r: -r["routed"]["wall_secs"]):
        t = r["routed"]["wall_secs"]
        for b in bins:
            if b[0] + t <= TEST_FILE_SECS:
                b[0] += t
                b[1].append(r)
                break
        else:
            bins.append([t, [r]])
    return bins


def test_file_text(k, nfiles, rs, order, texts):
    import run_route_corpus as RRC
    hdr = RRC.LEAN_HEADER.split("/-! Generated", 1)[0] + RRC.LEAN_HEADER.split("do not edit by hand. -/", 1)[1]
    facts, bodies = [], []
    for r in sorted(rs, key=lambda r: order[r["id"]]):
        text = texts[r["id"]]
        for line in text.splitlines():
            if line.startswith("instance : Fact") and line not in facts:
                facts.append(line)
        bodies.append(entry_block(r, text))
    doc = (f"/-!\n# ADR 0024 N4: Rubi's trig entries with one radical through `routeTrig3` (part {k} "
           f"of {nfiles})\n\nGenerated by `scripts/run_norm_route_corpus.py --write-tests` from\n"
           "`corpus/route_norm_results.json`; do not edit by hand. Each entry: the integrand `eK` "
           "(`ExprK ℚ(i)`,\nADR 0018's spelling), its `e_t` (computed by `toTrig`), the producers' "
           "offers (untrusted, as\nconstants), one `#guard` on `routeTrig3`'s tag and verdict, and two "
           "forgeries (rule 9b: every\nstored part, then every certificate, moved by 1) that must give "
           "the report back (verdict `none`).\n-/\n\n")
    return (hdr.replace("import Risch\n", "import Risch\n\n" + doc, 1) + "\n".join(facts) + "\n"
            + DEFS3 + f"\nnamespace Risch.Trig.RouteNorm{k:02d}\n\n" + "\n".join(bodies)
            + f"\nend Risch.Trig.RouteNorm{k:02d}\n")


def write_tests():
    data = json.loads(RESULTS_JSON.read_text())
    rows = test_rows(data)
    bins = pack(rows)
    for old in (ROOT / "Test").glob("RouteNorm[0-9]*.lean"):
        old.unlink()
    order = {r["id"]: i for i, r in enumerate(data["rows"])}
    texts = {r["id"]: Path(r["routed"]["file"]).read_text() for r in rows}
    for k, (t, rs) in enumerate(bins, 1):
        f = ROOT / "Test" / f"RouteNorm{k:02d}.lean"
        f.write_text(test_file_text(k, len(bins), rs, order, texts))
        print(f"{f.relative_to(ROOT)}: {len(rs)} entries, about {t:.0f} s of routed runs")
    return 0


def time_tests(pattern="RouteNorm[0-9]*.lean"):
    """Each test file alone (`lake env lean`) under the gate lock: time and peak memory."""
    proclimit.gate_lock("run_norm_route_corpus --time-tests")
    worst = 0
    for f in sorted((ROOT / "Test").glob(pattern)):
        st, t, rss, rc, out, err = proclimit.run_limited(
            ["lake", "env", "lean", str(f.relative_to(ROOT))], 600, None, cwd=ROOT)
        ok = st == "ok" and rc == 0
        print(f"{f.relative_to(ROOT)}: {'ok' if ok else 'FAILED ' + st} {t:.1f} s, peak {rss:.0f} MB"
              + ("" if ok else "\n" + (out + err)[:800]))
        worst = max(worst, 0 if ok and rss <= RSS_MB and t < 120 else 1)
    return worst


# ---------------------------------------------------------------- self-test (rule 9)

def selftest():
    """Honest controls (none flagged) and negative controls (each flagged), on the classifier and
    the test writer. Python only (no Lean)."""
    ok = True

    def expect(name, cond):
        nonlocal ok
        print(("ok   " if cond else "FAIL ") + name)
        ok &= bool(cond)

    def row(tag, tag2="base direct report", rawn="", ans="elementary", secs=0.1, **kw):
        return {"answer": ans, "toTrig": {"q": "1"}, "xy": {"kind": ["g0"]}, "norm": {"q": {}},
                "routed": {"routed": tag, "routed2": tag2, "rawn": rawn, "routed_secs": secs}, **kw}

    def stops(r):
        return [i for i in classify(r) if i.startswith("STOP")]
    # honest controls
    expect("honest: norm hyp integral, own answer integral",
           classify(row("norm hyp integral", rawn="hyp integral hypB none hypK none")) == [])
    expect("honest: norm hypB integralLog",
           classify(row("norm hypB integralLog", rawn="hyp refused hypB integralLog hypK none")) == [])
    expect("honest: norm hypK integralLogK",
           classify(row("norm hypK integralLogK", rawn="hyp refused hypB refused hypK integralLogK")) == [])
    expect("honest: norm hyp notElementary on a special entry",
           classify(row("norm hyp notElementary", rawn="hyp notElementary hypB none hypK none",
                         ans="special")) == [])
    expect("honest: base g0 integral, routeTrig the same",
           classify(row("base base g0 integral", tag2="base g0 integral")) == [])
    expect("honest: a 59 s run is not slow",
           classify(row("norm hyp integral", rawn="hyp integral hypB none hypK none", secs=59)) == [])
    lo = classify(row("base base direct report", refusals=["normalized: hypK: residue field biquadratic"]))
    expect("honest: a report is a loss with the producers' reason",
           lo and lo[0].startswith("loss") and "biquadratic" in lo[0] and not stops(row("base base direct report")))
    expect("honest: toTrig none is a loss", classify({"answer": "elementary", "toTrig": None})[0].startswith("loss"))
    # negative controls: each must be a STOP
    expect("flip vs Rubi (notElementary on an elementary entry)",
           stops(row("norm hyp notElementary", rawn="hyp notElementary hypB none hypK none")))
    expect("flip vs Rubi (integral on a special entry)",
           stops(row("norm hyp integral", rawn="hyp integral hypB none hypK none", ans="special")))
    expect("flip vs the own answer on the normalized problem",
           stops(row("norm hyp integral", rawn="hyp notElementary hypB none hypK none")))
    expect("flip vs the own answer: HypB's stage 2a",
           stops(row("norm hypB stage2a integral", rawn="hyp none hypB stage2a notElementary hypK none")))
    expect("a normalized answer with no own answer (RAWN none)",
           stops(row("norm hypK integralLogK", rawn="hyp none hypB none hypK none")))
    expect("an unparsable RAWN", stops(row("norm hyp integral", rawn="garbled")))
    expect("flip vs routeTrig", stops(row("base base g0 integral", tag2="base g0 notElementary")))
    expect("a normalized answer that differs from routeTrig's",
           stops(row("norm hyp integral", tag2="base hyp notElementary",
                     rawn="hyp integral hypB none hypK none")))
    expect("a loss of routeTrig's answer", stops(row("base base direct report", tag2="base g0 integral")))
    expect("a base answer routeTrig lacks", stops(row("base base hyp integral", tag2="base direct report")))
    expect("a routed run over 60 s",
           stops(row("norm hyp integral", rawn="hyp integral hypB none hypK none", secs=61)))
    expect("a timeout is not an answer",
           classify(row("timeout"))[0].startswith("loss") and "timeout" in classify(row("timeout"))[0])
    # the test writer: each guard pins the recorded tag and verdict, and both forgeries expect none
    fake = {"id": "4.1:1", "f": "Sqrt[Sin[x]]", "answer": "elementary",
            "routed": {"routed": "norm hypK integralLogK", "wall_secs": 1}}
    blk = entry_block(fake, "def eK : EK := xK\n#eval show IO Unit from pure ()\n")
    expect("writer: the tag and verdict guard",
           'tagT3 r == "norm hypK integralLogK" && r.verdict == some true' in blk)
    expect("writer: both forgeries expect the report back",
           "routeTrig3 prS pr2S eK).verdict == none" in blk and "routeTrig3 prC pr2C eK).verdict == none" in blk)
    fake2 = dict(fake, routed={"routed": "norm hyp notElementary", "wall_secs": 1})
    expect("writer: notElementary pins verdict some false",
           "r.verdict == some false" in entry_block(fake2, "def eK : EK := xK\n#eval show IO Unit\n"))
    expect("writer: STOP rows and losses are not written",
           test_rows({"rows": [dict(fake, issues=[]), dict(fake, id="b", issues=["STOP flip: x"]),
                               dict(fake, id="c", routed={"routed": "base base direct report"}, issues=["loss"])]})
           == [dict(fake, issues=[])])
    bins = pack([dict(fake, id=str(i), routed={"routed": "x", "wall_secs": 0.4 * TEST_FILE_SECS}) for i in range(5)])
    expect("writer: packing respects TEST_FILE_SECS", [len(b[1]) for b in bins] == [2, 2, 1])
    # the lock (lead, 2026-11-14): --no-lock never reaches gate_lock; --no-lock --time-tests is refused
    import contextlib
    import io

    def boom(*_a, **_k):
        raise RuntimeError("gate_lock reached")
    saved = proclimit.gate_lock
    proclimit.gate_lock = boom
    try:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            reached = take_lock(True) is not None
        expect("--no-lock does not reach gate_lock, and says so", not reached and NO_LOCK_MSG in err.getvalue())
        try:
            take_lock(False)
            expect("negative: the default path reaches gate_lock", False)
        except RuntimeError:
            expect("negative: the default path reaches gate_lock", True)
    finally:
        proclimit.gate_lock = saved
    for argv, refused in ((["--no-lock", "--time-tests"], True), (["--time-tests"], False),
                          (["--no-lock", "--run"], False)):
        ap = parser()
        try:
            with contextlib.redirect_stderr(io.StringIO()):
                check_args(ap, ap.parse_args(argv))
            got = False
        except SystemExit:
            got = True
        expect(f"{' '.join(argv)} {'is' if refused else 'is not'} refused", got == refused)
    # the entry check (S4's): a forged integrand text is refused
    es = json.loads(ENTRIES.read_text())
    expect("honest: the 107 entries match Rubi's lines", RT.check_entries(es) == [] and len(es) == 107)
    expect("forged integrand text is refused",
           RT.check_entries([dict(es[0], f=es[0]["f"].replace("Sqrt", "Sin"))]) != [])
    print("selftest:", "passed" if ok else "FAILED")
    return 0 if ok else 2


def parser():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--report", action="store_true", help="rewrite the human record from the JSON")
    ap.add_argument("--write-tests", action="store_true")
    ap.add_argument("--time-tests", action="store_true")
    ap.add_argument("--pattern", default="RouteNorm[0-9]*.lean")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--only", default=None, help="comma-separated ids (no record written)")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--secs", type=float, default=300)
    ap.add_argument("--no-lock", action="store_true",
                    help="correctness mode: do not take the gate lock; times are not measurements "
                         "(refused with --time-tests, which is a timing measurement)")
    return ap


def check_args(ap, a):
    """Refuse `--no-lock --time-tests`: a timing measurement takes the gate lock (lead, 2026-11-14)."""
    if a.no_lock and a.time_tests:
        ap.error("--time-tests is a timing measurement: it takes the gate lock (no --no-lock)")
    return a


def main(argv=None):
    ap = parser()
    a = check_args(ap, ap.parse_args(argv))
    if a.selftest:
        return selftest()
    if a.report:
        return report()
    if a.write_tests:
        return write_tests()
    if a.time_tests:
        return time_tests(a.pattern)
    if a.run:
        return run(a.secs, a.jobs, a.only.split(",") if a.only else None, a.no_lock)
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
