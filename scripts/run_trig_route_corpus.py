"""ADR 0022 S4: Rubi's trig entries with one radical through the trig route (`routeTrig`).

Usage (after `lake build`):
    ~/venvs/risch/bin/python -I scripts/run_trig_route_corpus.py --run [--secs S] [--jobs J]
    ~/venvs/risch/bin/python -I scripts/run_trig_route_corpus.py --write-tests
    ~/venvs/risch/bin/python -I scripts/run_trig_route_corpus.py --time-tests
    ~/venvs/risch/bin/python -I scripts/run_trig_route_corpus.py --selftest

Entries (`corpus/route_trig_entries.json`): the mixed-case spike's 107 Rubi trig entries
(section 4, `sources/rubi-trig/`) that are parameter-free, with one genuine radical and an
`x`-free integrand after `t = tan(qx/2)` (ADR 0022, "Corpus impact"). Each id is
`<file>:<line>`; `--run` re-reads the line from `sources/rubi-trig/` and checks the integrand text
and Rubi's answer kind (elementary, or special: Elliptic/Hypergeometric/AppellF1/...) against the
record before anything else.

`--run`:
1. Each integrand is parsed (SymPy's Mathematica parser; the files are data, never run) and
   rewritten into `ExprK ℚ(i)` as ADR 0018's front end writes trig (`scripts/trig_frontend.py`:
   `sin a = (e^{ia} − e^{−(ia)})/(2i)`, `cos`, `tan = sin/cos`, `cot`, `sec = 1/cos`,
   `csc = 1/sin`), with a rational power `b^c` (`c ∉ ℤ`) written as ADR 0008's sugar
   `exp(c·log b)`.
2. One generated Lean file (`lake env lean`) evaluates the trusted front end on every entry:
   `toTrig e` (ADR 0022 T5) and, on its `e_t`, `toXY` (ADR 0014 F3; `toXYk`, ADR 0017, when
   `toXY` has none), printed as JSON for the producers.
3. The producers (`scripts/route_producers.py`, untrusted: ADR 0014's G0/Sub/Hyp, ADR 0017's
   G0K/HypB/HypK/Sq) read that problem and offer stored parts and certificates.
4. A generated Lean file per entry evaluates `routeTrig pr pr2 e` (ADR 0022 T6) with those
   offers (constant producers), and each entry point's own answer on `toXY e_t`'s problem.
All under scripts/proclimit.py (`--secs`, default 300 s; 6 GB) and the gate lock.

Classification (ADR 0022's stop triggers 3 and 4):
* a routed `integral`/`notElementary` of the opposite kind to Rubi's (elementary vs special), or
  different from the routed entry point's own answer, is a `STOP flip` (exit 1);
* any other entry without a definite routed answer is a `loss`, recorded with its reason;
* fewer than 60 entries answered (`integral`/`notElementary`) is `STOP reach` (exit 1).

Results: corpus/route_trig_results.json and corpus/ROUTE_TRIG_RESULTS.md.

`--write-tests`: the answered entries as Test/RouteTrigNN.lean, one `#guard` per entry on the
routed tag (`tagT (routeTrig pr pr2 e)`), packed by measured routed time (TEST_FILE_SECS per file).
`--time-tests` runs each alone (time and peak memory against the 120 s and 6,144 MB caps).
`--selftest` runs the negative controls of the classifier and of the translation, and the honest
controls.

Untrusted: the translation, the producers and this script. Trusted: the Lean run's answer.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RUBI = ROOT / "sources" / "rubi-trig"
ENTRIES = ROOT / "corpus" / "route_trig_entries.json"
RESULTS_JSON = ROOT / "corpus" / "route_trig_results.json"
RESULTS_MD = ROOT / "corpus" / "ROUTE_TRIG_RESULTS.md"
SCRATCH = Path.home() / "scratch" / "route-trig"
RSS_MB = 6144
REACH_MIN = 60
SPECIAL = re.compile(r"Elliptic|Hypergeometric|AppellF1|Unintegrable|CannotIntegrate")
DEFINITE = ("integral", "notElementary")


# ---------------------------------------------------------------- entries and Rubi's lines

def rubi_line(eid):
    """(integrand, antiderivative) of `<file>:<line>` from sources/rubi-trig/."""
    fname, line = eid.rsplit(":", 1)
    text = (RUBI / fname).read_text(encoding="utf-8", errors="replace").split("\n")[int(line) - 1]
    m = re.match(r"\{(.*?), x, \d+, (.*)\}\s*$", text)
    if not m:
        raise ValueError(f"{eid}: not a Rubi test line")
    return m.group(1), m.group(2)


def rubi_kind(anti):
    return "special" if SPECIAL.search(anti) else "elementary"


def check_entries(entries):
    """Each entry's integrand and answer kind against Rubi's own line."""
    bad = []
    for en in entries:
        f, anti = rubi_line(en["id"])
        if f.replace(" ", "") != en["f"].replace(" ", ""):
            bad.append(f"{en['id']}: integrand {f!r} is not the record's {en['f']!r}")
        if rubi_kind(anti) != en["answer"]:
            bad.append(f"{en['id']}: Rubi's answer kind {rubi_kind(anti)} is not {en['answer']}")
    return bad


# ---------------------------------------------------------------- the translation to ExprK ℚ(i)

def translate(fs):
    """Rubi's integrand text as an ExprK tree (trig_frontend's tuples), ADR 0018's spelling."""
    import sympy as sp
    import trig_frontend as TF
    from sympy.parsing.mathematica import parse_mathematica

    def conv(e):
        c0 = TF.number(e)
        if c0 is not None:
            return c0
        if e == TF.x:
            return TF.X
        if isinstance(e, sp.Add):
            return TF.fold("add", [conv(a) for a in e.args])
        if isinstance(e, sp.Mul):
            coeff, rest = e.as_coeff_Mul()
            if coeff != 1:
                r = conv(rest)
                return TF.neg(r) if coeff == -1 else TF.mul(TF.number(coeff), r)
            nums, dens = [], []
            for f in e.args:
                if isinstance(f, sp.Pow) and f.exp == -1:
                    dens.append(conv(f.base))
                else:
                    nums.append(conv(f))
            if not nums:
                return TF.fold("mul", [TF.inv(d) for d in dens])
            out = TF.fold("mul", nums)
            return TF.dv(out, TF.fold("mul", dens)) if dens else out
        if isinstance(e, sp.Pow):
            n = e.exp
            if n.is_Integer:
                b = conv(e.base)
                return TF.inv(b) if n == -1 else ("zpow", b, int(n))
            if n.is_Rational:   # ADR 0008's sugar: b^c = exp(c·log b)
                return ("exp", TF.mul(TF.cst(Fraction(int(n.p), int(n.q))), ("log", conv(e.base))))
            raise TF.Reject(f"power {e}")
        trig = {sp.sin: TF.sinT, sp.cos: TF.cosT,
                sp.tan: lambda a: TF.dv(TF.sinT(a), TF.cosT(a)),
                sp.cot: lambda a: TF.dv(TF.cosT(a), TF.sinT(a)),
                sp.sec: lambda a: TF.inv(TF.cosT(a)), sp.csc: lambda a: TF.inv(TF.sinT(a))}
        for head, tr in trig.items():
            if isinstance(e, head):
                return tr(conv(e.args[0]))
        raise TF.Reject(f"no rewriting for {type(e).__name__}: {e}")

    return conv(parse_mathematica(fs).subs(sp.Symbol("x"), TF.x))


def frac_lean(q):
    return f"({q.numerator})" if q.denominator == 1 else f"({q.numerator}/{q.denominator})"


def to_lean(t):
    """An ExprK tree as Lean text over the generated files' helpers (`xK`, `iK`, `qK`, `cK`)."""
    k = t[0]
    if k == "x":
        return "xK"
    if k == "cst":
        re_, im_ = t[1], t[2]
        if im_ == 0:
            return f"(qK {frac_lean(re_)})"
        if re_ == 0 and im_ == 1:
            return "iK"
        return f"(cK {frac_lean(re_)} {frac_lean(im_)})"
    if k in ("add", "mul"):
        return f"(.{k} {to_lean(t[1])} {to_lean(t[2])})"
    if k in ("neg", "inv", "exp", "log"):
        return f"(.{k} {to_lean(t[1])})"
    if k == "zpow":
        return f"(.zpow {to_lean(t[1])} ({t[2]}))"
    raise ValueError(k)


def mp_eval(t, z):
    """The tree's value at a complex point (principal branches), for the translation check."""
    import mpmath as mp
    k = t[0]
    if k == "x":
        return z
    if k == "cst":
        return mp.mpc(mp.mpf(t[1].numerator) / t[1].denominator, mp.mpf(t[2].numerator) / t[2].denominator)
    if k == "add":
        return mp_eval(t[1], z) + mp_eval(t[2], z)
    if k == "mul":
        return mp_eval(t[1], z) * mp_eval(t[2], z)
    if k == "neg":
        return -mp_eval(t[1], z)
    if k == "inv":
        return 1 / mp_eval(t[1], z)
    if k == "zpow":
        return mp_eval(t[1], z) ** t[2]
    if k == "exp":
        return mp.exp(mp_eval(t[1], z))
    if k == "log":
        return mp.log(mp_eval(t[1], z))
    raise ValueError(k)


POINTS = [("0.6", "0.2"), ("1.3", "0.4"), ("0.45", "0.05")]


def translation_residual(fs, tree):
    """max relative |tree(z) − f(z)| at POINTS (f: SymPy's own parse of Rubi's text)."""
    import mpmath as mp
    import sympy as sp
    from sympy.parsing.mathematica import parse_mathematica
    mp.mp.dps = 30
    f = parse_mathematica(fs)
    xs = sp.Symbol("x")
    worst = 0
    for re_, im_ in POINTS:
        z = mp.mpc(re_, im_)
        fv = complex(sp.N(f.subs(xs, sp.Float(re_, 30) + sp.I * sp.Float(im_, 30)), 30))
        tv = complex(mp_eval(tree, z))
        worst = max(worst, abs(tv - fv) / max(1.0, abs(fv)))
    return worst


# ---------------------------------------------------------------- Lean: the front end (step 2)

HELPERS = """
/-! Helpers for `ExprK ℚ(i)` as ADR 0018's front end writes it (`scripts/trig_frontend.py`). -/
abbrev EK := Risch.M2I.ExprK Risch.Trig.QI
def xK : EK := .x
def iK : EK := .cst Risch.Trig.ι
def qK (r : ℚ) : EK := .cst ((r : ℚ) : Risch.Trig.QI)
def cK (a b : ℚ) : EK := .cst ((a : Risch.Trig.QI) + (b : Risch.Trig.QI) * Risch.Trig.ι)
"""

PROBE_HEADER = """import Risch
import Lean.Data.Json

/-! Generated by scripts/run_trig_route_corpus.py (ADR 0022 S4, step 2); do not edit by hand. -/

open Lean Risch Risch.Build Risch.G0 Risch.Route Risch.Trig
""" + HELPERS + """
namespace TrigProbe

def showPoly {K : Type} [Field K] [DecidableEq K] (sc : K → String) (var : String)
    (p : Poly K) : String :=
  let terms := (List.range (p.natDegree + 1)).reverse.filterMap fun i =>
    let c := p.coeff i
    if c = 0 then none
    else some (if i = 0 then s!"({sc c})" else if i = 1 then s!"({sc c})*{var}"
      else s!"({sc c})*{var}^{i}")
  if terms.isEmpty then "0" else " + ".intercalate terms

def showL0 (a : Lvl 0) : String :=
  let f : Frac ℚ := Risch.Exp.ofL0 a
  if f.1.den = 1 then showPoly (fun q : ℚ => toString q) "x" f.1.num
  else s!"({showPoly (fun q : ℚ => toString q) "x" f.1.num})/({showPoly (fun q : ℚ => toString q) "x" f.1.den})"

def xyJson : XYExpr → Json
  | .x => Json.arr #["x"]
  | .y => Json.arr #["y"]
  | .gen i => Json.arr #["gen", (i : Nat)]
  | .rat q => Json.arr #["rat", toString q]
  | .add a b => Json.arr #["add", xyJson a, xyJson b]
  | .neg a => Json.arr #["neg", xyJson a]
  | .mul a b => Json.arr #["mul", xyJson a, xyJson b]
  | .inv a => Json.arr #["inv", xyJson a]
  | .pow a k => Json.arr #["pow", xyJson a, (k : Nat)]

def xykJson : Risch.Sqrt.XYkExpr → Json
  | .x => Json.arr #["x"]
  | .y i => Json.arr #["y", (i : Nat)]
  | .rat q => Json.arr #["rat", Json.str s!"{q}"]
  | .add a b => Json.arr #["add", xykJson a, xykJson b]
  | .neg a => Json.arr #["neg", xykJson a]
  | .mul a b => Json.arr #["mul", xykJson a, xykJson b]
  | .inv a => Json.arr #["inv", xykJson a]
  | .pow a k => Json.arr #["pow", xykJson a, (k : Nat)]

def kindJson : RouteKind → Json
  | .g0 => Json.arr #["g0"]
  | .sub (.exp q) => Json.arr #["sub-exp", toString q]
  | .sub .log => Json.arr #["sub-log"]

def showExpr : Risch.Build.Expr → String
  | .x => "x"
  | .rat q => s!"({q})"
  | .add a b => s!"({showExpr a} + {showExpr b})"
  | .mul a b => s!"({showExpr a})*({showExpr b})"
  | .neg a => s!"(-{showExpr a})"
  | .inv a => s!"1/({showExpr a})"
  | .zpow a k => s!"({showExpr a})**({k})"
  | .exp a => s!"exp({showExpr a})"
  | .log a => s!"log({showExpr a})"

/-- `toTrig e` and, on its `e_t`, `toXY` (or `toXYk`), as one JSON line. -/
def probe (id : String) (e : EK) : String :=
  match toTrig e with
  | none => (Json.mkObj [("id", id), ("toTrig", Json.null)]).compress
  | some p =>
    let xy : Json := match toXY p.et with
      | none => Json.null
      | some r => Json.mkObj [("kind", kindJson r.kind), ("n", (r.n : Nat)), ("a", Json.str (showL0 r.a)),
          ("steps", Json.arr (r.src.steps.map fun st => Json.arr #[
            Json.str (match st.kind with | .log => "log" | .exp => "exp"), xyJson st.arg]).toArray),
          ("f", xyJson r.src.f)]
    let xyk : Json := match toXY p.et, toXYk p.et with
      | none, some r => Json.mkObj [("P", Json.arr (r.P.map fun a => Json.str (showL0 a)).toArray),
          ("src", xykJson r.src)]
      | _, _ => Json.null
    (Json.mkObj [("id", id), ("toTrig", Json.mkObj [("q", toString p.q), ("aT", showL0 p.aT),
      ("gammas", Json.arr (p.terms.map fun t => Json.str (toString t.1)).toArray),
      ("et", showExpr p.et)]), ("xy", xy), ("xyk", xyk)]).compress

end TrigProbe
"""


def probe_file(rows):
    out = [PROBE_HEADER]
    for i, r in enumerate(rows):
        out.append(f"def e{i} : EK := {r['e_lean']}\n#eval IO.println (TrigProbe.probe {json.dumps(r['id'])} e{i})\n")
    return "\n".join(out)


def run_probe(rows, secs):
    SCRATCH.mkdir(parents=True, exist_ok=True)
    src = SCRATCH / "Probe.lean"
    src.write_text(probe_file(rows))
    st, t, rss, rc, out, err = proclimit.run_limited(
        ["lake", "env", "lean", str(src)], secs, RSS_MB, cwd=ROOT)
    if st != "ok" or rc != 0:
        raise SystemExit(f"probe file failed ({st}, rc {rc}, {t:.0f} s):\n{(out + err)[:3000]}")
    res = {}
    for line in out.splitlines():
        if line.startswith("{"):
            j = json.loads(line)
            res[j["id"]] = j
    return res, round(t, 1), round(rss)


# ---------------------------------------------------------------- producers (step 3)

def produce_all(row):
    """Every producer that applies to `toXY e_t`'s (or `toXYk e_t`'s) problem: the keyword
    arguments of run_route_corpus.lean_file2, and the producers' refusal reasons."""
    import route_producers as RP
    kw, why = {}, []
    xy, xyk = row.get("xy"), row.get("xyk")

    def attempt(key, fn, *args):
        try:
            kw[key] = fn(*args)
        except RP.Refuse as ex:
            why.append(str(ex))
        except Exception as ex:  # noqa: BLE001 - an untrusted producer's crash is a refusal
            why.append(f"{key}: producer error {type(ex).__name__}: {str(ex)[:120]}")
    if xy:
        if xy["kind"][0] == "g0":
            attempt("g0", RP.produce_g0, xy)
            attempt("hyp", RP.produce_hyp, xy)
            attempt("g0k", RP.produce_g0k, xy)
            attempt("hypB", RP.produce_hypB, xy)
            attempt("hypK", RP.produce_hypK, xy)
        else:
            attempt("sub", RP.produce_sub, xy)
    elif xyk:
        attempt("sq", RP.produce_sq, xyk)
    return kw, why


# ---------------------------------------------------------------- Lean: the routed run (step 4)

ET_EXPR = "(((Risch.Trig.toTrig eK).map (·.et)).getD (.rat 0))"

TRIG_DEFS = HELPERS + """
/-- ADR 0022's answer: `noRoute`, or `routeExpr2`'s tag on `e_t`. -/
def tagT {e : EK} : Risch.Trig.TrigRouted e → String
  | .noRoute => "noRoute"
  | .routed _ _ r => tag2 r

"""


def routed_file(e_lean, xy, kw):
    """The generated file: `eK` (the integrand), `e` (its `e_t`, computed by `toTrig`), the
    producers' offers as constants, the entry points' own answers on `toXY e`'s problem (RAW0:
    G0's and Hyp's; RAW: G0K's, HypB's, HypK's, Sq's) and `routeTrig pr pr2 eK` (ROUTED)."""
    import run_route_corpus as RRC
    base = {k: kw.get(k) for k in ("g0", "sub", "hyp")}
    new = {k: kw.get(k) for k in ("hypB", "g0k", "hypK", "sq")}
    text = RRC.lean_file2(ET_EXPR, xy["kind"] if xy else None, **base, **new)
    text = text.replace("def e : Expr :=", TRIG_DEFS + f"def eK : EK := {e_lean}\n\ndef e : Expr :=", 1)
    text = text.replace("tag2 (routeExpr2 pr pr2 e)", "tagT (Risch.Trig.routeTrig pr pr2 eK)", 1)
    raw0 = ('(match toXY e with | some p => s!"g0 {match pr.g0 p with | some (s, c) => '
            'tagG (rischG0With (fun _ => some c) (p.toG0 s)) | none => "none"} hyp {if p.n = 2 then '
            'match pr.hyp p with | some (s, c) => tagH (rischHyp (fun _ => some c) (p.toHyp s)) '
            '| none => "none" else "none"}" | none => "toXY none")')
    text = text.replace('  IO.println s!"RAW {raw}"',
                        f'  IO.println s!"RAW {{raw}}"\n  IO.println s!"RAW0 {{{raw0}}}"', 1)
    return text


def run_routed(eid, text, secs):
    SCRATCH.mkdir(parents=True, exist_ok=True)
    src = SCRATCH / (re.sub(r"[^A-Za-z0-9]", "_", eid) + ".lean")
    src.write_text(text)
    st, t, rss, rc, out, err = proclimit.run_limited(
        ["lake", "env", "lean", str(src)], secs, RSS_MB, cwd=ROOT)
    res = {"status": st, "wall_secs": round(t, 2), "rss_mb": round(rss), "file": str(src)}
    if st != "ok" or rc != 0:
        res["routed"] = "leanError" if st == "ok" else st
        res["detail"] = (out + err).strip()[:600]
        return res
    for line in out.splitlines():
        for key in ("ROUTED", "RAW0", "RAW", "ENTRY_MS", "MS"):
            if line.startswith(key + " "):
                res[key.lower()] = line[len(key) + 1:]
    res["routed_secs"] = int(res.get("ms", "0")) / 1000
    res["entry_secs"] = int(res.get("entry_ms", "0")) / 1000
    if "routed" not in res:
        res["routed"], res["detail"] = "leanError", (out + err).strip()[:600]
    return res


# ---------------------------------------------------------------- classification

def verdict_of(tag):
    """`integral`, `notElementary` or None from a routed tag (`tag2`/`tagT`)."""
    if not tag:
        return None
    last = tag.split()[-1]
    return {"integral": "integral", "notElementary": "notElementary",
            "integralLog": "integral", "notElementaryLog": "notElementary",
            "integralLogK": "integral"}.get(last)


def own_answers(row):
    """The entry points' own definite answers printed by the routed run (RAW0, RAW)."""
    rt = row.get("routed") or {}
    words = (rt.get("raw0", "") + " " + rt.get("raw", "")).split()
    out = {}
    for name, val in zip(words, words[1:]):
        if name in ("g0", "hyp", "g0k", "hypB", "hypK", "sq"):
            v = verdict_of(val if val not in ("stage2a",) else "")
            out[name] = v
    # HypB's stage-2a answer is printed as "hypB stage2a integral"
    m = re.search(r"hypB stage2a (\w+)", rt.get("raw", ""))
    if m:
        out["hypB"] = verdict_of(m.group(1))
    return out


def classify(row):
    """Issues for one row: `STOP flip` (stop trigger 3), `loss` (recorded with a reason)."""
    rt = (row.get("routed") or {}).get("routed", "")
    v = verdict_of(rt)
    want = {"elementary": "integral", "special": "notElementary"}[row["answer"]]
    if v is not None:
        issues = []
        if v != want:
            issues.append(f"STOP flip: routed {rt}, Rubi's answer is {row['answer']}")
        route = rt.split()[1] if rt.startswith("base ") else rt.split()[0]
        own = own_answers(row).get(route)
        if own is not None and own != v:
            issues.append(f"STOP flip: routed {rt}, the entry point's own answer is {own}")
        return issues
    if not row.get("toTrig"):
        return ["loss: toTrig refuses the integrand"]
    if not (row.get("xy") or row.get("xyk")):
        return ["loss: toXY and toXYk have no problem for e_t"]
    reason = "; ".join(row.get("refusals") or [])
    if rt in ("leanError", "timeout", "memory"):
        reason = f"the routed run: {rt}" + (f"; {reason}" if reason else "")
    return [f"loss: routed {rt or 'not run'}" + (f" ({reason})" if reason else "")]


# ---------------------------------------------------------------- the run and the record

def run(secs, jobs, only=None):
    """Steps 1-4 on every entry; writes the record. Exit 1 on a STOP row or STOP reach."""
    from concurrent.futures import ThreadPoolExecutor
    entries = json.loads(ENTRIES.read_text())
    bad = check_entries(entries)
    if bad:
        print("the entries do not match Rubi's lines:\n" + "\n".join(bad))
        return 1
    if only:
        entries = [en for en in entries if en["id"] in only]
    proclimit.gate_lock("run_trig_route_corpus")
    rows = []
    for en in entries:
        row = {"id": en["id"], "f": en["f"], "answer": en["answer"], "spike_class": en["spike_class"]}
        try:
            tree = translate(en["f"])
            row["e_lean"] = to_lean(tree)
            row["translation_residual"] = translation_residual(en["f"], tree)
        except Exception as ex:  # noqa: BLE001
            row["translation_error"] = f"{type(ex).__name__}: {ex}"
        rows.append(row)
    ok = [r for r in rows if "e_lean" in r and r["translation_residual"] < 1e-12]
    res, t, rss = run_probe(ok, secs)
    print(f"front end: {len(ok)} entries in one file, {t} s, peak {rss} MB", file=sys.stderr)
    texts = {}
    for row in ok:
        pj = res.get(row["id"], {})
        row["toTrig"], row["xy"], row["xyk"] = pj.get("toTrig"), pj.get("xy"), pj.get("xyk")
        if not row["toTrig"] or not (row["xy"] or row["xyk"]):
            continue
        kw, why = produce_all(row)
        row["producers"] = sorted(kw)
        row["refusals"] = why
        texts[row["id"]] = routed_file(row["e_lean"], row["xy"], kw)
        print(row["id"], "offers", sorted(kw), file=sys.stderr, flush=True)

    def go(row):
        if row["id"] in texts:
            row["routed"] = run_routed(row["id"], texts[row["id"]], secs)
        row["issues"] = classify(row) if "e_lean" in row else [f"loss: translation ({row.get('translation_error')})"]
        print(row["id"], (row.get("routed") or {}).get("routed", ""), "; ".join(row["issues"]),
              file=sys.stderr, flush=True)
    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(go, rows))
    if only:
        print(json.dumps(rows, indent=1, ensure_ascii=False))
        return 0
    return report(rows, t, rss)


def report(rows, probe_secs, probe_rss):
    answered = [r for r in rows if verdict_of((r.get("routed") or {}).get("routed"))]
    stop = [r for r in rows if any(i.startswith("STOP") for i in r["issues"])]
    reach_stop = len(answered) < REACH_MIN
    RESULTS_JSON.write_text(json.dumps({
        "about": "ADR 0022 S4: Rubi's trig entries with one radical through routeTrig "
                 "(scripts/run_trig_route_corpus.py; translation and producers untrusted)",
        "front_end": {"secs": probe_secs, "rss_mb": probe_rss},
        "answered": len(answered), "reach_min": REACH_MIN, "rows": rows},
        indent=1, ensure_ascii=False) + "\n")
    by = {}
    for r in rows:
        k = (r["answer"], (r.get("routed") or {}).get("routed") or
             ("toTrig none" if r.get("toTrig") is None and "e_lean" in r else "no routed run"))
        by[k] = by.get(k, 0) + 1
    L = ["# Rubi's trig entries with one radical through the trig route (ADR 0022, S4)", "",
         "Generated by `scripts/run_trig_route_corpus.py --run`: the mixed-case spike's "
         f"{len(rows)} entries", "(`corpus/route_trig_entries.json`, each checked against its line "
         "in `sources/rubi-trig/`), written as", "`ExprK ℚ(i)` in ADR 0018's spelling, through "
         "`toTrig`, `toXY` on `e_t`, the producers", "(`scripts/route_producers.py`, untrusted) and "
         "`routeTrig pr pr2 e` (Lean). Full record:", "`corpus/route_trig_results.json`.", "",
         f"**Answered through the Lean entry points: {len(answered)} of {len(rows)}** "
         f"(stop trigger 4: below {REACH_MIN} is a stop).", "",
         "| Rubi's answer | routed tag (or why none) | entries |", "|---|---|---|"]
    L += [f"| {a} | {o} | {n} |" for (a, o), n in sorted(by.items())]
    routable = [r for r in rows if r.get("xy")]
    nonpoly = [r for r in routable if ")/(" in r["xy"]["a"]]
    L += ["", f"**Radicands:** of the {len(routable)} entries routed by `toXY` (all `g0`, `n = 2`), "
          f"{len(nonpoly)} have a radicand `a_t` that is", "a rational function of `t`, not a polynomial "
          "(e.g. `sin x = 2t/(1 + t²)`): Hyp's `checkCurve` (and so", "HypB and HypK, and their "
          "producers) needs a polynomial of degree ≥ 3, and only G0 (squarefree part of", "degree ≤ 2) "
          "accepts a rational radicand. The spike reduced `a_t` to its squarefree polynomial part `P` "
          "before", "calling the producers; neither `toTrig` (T5) nor `toXY` (ADR 0014 F3) does."]
    L += ["", "## Stop triggers", ""]
    L += [f"- {r['id']} (`{r['f']}`): {'; '.join(r['issues'])}" for r in stop] or ["No flip (stop trigger 3)."]
    if reach_stop:
        L += [f"- **STOP reach** (stop trigger 4): {len(answered)} answered, below {REACH_MIN}."]
    L += ["", "## Losses with their reasons", ""]
    L += [f"- {r['id']} (`{r['f']}`; spike: {r['spike_class']}): {'; '.join(r['issues'])}"
          for r in rows if any(i.startswith("loss") for i in r["issues"])] or ["None."]
    secs_r = sorted(((r.get("routed") or {}).get("routed_secs", 0) for r in rows), reverse=True)
    peak = max(((r.get("routed") or {}).get("rss_mb", 0) for r in rows), default=0)
    L += ["", f"Front end (one file, {len([r for r in rows if 'e_lean' in r])} entries): {probe_secs} s, "
          f"peak {probe_rss} MB. Slowest routed runs (s): {secs_r[:5]}; peak memory per routed "
          f"file {peak} MB."]
    RESULTS_MD.write_text("\n".join(L) + "\n")
    print(f"answered {len(answered)} of {len(rows)}; {by}")
    print(f"STOP rows: {[(r['id'], r['issues']) for r in stop]}")
    return 1 if stop or reach_stop else 0


# ---------------------------------------------------------------- Test/ files

TEST_FILE_SECS = 40.0


def write_tests():
    """The answered entries as Test/RouteTrigNN.lean: one `#guard` per entry on its routed tag,
    packed by the measured routed time (first-fit decreasing, TEST_FILE_SECS per file)."""
    import run_route_corpus as RRC
    data = json.loads(RESULTS_JSON.read_text())
    rows = [r for r in data["rows"] if verdict_of((r.get("routed") or {}).get("routed"))
            and not any(i.startswith("STOP") for i in r["issues"])]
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
    for old in (ROOT / "Test").glob("RouteTrig[0-9]*.lean"):
        old.unlink()
    order = {r["id"]: i for i, r in enumerate(rows)}
    hdr = RRC.LEAN_HEADER.split("/-! Generated", 1)[0] + RRC.LEAN_HEADER.split("do not edit by hand. -/", 1)[1]
    for k, (t, rs) in enumerate(bins, 1):
        facts, bodies = [], []
        for r in sorted(rs, key=lambda r: order[r["id"]]):
            text = Path(r["routed"]["file"]).read_text()
            for line in text.splitlines():
                if line.startswith("instance : Fact") and line not in facts:
                    facts.append(line)
            body = text[text.index("def eK : EK"):text.index("#eval show IO Unit")].rstrip()
            ns = "E" + re.sub(r"[^A-Za-z0-9]", "_", r["id"])  # a Lean name cannot start with a digit
            bodies.append(f"namespace {ns}\n\n-- {r['id']}: `{r['f']}` (Rubi: {r['answer']})\n{body}\n\n"
                          f"#guard tagT (Risch.Trig.routeTrig pr pr2 eK) == \"{r['routed']['routed']}\"\n\n"
                          f"end {ns}\n")
        doc = (f"/-!\n# ADR 0022 S4: Rubi's trig entries with one radical through `routeTrig` (part {k} "
               f"of {len(bins)})\n\nGenerated by `scripts/run_trig_route_corpus.py --write-tests` from\n"
               "`corpus/route_trig_results.json`; do not edit by hand. Each entry: the integrand `eK` "
               "(`ExprK ℚ(i)`,\nADR 0018's spelling), its `e_t` (computed by `toTrig`), the producers' "
               "offers (untrusted, as\nconstants), and one `#guard` on `routeTrig`'s answer.\n-/\n\n")
        text = (hdr.replace("import Risch\n", "import Risch\n\n" + doc, 1) + "\n".join(facts) + "\n"
                + TRIG_DEFS + f"namespace Risch.Trig.RouteCorpus{k:02d}\n\n" + "\n".join(bodies)
                + f"\nend Risch.Trig.RouteCorpus{k:02d}\n")
        f = ROOT / "Test" / f"RouteTrig{k:02d}.lean"
        f.write_text(text)
        print(f"{f.relative_to(ROOT)}: {len(rs)} entries, about {t:.0f} s of routed runs")
    return 0


def time_tests(pattern="RouteTrig[0-9]*.lean"):
    """Each test file alone (`lake env lean`) under the gate lock: time and peak memory."""
    proclimit.gate_lock("run_trig_route_corpus --time-tests")
    worst = 0
    for f in sorted((ROOT / "Test").glob(pattern)):
        st, t, rss, rc, out, err = proclimit.run_limited(
            ["lake", "env", "lean", str(f.relative_to(ROOT))], 600, proclimit.LEAN_RSS_MB, cwd=ROOT)
        ok = st == "ok" and rc == 0
        print(f"{f.relative_to(ROOT)}: {'ok' if ok else 'FAILED ' + st} {t:.1f} s, peak {rss:.0f} MB"
              + ("" if ok else "\n" + (out + err)[:800]))
        worst = max(worst, 0 if ok and rss <= RSS_MB and t < 120 else 1)
    return worst


# ---------------------------------------------------------------- self-test (rule 9)

def selftest():
    """Negative controls (each must be flagged) and honest controls, on the classifier, the
    entry check and the translation check. Python only (no Lean)."""
    ok = True

    def expect(name, cond):
        nonlocal ok
        print(("ok   " if cond else "FAIL ") + name)
        ok &= bool(cond)

    def row(answer, routed, raw0="", raw="", **kw):
        return {"answer": answer, "toTrig": {"q": "1"}, "xy": {"kind": ["g0"]},
                "routed": {"routed": routed, "raw0": raw0, "raw": raw}, **kw}
    # honest
    expect("honest: G0 integral on an elementary entry",
           classify(row("elementary", "base g0 integral", "g0 integral hyp none")) == [])
    expect("honest: Hyp notElementary on a special entry",
           classify(row("special", "base hyp notElementary", "g0 none hyp notElementary")) == [])
    expect("honest: HypK integralLogK on an elementary entry",
           classify(row("elementary", "hypK integralLogK", "", "hypK integralLogK")) == [])
    # flips against Rubi's kind
    expect("flip: integral on a special entry",
           any(i.startswith("STOP flip") for i in classify(row("special", "base hyp integral"))))
    expect("flip: notElementary on an elementary entry",
           any(i.startswith("STOP flip") for i in classify(row("elementary", "base hyp notElementary"))))
    expect("flip: HypB's notElementaryLog on an elementary entry",
           any(i.startswith("STOP flip") for i in classify(row("elementary", "hypB notElementaryLog"))))
    # flip against the entry point's own answer
    expect("flip: routed integral, G0's own answer notElementary",
           any("own answer" in i for i in classify(row("elementary", "base g0 integral",
                                                           "g0 notElementary hyp none"))))
    # losses carry a reason
    lo = classify({"answer": "elementary", "toTrig": {"q": "1"}, "xy": {"kind": ["g0"]},
                   "refusals": ["hyp: the radicand is not a polynomial of degree ≥ 3"],
                   "routed": {"routed": "base direct report", "raw0": "", "raw": ""}})
    expect("loss: a report with the producers' refusal as its reason",
           lo and lo[0].startswith("loss") and "not a polynomial" in lo[0])
    expect("loss: toTrig none", classify({"answer": "elementary", "toTrig": None})[0].startswith("loss"))
    expect("loss: a routed timeout is not an answer",
           classify(row("elementary", "timeout"))[0].startswith("loss"))
    # the entry check: a forged integrand text and a forged answer kind are refused
    es = json.loads(ENTRIES.read_text())
    expect("honest: the 107 entries match Rubi's lines", check_entries(es) == [] and len(es) == 107)
    forged = [dict(es[0], f=es[0]["f"].replace("Sqrt", "Sin"))]
    expect("forged integrand text is refused", check_entries(forged) != [])
    special = next(e for e in es if e["answer"] == "special")
    expect("forged answer kind (special -> elementary) is refused",
           check_entries([dict(special, answer="elementary")]) != [])
    # the translation check: a wrong tree has a large residual
    import trig_frontend as TF
    f = es[0]["f"]
    t = translate(f)
    expect("honest: the translation's residual is below 1e-12", translation_residual(f, t) < 1e-12)
    expect("forged translation (an extra factor 2) has a large residual",
           translation_residual(f, TF.mul(TF.cst(2), t)) > 1e-3)
    expect("forged translation (cos for sin) has a large residual",
           translation_residual("Sqrt[Sin[x]]", translate("Sqrt[Cos[x]]")) > 1e-3)
    print("selftest:", "passed" if ok else "FAILED")
    return 0 if ok else 2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--probe", action="store_true")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--write-tests", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--report", action="store_true", help="rewrite the record from the JSON")
    ap.add_argument("--time-tests", action="store_true")
    ap.add_argument("--pattern", default="RouteTrig[0-9]*.lean")
    ap.add_argument("--only", default=None, help="comma-separated ids (no record written)")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--secs", type=float, default=300)
    a = ap.parse_args()
    if a.report:
        d = json.loads(RESULTS_JSON.read_text())
        return report(d["rows"], d["front_end"]["secs"], d["front_end"]["rss_mb"])
    if a.selftest:
        return selftest()
    if a.write_tests:
        return write_tests()
    if a.time_tests:
        return time_tests(a.pattern)
    if a.run:
        return run(a.secs, a.jobs, a.only.split(",") if a.only else None)
    entries = json.loads(ENTRIES.read_text())
    bad = check_entries(entries)
    if bad:
        print("\n".join(bad))
        return 1
    if a.probe:
        proclimit.gate_lock("run_trig_route_corpus")
        rows = []
        for en in entries:
            tree = translate(en["f"])
            rows.append({"id": en["id"], "e_lean": to_lean(tree),
                         "translation_residual": translation_residual(en["f"], tree)})
        res, t, rss = run_probe(rows, a.secs)
        print(json.dumps({"secs": t, "rss": rss}))
        for r in rows:
            print(json.dumps({**r, **res.get(r["id"], {})})[:400])
        return 0


if __name__ == "__main__":
    sys.exit(main())
