"""ADR 0010 follow-up F2: G0-Q (ADR 0009) on the genus-0 entries of Rubi's algebraic files.

Usage:
    ~/venvs/risch/bin/python -I scripts/run_g0qrubialg.py [--write]

1. Entries: every parameter-free entry (only x) of sources/rubi-algebraic/*.m (MIT; untrusted
   data, parsed with sympy.parsing.mathematica, never run) whose integrand is in one quadratic
   radical field of genus 0: every fractional power has exponent denominator 2, and the
   squarefree parts of the radicands agree and have degree <= 2 (`genus0`, the classification of
   notes/research/adr11-rubi-alg-triage.py, ADR 0011 "Corpus impact": 1,272 entries).
2. The front end (scripts/g0q_frontend.py, untrusted) translates each or refuses with a reason.
3. The expected answer is Rubi's (scripts/make_expcorpus.py's rule): elementary -> `integral`,
   a special function -> `notElementary`. A translated entry whose expectation is not
   `integral` or `notElementary` stops the run (rule 14), as does any front-end error.
4. With --write: Test/G0RubiAlg1.lean ... (PER_FILE guards each: `rischG0With` with the front
   end's certificate, on the expected answer; Lean decides), corpus/g0q_rubialg_results.json
   and corpus/G0Q_RUBIALG_RESULTS.md (every entry: answer, or the refusal and its reason).
Lean is run separately (`lake env lean Test/G0RubiAlgN.lean`): a guard that fails is a
difference from Rubi, to stop on and report.
"""

import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import g0q_frontend as G  # noqa: E402
import sympy as sp  # noqa: E402
from make_expcorpus import ELEMENTARY, rubi_no_result, split_top  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402

RUBI = ROOT / "sources" / "rubi-algebraic"
RESULTS_JSON = ROOT / "corpus" / "g0q_rubialg_results.json"
RESULTS_MD = ROOT / "corpus" / "G0Q_RUBIALG_RESULTS.md"
PER_FILE = 120
x = G.x


def genus0(f):
    """One quadratic radical field of genus 0 (the triage's classification)."""
    if f.atoms(sp.Function) or f.has(sp.E, sp.pi, sp.I):
        return False
    pows = [p for p in f.atoms(sp.Pow) if not p.exp.is_Integer]
    if not pows:
        return False
    S = None
    for p in pows:
        if any(not q.exp.is_Integer for q in p.base.atoms(sp.Pow)):
            return False
        if not (p.exp.is_Rational and p.exp.q == 2):
            return False
        num, den = sp.fraction(sp.cancel(p.base))
        sf = sp.sqf_list(sp.Poly(num * den, x))
        Pp = sp.Integer(sf[0]) / abs(sp.Integer(sf[0]))
        for fac, mult in sf[1]:
            if mult % 2:
                Pp *= fac.as_expr()
        Pp = sp.expand(Pp)
        if S is None:
            S = Pp
        elif sp.simplify(S / Pp).is_constant() and sp.sqrt(sp.simplify(S / Pp)).is_rational:
            pass
        elif sp.cancel(S - Pp) != 0:
            return False
    return not S.is_constant() and sp.degree(S, x) <= 2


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
            if f.free_symbols != {x}:
                continue
            yield path.name, lineno, p[0], f, F


def rubi_expected(F, f=None):
    """`integral`, `notElementary` (a special function), or `noResult` (Rubi's `0`)."""
    if rubi_no_result(F, f):
        return "noResult"
    funcs = {fn.func.__name__ for fn in F.find(lambda e: e.is_Function)}
    return "notElementary" if funcs - ELEMENTARY else "integral"


def main(argv):
    write = "--write" in argv
    rows, guards, stop = [], [], []
    cnt = Counter()
    for fname, lineno, text, f, F in entries():
        if not genus0(f):
            continue
        exp = rubi_expected(F, f)
        row = dict(file=fname, line=lineno, mathematica=text, sympy=str(f), rubi=exp)
        try:
            P = G.translate(str(f))
        except G.Refuse as r:
            row.update(outcome="refused:noCertificate", reason=str(r))
            cnt["refused: " + str(r).split(" [")[0][:60]] += 1
            rows.append(row)
            continue
        except Exception as ex:  # noqa: BLE001
            stop.append(f"{fname}:{lineno}: front-end error {type(ex).__name__}: {ex}")
            continue
        if exp == "noResult":
            stop.append(f"{fname}:{lineno}: Rubi has no result (antiderivative 0); no expectation")
            continue
        name = f"E{len(guards)}"
        row.update(outcome=exp, n=P.n, a=str(P.a), X=str(P.X), Y=str(P.Y), lean_name=name)
        rows.append(row)
        cnt["translated, Rubi " + exp] += 1
        guards.append((fname, lineno, text, name, P, exp))
    print(f"genus-0 entries: {len(rows)}")
    for k, n in cnt.most_common():
        print(f"  {n:5d}  {k}")
    if stop:
        print("STOP: nothing written")
        for s in stop:
            print("  " + s)
        return 1
    if write:
        files = []
        for i in range(0, len(guards), PER_FILE):
            body = [G.LEAN_HEADER.replace(
                "import Risch\n",
                "import Risch\n\n/-! ADR 0010 follow-up F2: Rubi's genus-0 algebraic entries through "
                "G0-Q, generated by\n`scripts/run_g0qrubialg.py --write` (do not edit by hand). Each "
                "`#guard` is Rubi's answer;\nthe certificate and stored problem come from the untrusted "
                "front end and `rischG0With`\nchecks both. -/\n", 1)]
            body.append(f"namespace Risch.G0.RubiAlg{i // PER_FILE + 1}\n")
            for fname, lineno, text, name, P, exp in guards[i:i + PER_FILE]:
                body.append(f"-- {fname}:{lineno}  {text}")
                body.append(P.lean_input(name))
                body.append(f'#guard tag (rischG0With (fun _ => some {P.lean_cert()}) {name}) '
                            f'== "{exp}"\n')
            body.append(f"end Risch.G0.RubiAlg{i // PER_FILE + 1}\n")
            name = f"Test/G0RubiAlg{i // PER_FILE + 1}.lean"
            (ROOT / name).write_text("\n".join(body), encoding="utf-8")
            files.append(name)
        RESULTS_JSON.write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n",
                                encoding="utf-8")
        write_md(rows, cnt)
        print("wrote", ", ".join(files), RESULTS_JSON.relative_to(ROOT), RESULTS_MD.relative_to(ROOT))
    return 0


def write_md(rows, cnt):
    ans = [r for r in rows if r["outcome"] != "refused:noCertificate"]
    ref = [r for r in rows if r["outcome"] == "refused:noCertificate"]
    out = ["# G0-Q on Rubi's genus-0 algebraic entries (ADR 0010 follow-up F2)", "",
           "Generated by `scripts/run_g0qrubialg.py --write`; do not edit by hand. Source: "
           "`sources/rubi-algebraic/` (MIT, `sources/SOURCES.md`). Lean checks: "
           "`Test/G0RubiAlg*.lean`, one `#guard` per answered entry on Rubi's answer.", "",
           f"- **{len(rows)} genus-0 entries**: **{len(ans)} answered** (each Rubi's answer), "
           f"**{len(ref)} refused** by the front end (`noCertificate`).", ""]
    out += ["| outcome | entries |", "|---|---|"]
    for k, n in cnt.most_common():
        out.append(f"| {k} | {n} |")
    out += ["", "## Refused, with the front end's reason", "",
            "| file:line | integrand (Rubi's text) | reason |", "|---|---|---|"]
    for r in ref:
        out.append(f"| {r['file']}:{r['line']} | `{r['mathematica']}` | {r['reason']} |")
    out += ["", "## Answered", "", "| file:line | integrand (Rubi's text) | answer | radicand |",
            "|---|---|---|---|"]
    for r in ans:
        out.append(f"| {r['file']}:{r['line']} | `{r['mathematica']}` | `{r['outcome']}` | "
                   f"`{r['a']}` |")
    RESULTS_MD.write_text("\n".join(out) + "\n", encoding="utf-8")


if __name__ == "__main__":
    sys.exit(main(sys.argv))
