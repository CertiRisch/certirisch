"""ADR 0011 S4: run the front end and the producer over Rubi's algebraic-function test files and
write the Lean corpus test (Test/HypCorpus*.lean) and the results (corpus/hyp_results.json,
corpus/HYP_RESULTS.md).

Usage: ~/venvs/risch/bin/python -I scripts/run_hypcorpus.py [--write]

Input: sources/rubi-algebraic/*.m (MIT; SOURCES.md), untrusted data, parsed with
sympy.parsing.mathematica, never run. Every parameter-free entry (only x) is tried; the front
end (scripts/hyp_frontend.py) translates it or refuses with a reason; the producer gives a
certificate or refuses (a nonzero finite residue: stage 2b). For each certificate, the expected
answer (`integral`, `notElementary`, or the refusal at infinity) becomes one `#guard` in Lean,
which decides: the expectation is the producer's, the verdict Lean's.

Rule 14 (T3): an `integral` against a Rubi special-function answer, or a `notElementary` against
a Rubi elementary answer, is printed as a DIFFERENCE and the run exits 1 (stop and report).
"""

import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import hyp_frontend as H  # noqa: E402
from make_expcorpus import ELEMENTARY, split_top  # noqa: E402
from sympy.parsing.mathematica import parse_mathematica  # noqa: E402

RUBI = ROOT / "sources" / "rubi-algebraic"
PER_FILE = 120          # guards per Lean file (memory)


def rubi_kind(F):
    """As the triage (notes/research/adr11-rubi-alg-triage.py): special iff a function outside
    make_expcorpus.ELEMENTARY occurs in Rubi's antiderivative."""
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


def main(argv):
    write = "--write" in argv
    rows, guards = [], []
    cnt = Counter()
    diffs = []
    for fname, lineno, text, f, F in entries():
        rk = rubi_kind(F)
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
            continue
        exp = H.expected(pr, c, cr)
        row.update(outcome=exp, P=str(pr.P), A=str(pr.A), B=str(pr.B), genus=(
            int(H.sp.degree(pr.P, H.x)) + 1) // 2 - 1)
        rows.append(row)
        cnt[("run", exp, rk)] += 1
        if (exp == "integral" and rk == "special") or (exp == "notElementary" and rk == "elementary"):
            diffs.append(row)
        guards.append((fname, lineno, text, H.lean_input(pr), H.lean_cert(c), exp))
    for k, n in sorted(cnt.items(), key=str):
        print(f"  {n:5d}  {k}")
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
        (ROOT / "corpus" / "hyp_results.json").write_text(json.dumps(rows, indent=1) + "\n")
        print("wrote", ", ".join(files), "and corpus/hyp_results.json")
    return 1 if diffs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
