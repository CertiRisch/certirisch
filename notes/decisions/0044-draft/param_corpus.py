"""ADR 0044 reach (scratch, untrusted producer): the log-only parametric Rubi entries as ExprK (QT k).

Usage: param_corpus.py OUT.json
Entries: the 490 "param, log tower only" entries of ~/scratch/rubi-explog (classify.py/aggregate.py
over Rubi's "2 Exponentials" + "3 Logarithms", the pinned commit). Parameters (sorted names) are
`cvar k i` of `QT k`, k + 1 = their number. Trees: "x", ["cst", "p/q"], ["par", i], ["add"|"mul", a, b],
["neg"|"inv"|"exp"|"log", a], ["zpow", a, "k"].
"""
import json, sys
from pathlib import Path

sys.path.insert(0, str(Path.home() / "scratch" / "rubi-explog"))
import sympy as sp
from sympy.parsing.mathematica import parse_mathematica
from classify import entries
from aggregate import klass

x = sp.Symbol("x")
DL = Path.home() / "scratch" / "rubi-explog" / "dl"


class Reject(Exception):
    pass


def tree(e, par):
    if e == x:
        return "x"
    if e.is_Rational:
        return ["cst", f"{e.p}/{e.q}"]
    if e.is_Symbol:
        return ["par", par[str(e)]]
    if not e.has(x) and e.is_number:
        raise Reject(f"constant {e}")
    if isinstance(e, sp.Add):
        a = [tree(t, par) for t in e.args]
        out = a[0]
        for t in a[1:]:
            out = ["add", out, t]
        return out
    if isinstance(e, sp.Mul):
        out = None
        for f in e.args:
            if isinstance(f, sp.Pow) and f.exp == -1:
                t = ["inv", tree(f.base, par)]
            elif f == -1:
                t = ["cst", "-1/1"]
            else:
                t = tree(f, par)
            out = t if out is None else ["mul", out, t]
        return out
    if isinstance(e, sp.Pow):
        if not e.exp.is_Integer:
            raise Reject(f"power {e}")
        b = tree(e.base, par)
        return ["inv", b] if e.exp == -1 else ["zpow", b, str(int(e.exp))]
    if isinstance(e, sp.log):
        return ["log", tree(e.args[0], par)]
    if isinstance(e, sp.exp):
        return ["exp", tree(e.args[0], par)]
    raise Reject(f"head {type(e).__name__}")


def main(out):
    import classify
    rows = []
    for fname, line, fs, Fs in entries(DL):
        r = classify.work((fname, line, fs, Fs))
        if not klass(r).startswith("param, log tower only"):
            continue
        f = parse_mathematica(fs)
        names = sorted(str(s) for s in f.free_symbols - {x})
        par = {n: i for i, n in enumerate(names)}
        row = {"id": f"P-{fname.split()[0]}-{line}", "file": fname, "line": line,
               "rubi_integrand": fs, "rubi_antiderivative": Fs, "params": names,
               "k": len(names) - 1, "rubi_elementary": r["F_elementary"]}
        try:
            row["e"] = tree(f, par)
        except Reject as ex:
            row["producer_reject"] = str(ex)
        rows.append(row)
    Path(out).write_text(json.dumps(rows, indent=0, ensure_ascii=False))
    print(len(rows), "entries;", sum("e" in r for r in rows), "written;",
          "max k", max(r["k"] for r in rows))


if __name__ == "__main__":
    main(sys.argv[1])
