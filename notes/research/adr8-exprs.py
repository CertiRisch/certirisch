"""Emit ADR 0008 expressions from the exp/log corpus (untrusted research tool; SymPy).

For ADR 0008's cost runs (T2 in S2, T2b in S5): each corpus entry's `f_sympy` is parsed without
evaluation, desugared exactly as the prototype does (`tower-construction-proto.py`, `desugar`:
`log(a^c) = c log a` for rational `c`, then `a^c = exp(c log a)` for non-integer `c`), and
written as the JSON tree `Scripts/ExpCorpus.lean` reads in its `adr8` mode: a string is a
rational or "x"; an array is ["+", a, b, ...], ["*", a, b, ...], ["neg", a], ["^", a, k] with an
integer k, ["exp", a] or ["log", a]. Entries with other functions (sin, sinh, ...) or constants
other than rationals and E are skipped with a reason. This is not S6's parser: its sugar has no
obligations, and nothing here is trusted (the builder's output is checked in Lean).

Usage: ~/venvs/risch/bin/python -I notes/research/adr8-exprs.py corpus/explog.json OUT.json
"""
import importlib.util
import json
import sys
from pathlib import Path

from sympy import Add, E, Float, Integer, Mul, Pow, Rational, Symbol, exp, log, nsimplify, sympify

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("proto", HERE / "tower-construction-proto.py")
proto = importlib.util.module_from_spec(spec)
spec.loader.exec_module(proto)
x = proto.x


class Unsupported(Exception):
    pass


def rat(q):
    q = Rational(q)
    return str(q.p) if q.q == 1 else f"{q.p}/{q.q}"


def to_json(e):
    if e == x:
        return "x"
    if e is E:
        return ["exp", "1"]
    if isinstance(e, Float):
        return rat(nsimplify(e, rational=True))
    if e.is_Rational:
        return rat(e)
    if isinstance(e, Add):
        return ["+"] + [to_json(a) for a in e.args]
    if isinstance(e, Mul):
        return ["*"] + [to_json(a) for a in e.args]
    if isinstance(e, Pow):
        k = e.exp
        if k.is_Integer:
            return ["^", to_json(e.base), int(k)]
        raise Unsupported(f"non-integer power after desugaring: {e}")
    if e.func in (exp, proto.Ex):
        return ["exp", to_json(e.args[0])]
    if e.func == log:
        if len(e.args) != 1:
            raise Unsupported("log with a base")
        return ["log", to_json(e.args[0])]
    raise Unsupported(f"{e.func.__name__}")


def main():
    src, out = sys.argv[1], sys.argv[2]
    entries = json.loads(Path(src).read_text())
    res, skipped = [], []
    for en in entries:
        try:
            f = proto.desugar(sympify(en["f_sympy"], locals={"x": x}, evaluate=False))
            res.append({"id": en["id"], "expr": to_json(f)})
        except Exception as err:  # noqa: BLE001
            skipped.append((en["id"], f"{type(err).__name__}: {err}"[:100]))
    Path(out).write_text(json.dumps(res))
    print(f"{len(res)} emitted, {len(skipped)} skipped")
    for i, r in skipped:
        print("skipped", i, r)


if __name__ == "__main__":
    main()
