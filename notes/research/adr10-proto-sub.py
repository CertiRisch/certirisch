"""ADR 0010 draft (untrusted prototype, scratch): the 25 substitution entries end to end.

For each entry: choose theta0 (exp(q x), q = 1/k, or log x), write the radicand as a(u), parametrize
with ADR 0009's front end, translate the integrand to a source (exp(r x) -> gen0^(r/q), log x ->
gen0; other exp/log subterms become steps 1..), write the stored problem in t (x -> z/q or z;
gen0 -> X(t)), cross-check the source numerically against the SymPy integrand, and emit Lean
for the draft's `rischSubWith`.

Usage: ~/venvs/risch/bin/python -I notes/research/adr10-proto-sub.py <repo> <Draft.lean> <out.lean>
(Draft.lean: ADR 0010 Appendix A.)
"""
import json
import sys
from fractions import Fraction
from math import lcm

repo, draft, out = sys.argv[1:4]
sys.path.insert(0, repo + "/scripts")
import g0q_frontend as G  # noqa: E402
import mpmath  # noqa: E402
import sympy as sp  # noqa: E402

x, t = G.x, G.t
u = sp.Symbol("u")
IDS = [f"R-exp-{n}" for n in (1047, 1053, 1054, 1065, 1080, 1083, 1084, 1093, 1140, 1141, 1185,
                              1191, 1192, 1193, 1223)] + \
      [f"R-log-{n}" for n in (270, 272, 275, 276, 277, 285, 287, 288, 289, 442)]


def lin_coeff(arg):
    with sp.evaluate(True):
        r = sp.simplify(sp.sympify(arg) / x)
    return r if r.is_Rational else None


class Sub(G._Translator):
    def __init__(self, a, n, kind, q):
        super().__init__(a, n)
        self.kind, self.q = kind, q
        self.steps = [None]          # step 0 is theta0
        self.step_sym = [None]

    def g0pow(self, k):
        body = ("gen", 0) if abs(k) == 1 else ("pow", ("gen", 0), abs(k))
        return body if k > 0 else ("inv", body)

    def go(self, e):
        if self.kind == "exp" and isinstance(e, sp.exp):
            r = lin_coeff(e.args[0])
            if r is not None:
                k = r / self.q
                if not k.is_Integer or k == 0:
                    raise G.Refuse(f"exp({r} x) not an integer power of theta0")
                return self.g0pow(int(k))
        if self.kind == "log" and isinstance(e, sp.log) and e.args[0] == x:
            return ("gen", 0)
        return super().go(e)


def to_u(a, kind, q):
    def rep(e):
        if kind == "exp" and isinstance(e, sp.exp):
            r = lin_coeff(e.args[0])
            return u ** int(r / q)
        if kind == "log" and isinstance(e, sp.log) and e.args[0] == x:
            return u
        raise G.Refuse(f"radicand node {e}")
    nodes = [s for s in sp.preorder_traversal(a) if isinstance(s, (sp.exp, sp.log))]
    with sp.evaluate(True):
        b = a.doit().xreplace({s: rep(s) for s in nodes})
        b = sp.cancel(b)
    if b.has(x):
        raise G.Refuse("radicand not rational in theta0")
    return b


def build(fs):
    f = G.parse(fs)
    rads = [s for s in sp.preorder_traversal(f) if G._is_radical(s)]
    bases = {r.base for r in rads}
    ns = {G._exp_value(r.exp).q for r in rads}
    if len(bases) != 1 or len(ns) != 1:
        raise G.Refuse("rule 1")
    a_tree, n = bases.pop(), int(ns.pop())
    if a_tree.has(sp.log):
        kind, q = "log", None
    else:
        rs = [lin_coeff(e.args[0]) for e in sp.preorder_traversal(f) if isinstance(e, sp.exp)]
        rs = [r for r in rs if r is not None]
        q = sp.Rational(1, lcm(*[int(r.q) for r in rs]))
        kind = "exp"
    a_u = to_u(a_tree, kind, q)
    coord, X, Y = G.parametrize(n, a_u.subs(u, x))
    tr = Sub(a_tree, n, kind, q)
    src_f = tr.go(f)
    arg0 = ("x",) if kind == "log" or q == 1 else ("mul", ("rat", Fraction(int(q.p), int(q.q))), ("x",))
    tr.steps[0] = (kind, arg0)
    m = len(tr.steps)
    gsyms = [sp.Symbol(f"th{j}") for j in range(m)]
    z = gsyms[0]
    xs = z / q if kind == "exp" else z
    gens_t = [X] + gsyms[1:]
    stored = [("log" if kind == "exp" else "exp", X)]
    for (k, arg) in tr.steps[1:]:
        stored.append((k, G.xy_sym(arg, xs, Y, gens_t)))
    # `xy_sym` maps `x` to its X argument: here `xs`
    f_t = G.xy_sym(src_f, xs, Y, gens_t)
    return dict(f=f, n=n, a_u=a_u, coord=coord, X=X, Y=Y, kind=kind, q=q, steps=tr.steps,
                step_sym=tr.step_sym, src_f=src_f, stored=stored, f_t=f_t, gsyms=gsyms, m=m)


def crosscheck(P, pts=(0.3, 0.7, 1.9, 3.1)):
    for xv in pts:
        xv = mpmath.mpf(xv)
        with sp.evaluate(True):
            fv = complex(sp.N(P["f"].doit().subs(x, xv), 30))
            a_tree_v = complex(sp.N(P["a_u"].subs(u, mpmath.exp(P["q"] * xv) if P["kind"] == "exp"
                                                  else mpmath.log(xv)), 30))
        th = [mpmath.exp(P["q"] * xv) if P["kind"] == "exp" else mpmath.log(xv)]
        for s in P["step_sym"][1:]:
            th.append(complex(sp.N(s.doit().subs(x, xv), 30)))
        yv = mpmath.mpc(a_tree_v) ** (mpmath.mpf(1) / P["n"])
        sv = complex(G.xy_eval(P["src_f"], xv, yv, th))
        if abs(sv - fv) > 1e-12 * max(1, abs(fv)):
            raise G.Refuse(f"cross-check at x = {xv}: source {sv} vs integrand {fv}")


def lean(i, P):
    nm = "E_" + i.replace("-", "_")
    gl = P["gsyms"]
    kind = "(.exp (%s : ℚ))" % (f"{P['q'].p}/{P['q'].q}" if P["q"] != 1 else "1") \
        if P["kind"] == "exp" else ".log"
    T = "Tower.base"
    for j, (k, arg) in enumerate(P["stored"]):
        a = G.lean_lvl(arg, j, gl)
        T = f"({T}.snoc (.log ({a}) (by decide +kernel)))" if k == "log" else f"({T}.snoc (.exp ({a})))"
    steps = ", ".join(f"⟨.{k}, {G.xy_lean(a)}⟩" for k, a in P["steps"])
    coord = ", ".join(f"({G.lean_lvl(sp.sympify(c).subs(x, t), 0, [])})" for c in P["coord"])
    body = (f"-- {i}: {P['f']}\ndef {nm} : SubInput :=\n"
            f"  {{ n := {P['n']}, a := {G.lean_lvl(P['a_u'].subs(u, t), 0, [])},\n"
            f"    coord := [{coord}], kind := {kind},\n"
            f"    src := ⟨[{steps}], {G.xy_lean(P['src_f'])}⟩,\n"
            f"    m := {P['m']}, T := {T},\n    f := {G.lean_lvl(P['f_t'], P['m'], gl)} }}\n")
    cert = f"⟨{G.lean_lvl(P['X'], 0, [])}, {G.lean_lvl(P['Y'], 0, [])}⟩"
    body += (f'#eval s!"RESULT {i} {{tag (rischSubWith (fun _ => some {cert}) {nm})}} '
             f'{{checkSrcS {nm} {cert}}}"\n')
    return body


HEADER = """
open Risch Risch.Run Risch.G0 Risch.G0.Sub
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
def th (k j : ℕ) : Lvl k := (genAt k j).getD 0
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
def tag : {i : SubInput} → SubResult i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .refused .sourceMismatch => "refused:sourceMismatch"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) => s!"unknown {qs.length}"
  | _, .answer _ _ _ (.unknown _) => "unknown other"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"
"""

ents = {e["id"]: e for e in json.load(open(repo + "/corpus/explog_excluded.json"))}
parts = [open(draft).read(), HEADER]
for i in IDS:
    try:
        P = build(ents[i]["f_sympy"])
        crosscheck(P)
        parts.append(lean(i, P))
        print(f"{i}: {P['kind']} q={P['q']} n={P['n']} a(u)={P['a_u']} X={P['X']} Y={P['Y']} "
              f"steps={[k for k, _ in P['steps']]}")
    except G.Refuse as r:
        print(f"{i}: REFUSED {r}")
open(out, "w").write("\n".join(parts))
