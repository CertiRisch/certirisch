"""GI5b root-term producer (ADR 0043; untrusted), part 2: Rubi's log terms -> root terms.

For each log term c*log(w) (front.py), w = P/Q over the atomic radicals: each of P, Q must lie in one
coset a^v0 * H, so log(part) = sum_j (v0_j/L_j) log M_j + log(h) with h in Q-bar(x, y).  This gives
pairs (kappa, u), kappa a constant, u in K0(x)[y] or a polynomial M_j.  Averaging Rubi's identity
over Gal(K0~/Q) (the curve and the integrand are over Q) gives the root term of each pair:

    (1/e) sum_{R(alpha) = 0} alpha * u(alpha)'/u(alpha),   R = minpoly(kappa),
    e = [Q(kappa):Q] and u over Q(kappa) if u's coefficients lie in Q(kappa),
    e = [K0:Q] and u <- N_{K0/Q(kappa)}(u) otherwise.

GP does the arithmetic (u, u^-1 modulo R and y^n - T, the traces) and returns the remainder
g1 = g - sum (1/e) Tr(z u'/u), which ADR 0032's run must integrate (verify.py tests its residues).
"""
import json
import os
import re
import subprocess
import sys

import sympy as sp
from sympy.polys.numberfields.subfield import primitive_element

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rt_front as FR  # noqa: E402

x = FR.x
Y = sp.Symbol("Y")
HERE = os.path.dirname(os.path.abspath(__file__))


def const_atoms(e):
    out = set()
    for a in sp.preorder_traversal(e):
        if a.is_Pow and not a.has(x, Y) and a.exp.is_Rational and not a.exp.is_Integer:
            out.add(a)
        if a == sp.I:
            out.add(sp.I)
    return out


def pairs_of(Fr, terms):
    """[(kappa, u)] with u a rational function of x, Y (Y = the curve's y)."""
    pairs = []
    for c, w in terms:
        if isinstance(w, tuple):
            raise FR.Out(f"{w[0]} term (new radical) not handled")
        P, Q = sp.fraction(sp.together(Fr.reduce(w)))
        for part, sgn in ((P, 1), (Q, -1)):
            if not part.has(*Fr.a):
                pairs.append((sgn * c, sp.expand(part)))
                continue
            v0 = Fr.homog(part)
            if v0 is None:
                raise FR.Out("log argument not in one coset (needs the norm over the radical group)")
            mono = sp.prod([Fr.a[j] ** v0[j] for j in range(len(Fr.a))])
            h = Fr.to_y(sp.expand(part) / mono, Y)
            pairs.append((sgn * c, h))
            for j in range(len(Fr.a)):
                if v0[j]:
                    pairs.append((sgn * c * sp.Rational(v0[j], Fr.L[j]), Fr.mons[j]))
    # merge equal coefficients (product of arguments), drop zero coefficients
    merged = []
    for k, u in pairs:
        k = sp.nsimplify(sp.radsimp(k))
        if k == 0 or not sp.together(u).has(x, Y):
            continue
        for i, (k2, u2) in enumerate(merged):
            if sp.simplify(k - k2) == 0:
                merged[i] = (k2, u2 * u)
                break
            if sp.simplify(k + k2) == 0:
                merged[i] = (k2, u2 / u)
                break
        else:
            merged.append((k, u))
    return [(k, sp.together(u)) for k, u in merged if sp.together(u).has(x, Y)]


def gpstr(e, names):
    s = str(e.xreplace(names))
    s = s.replace("**", "^")
    s = re.sub(r"\bx\b", "X", s)
    return s


GP_LIB = r"""
\\ ---- library (variables: Y > t > Z > X)
trZ(R, a) = { my(n = poldegree(R, Z), p = polsym(R, n - 1), b = lift(Mod(Z * a, R)));
  sum(i = 0, n - 1, polcoeff(b, i, Z) * p[i + 1]) };
inK(beta, V, d) = { my(v = vector(d, i, polcoeff(lift(beta), i - 1, t)), q = matinverseimage(V, v~));
  if (#q == 0, return(0)); [1, Polrev(q, Z)] };
\\ map every t-polmod coefficient of a polynomial in X, Y to a Z-polynomial (or fail)
mapK(p, V, d) = { my(c);
  if (type(p) == "t_POLMOD", c = inK(p, V, d); if (c[1] == 0, error("notin")); return(c[2]));
  if (type(p) == "t_INT" || type(p) == "t_FRAC", return(p));
  if (type(p) == "t_POL", return(sum(i = 0, poldegree(p), mapK(polcoeff(p, i), V, d) * variable(p)^i)));
  if (type(p) == "t_RFRAC", return(mapK(numerator(p), V, d) / mapK(denominator(p), V, d)));
  error("type") };
liftT(p) = { if (type(p) == "t_POLMOD", return(lift(p)));
  if (type(p) == "t_POL", return(sum(i = 0, poldegree(p), liftT(polcoeff(p, i)) * variable(p)^i)));
  if (type(p) == "t_RFRAC", return(liftT(numerator(p)) / liftT(denominator(p)))); p };
dY(q) = deriv(q, X) + deriv(q, Y) * Y * deriv(T, X) / (n * T);
rootterm(kap, u) = {
  my(R = minpoly(kap, Z), d = poldegree(P, t), dk, V, U, e, ok = 1, num, den, fa, F, kr);
  dk = poldegree(R, Z);
  V = matrix(d, dk, i, j, polcoeff(lift(kap^(j - 1)), i - 1, t));
  U = iferr(mapK(u, V, d), E, ok = 0; 0);
  if (ok, e = dk,
    \\ relative norm from K0 down to Q(kap): over the monic integral Rm (root a*kap)
    my(Ri = R * denominator(content(R)), a, Rm, kr2);
    Ri = Ri / content(Ri); a = pollead(Ri);
    Rm = a^(dk - 1) * subst(Ri, Z, Z / a);
    kr2 = lift(a * kap);
    fa = nffactor(Rm, P)[, 1];
    F = 0;
    for (i = 1, #fa, if (Mod(subst(liftT(fa[i]), Z, kr2), P) == 0, F = fa[i]));
    if (F == 0, error("no factor"));
    num = liftT(numerator(u)); den = liftT(denominator(u));
    U = liftT(polresultant(F, num, t)) / liftT(polresultant(F, den, t));
    U = subst(U, Z, a * Z);
    e = d);
  [R, e, U] };
"""


def field_of(exprs):
    atoms = set()
    for e in exprs:
        atoms |= const_atoms(e)
    atoms = sorted(atoms, key=str)
    names = {a: sp.Symbol(f"G{i}") for i, a in enumerate(atoms)}
    if atoms:
        mp_, coeffs, reps = primitive_element(atoms, sp.Symbol("t"), ex=True)
        Pt = sp.Poly(mp_, sp.Symbol("t")).as_expr()
        defs = [f"G{i} = Mod({str(sp.Poly(r, sp.Symbol('t')).as_expr()).replace('**', '^')}, P);"
                for i, r in enumerate(reps)]
    else:
        Pt = sp.Symbol("t") - 1
        defs = []
    return names, Pt, defs


def gp_script(Fr, g, pairs, outfile=None):
    if const_atoms(g):
        raise FR.Out("integrand not over Q (an irrational constant outside the radicand)")
    lines = ['Y = varhigher("Y"); t = varlower("t"); Z = varlower("Z"); X = varlower("X");',
             f"n = {Fr.n}; T = {gpstr(Fr.T, {})};", "f = Y^n - T;", "P = t - 1;"]
    lines.append(GP_LIB)
    lines.append(f"g = Mod({gpstr(g, {})}, f);")
    lines.append("rts = List(); rem = lift(g);")
    for k, u in pairs:
        names, Pt, defs = field_of([k, u])
        lines.append(f"P = {str(Pt).replace('**', '^')};")
        lines += defs
        lines.append(f"kap = Mod({gpstr(sp.nsimplify(k), names)}, P); u = {gpstr(u, names)};")
        lines += [
            "rt = rootterm(kap, u); R = rt[1]; e = rt[2];",
            "Uz = Mod(Mod(1, R) * numerator(rt[3]), f) / Mod(Mod(1, R) * denominator(rt[3]), f);",
            "Ui = 1 / Uz;",
            "ld = lift(Mod(Mod(1, R) * dY(lift(lift(Uz))), f) * Ui);",
            "tr = sum(i = 0, n - 1, trZ(R, lift(polcoeff(ld, i, Y))) * Y^i) / e;",
            # a root term whose trace is 0 contributes nothing (e.g. it averages away over the
            # conjugates of a constant radical): skipped
            "if (tr != 0, rem = lift(Mod(rem - tr, f)); listput(rts, [R, e, lift(lift(Uz)), lift(lift(Ui))]));",
        ]
    lines.append('print("RTS ", #rts); for (i = 1, #rts, print("RT ", rts[i][1], " ; ", rts[i][2]));')
    lines.append('print("REM ", rem);')
    if outfile:
        lines.append(f'for (i = 1, #rts, write("{outfile}", "R ", rts[i][1]); write("{outfile}", "E ", rts[i][2]); '
                     f'write("{outfile}", "U ", liftall(rts[i][3])); write("{outfile}", "UI ", liftall(rts[i][4]))); '
                     f'write("{outfile}", "REM ", liftall(rem));')
    return "\n".join(lines) + "\n"


def gp_args(as_limit=None):
    """gp's command line: a 512 MB stack to start and a generous `parisizemax`, sized from the
    address-space cap gp inherits (prod5b.produce_row's RLIMIT_AS; default the current process's):
    2 GB below the cap, or 8 GB with no cap. A `parisizemax` above the cap makes the stack's growth
    fail with "not enough memory" (an 8 GB maximum under the 6 GB cap did, on 6 of the 36 entries of
    ADR 0032 amendment B's re-measure); some entries need more than 4 GB of stack."""
    import resource
    if as_limit is None:
        as_limit = resource.getrlimit(resource.RLIMIT_AS)[0]
    mx = 8 * 2 ** 30 if as_limit == resource.RLIM_INFINITY else max(as_limit - 2 * 2 ** 30, 2 ** 30)
    # nbthreads=1: the producers parallelize by process; a multi-threaded gp (32 threads here) gives
    # each thread its own stack, which together exceed the cap ("minpoly: not enough memory")
    return ["gp", "-q", "-s", str(min(512000000, mx)), "--default", f"parisizemax={mx}",
            "--default", "nbthreads=1"]


def run_gp(script, timeout=600):
    # a generous stack within the inherited cap (gp_args); when GP grows it, its "increasing stack
    # size" warning is not an error (gp_errors)
    p = subprocess.run(gp_args(),
                       input=script, capture_output=True, text=True, timeout=timeout)
    return p.stdout, p.stderr


def gp_errors(stderr):
    """GP's error lines in `stderr`: lines with `***` that are not warnings (`*** ...: Warning: ...`,
    e.g. the stack-size warning), so a warning alone is never taken for a failure."""
    return [l for l in stderr.splitlines() if "***" in l and "Warning:" not in l]


def gp_errors_selftest():
    """Negative controls for `gp_errors` on GP's own output (rule 9): a run that only grows its
    stack (warnings) has no errors; a division by zero, and the same after a warning, have some."""
    def run(src, size):
        return subprocess.run(["gp", "-q", "-s", str(size), "--default", "parisizemax=100000000"],
                              input=src, capture_output=True, text=True, timeout=60).stderr
    warn = run("v = vector(10^6, i, i); 1\n", 1000000)
    err = run("x = 1/0\n", 1000000)
    both = run("v = vector(10^6, i, i); x = 1/0\n", 1000000)
    bad = []
    if "Warning:" not in warn or gp_errors(warn):
        bad.append(f"warning-only run: {warn!r}")
    if not gp_errors(err):
        bad.append(f"division by zero not an error: {err!r}")
    if "Warning:" not in both or not gp_errors(both):
        bad.append(f"warning then error: {both!r}")
    # gp_args under a cap: parisizemax stays below it (an 8 GB maximum under the 6 GB cap failed), and
    # growing the stack past its start (a 4·10^7-entry vector, over 1 GB) works, with at most warnings
    import resource
    cap_b = 6 * 2 ** 30
    for c in (cap_b, 12 * 2 ** 30, 2 ** 31):
        mx = int(gp_args(c)[-1].split("=")[1])
        if not mx < c:
            bad.append(f"parisizemax {mx} not below the cap {c}")

    def cap():
        resource.setrlimit(resource.RLIMIT_AS, (cap_b, resource.getrlimit(resource.RLIMIT_AS)[1]))
    big = subprocess.run(gp_args(cap_b), input="v = vector(4*10^7, i, i); print(#v)\n", capture_output=True, text=True,
                         timeout=300, preexec_fn=cap)
    if gp_errors(big.stderr) or "40000000" not in big.stdout:
        bad.append(f"stack growth under the worker cap: {big.stderr[-300:]!r}")
    # one thread (a 32-thread gp's thread stacks exceeded the cap in minpoly)
    nt = subprocess.run(gp_args(cap_b), input="print(default(nbthreads))\n", capture_output=True, text=True,
                        timeout=60, preexec_fn=cap)
    if nt.stdout.strip() != "1":
        bad.append(f"gp not single-threaded: nbthreads {nt.stdout.strip()!r}")
    return bad


def produce(fname, line, rubi, outfile=None):
    """(Front, g, pairs, GP script, special): Rubi's terms with a special function (EllipticF, ...,
    Hypergeometric2F1, AppellF1) are left out (special = True; the identity F' = f is then not
    checked: the Lean run is the check)."""
    fs, Fs, f, F = FR.read_entry(rubi, fname, line)
    F, special = FR.drop_special(F)
    Fr = FR.Front(f, F)
    if not special:
        Fr.check_identity()
    n, T = Fr.curve()
    g = Fr.to_y(Fr.fA, Y)
    terms = FR.log_terms(Fr)
    pairs = pairs_of(Fr, terms)
    return Fr, g, pairs, gp_script(Fr, g, pairs, outfile), special
