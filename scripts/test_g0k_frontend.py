"""Tests of the G0K front end and producer (ADR 0012, S4), with negative controls (CLAUDE.md rules
9, 9b).

Usage: ~/venvs/risch/bin/python -I scripts/test_g0k_frontend.py

* Honest controls: Appendix B's four G0K path integrands get the field the ADR names
  (`ℚ(√3)`, `ℚ(√2)`, `ℚ(i)`, `ℚ(√35)` over the pole `x = −3/2`), and the log coefficients of the
  hand-written certificates; every answer passes the exact self-checks and `F′ = f` numerically.
* Refusals: a conic with a rational point (G0-Q's case), exp/log steps, two radicands, a cube
  root, genus > 0, and one of the 30 entries whose residues lie in no candidate field.
* Negative controls of the self-checks (forged outputs, each must be rejected; its honest
  counterpart accepted): the conjugate log coefficient, a dropped rational part, a certificate of
  `f` instead of `g = f·X′` (review v2's Q6 shape), `−Y` with the same coordinate, `X` shifted by
  1, and a doubled coordinate. The numerical check rejects the conjugate answer.

The Lean-level controls (every refusal, forgeries) are in Test/G0KChecks.lean.
"""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import g0k_frontend as GK  # noqa: E402
import sympy as sp  # noqa: E402

FAILS = []
x, t = GK.x, GK.t


def ok(cond, what):
    print(("ok   " if cond else "FAIL ") + what)
    if not cond:
        FAILS.append(what)


def refused(f, what, needle):
    try:
        GK.translate_k(f)
    except GK.Refuse as e:
        ok(needle in str(e), f"{what}: refused ({e})")
        return
    ok(False, f"{what}: translated")


def coeffs(P):
    return sorted((GK.ab(P.K, c) for c, _ in P.cert.logs), key=str)


def main():
    R = sp.Rational
    # -- honest controls: the path integrands
    P3 = GK.translate_k("1/sqrt(3*x**2+2)")
    ok(P3.d == 3 and P3.kind == "inf" and coeffs(P3) == [(0, R(-1, 3))],
       "S3: ∫ dx/√(3x²+2) over Q(√3), point at infinity, −(√3/3)·log t")
    P2 = GK.translate_k("1/(x*sqrt(3*x**2+2))")
    ok(P2.d == 2 and P2.x0 == 0 and coeffs(P2) == [(0, R(1, 2))],
       "S2: ∫ dx/(x√(3x²+2)) over Q(√2), the point (0, √2), (√2/2)·log t")
    Pi = GK.translate_k("1/sqrt(-4*x**2-9)")
    ok(Pi.d == -1 and coeffs(Pi) == [(0, R(1, 2))], "Si: ∫ dx/√(−4x²−9) over Q(i), (i/2)·log t")
    P35 = GK.translate_k("(5-x)/((2*x+3)**2*sqrt(3*x**2+2))")
    ok(P35.d == 35 and P35.x0 == R(-3, 2) and coeffs(P35) == [(0, R(41, 1225))]
       and not P35.cert.v.is_zero(),
       "S35 (Rubi 2064): over Q(√35) via the pole x = −3/2, 41√35/1225 · log, a rational part")
    for P in (P3, P2, Pi, P35):
        ok(GK.check_param_k(P.K, P.a, P.coord, P.X, P.Y) and GK.check_cert(P.g, P.cert),
           f"Q(√{P.d}): the self-checks pass")
    # -- refusals
    refused("1/sqrt(x**2+1)", "a conic with a rational point", "rational point")
    refused("exp(x)/sqrt(3*x**2+2)", "an exp step", "steps")
    refused("1/(sqrt(3*x**2+2)*sqrt(x))", "two radicands", "two radicands")
    refused("1/(3*x**2+2)**(1/3)", "a cube root", "index 3")
    refused("1/sqrt(x**3+2)", "genus > 0", "degree 3")
    refused("1/((4*x**2+3*x+1)*sqrt(3*x**2+2))", "residues outside every candidate field",
            "no candidate field")
    # -- negative controls of the self-checks
    K = P3.K
    conj = GK.Cert(P3.cert.v, [(-c, p) for c, p in P3.cert.logs])
    ok(not GK.check_cert(P3.g, conj), "forgery: the conjugate log coefficient is rejected")
    ok(GK.check_cert(P3.g, P3.cert), "  its honest counterpart is accepted")
    novp = GK.Cert(GK.RF(P35.K, sp.Poly(0, t, domain=P35.K)), P35.cert.logs)
    ok(not GK.check_cert(P35.g, novp), "forgery: Rubi 2064 without its rational part is rejected")
    Cf = GK.integrate_over(P3.stored_f)
    ok(Cf is not None and GK.check_cert(P3.stored_f, Cf) and not GK.check_cert(P3.g, Cf),
       "forgery: a certificate of f (not g = f·X′) is rejected against g")
    ok(GK.check_param_k(K, P3.a, P3.coord, P3.X, -P3.Y) is False,
       "forgery: −Y with the same coordinate fails the coordinate check")
    ok(not GK.check_param_k(K, P3.a, P3.coord, P3.X + GK.RF.const(K, 1), P3.Y),
       "forgery: X shifted by 1 fails the radical check")
    ok(not GK.check_param_k(K, P3.a, [P3.coord[0], P3.coord[1] * 2], P3.X, P3.Y),
       "forgery: a doubled coordinate fails the coordinate check")
    # -- the numerical check rejects the conjugate antiderivative
    Pc = GK.ProblemK(P3.text, P3.f, P3.a, P3.src_f, P3.d, P3.kind, P3.x0, P3.coord, P3.X, P3.Y,
                     P3.stored_f, P3.g, conj)
    try:
        GK.numeric_check(Pc)
        ok(False, "numeric check: the conjugate antiderivative accepted")
    except GK.Refuse as e:
        ok("F′ ≠ f" in str(e), f"numeric check: the conjugate antiderivative rejected ({e})")
    print(f"\n{len(FAILS)} failure(s)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
