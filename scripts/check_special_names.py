#!/usr/bin/env python3
"""ADR 0070 U4b (§14.5): numerical checks behind the tool's special-function names (`Tool/Special.lean`).

The tool prints only a name ("usually written with the error function erf"), never a formula (the lead,
2026-12-16). This script checks, for each named shape, that the standard formula in that special function really
is an antiderivative: its numerical derivative (mpmath, 40 digits) equals the integrand at three points. Each
shape also has a wrong formula (a sign flip, or the neighbouring function) that must FAIL the same check
(rule 9: negative controls). Exit 0 only if every honest formula passes and every wrong one fails.

Requires mpmath. Not a CI step; run by hand when `Tool/Special.lean`'s shapes change.
"""
import sys

import mpmath as mp

mp.mp.dps = 40
TOL = mp.mpf(10) ** -20


def agrees(F, f, xs):
    """F' = f at every point of xs (relative error below TOL)."""
    for x in xs:
        x = mp.mpf(x)
        d = mp.diff(F, x)
        v = f(x)
        if abs(d - v) > TOL * max(1, abs(v)):
            return False
    return True


def gamma_form(m, n, c):
    """∫ x^m e^(c x^n) dx = -x^(m+1) (-c x^n)^(-(m+1)/n) Γ((m+1)/n, -c x^n) / n (complex branch for x < 0)."""
    s = mp.mpf(m + 1) / n

    def F(x):
        x = mp.mpc(x)
        u = -c * x ** n
        return -(x ** (m + 1)) * u ** (-s) * mp.gammainc(s, u) / n

    return F


SQ = mp.sqrt(mp.pi) / 2
PTS = [0.7, -1.3, 2.1]
CASES = [
    # (shape, input, integrand, honest antiderivative, wrong antiderivative, points)
    ("erf", "exp(-x^2)", lambda x: mp.exp(-x ** 2), lambda x: SQ * mp.erf(x), lambda x: SQ * mp.erfi(x), PTS),
    ("erfi", "exp(x^2)", lambda x: mp.exp(x ** 2), lambda x: SQ * mp.erfi(x), lambda x: SQ * mp.erf(x), PTS),
    ("erfi", "x^2*exp(x^2)", lambda x: x ** 2 * mp.exp(x ** 2),
     lambda x: x * mp.exp(x ** 2) / 2 - SQ / 2 * mp.erfi(x),
     lambda x: x * mp.exp(x ** 2) / 2 + SQ / 2 * mp.erfi(x), PTS),
    ("incomplete gamma", "exp(x^3)", lambda x: mp.exp(x ** 3), gamma_form(0, 3, 1), gamma_form(0, 3, -1), PTS),
    ("incomplete gamma", "x*exp(-2*x^3)", lambda x: x * mp.exp(-2 * x ** 3), gamma_form(1, 3, -2),
     gamma_form(1, 3, 2), PTS),
    ("incomplete gamma", "x^2*exp(x^4)", lambda x: x ** 2 * mp.exp(x ** 4), gamma_form(2, 4, 1),
     gamma_form(0, 4, 1), PTS),
    ("Ei", "exp(x)/x", lambda x: mp.exp(x) / x, lambda x: mp.ei(x), lambda x: -mp.ei(-x), [0.7, -1.3, 2.1]),
    ("Ei", "exp(2*x+1)/(x-3)", lambda x: mp.exp(2 * x + 1) / (x - 3),
     lambda x: mp.exp(1 + 6) * mp.ei(2 * (x - 3)), lambda x: mp.exp(1 - 6) * mp.ei(2 * (x - 3)), [0.7, -1.3, 4.1]),
    ("li", "1/log(x)", lambda x: 1 / mp.log(x), lambda x: mp.li(x), lambda x: mp.ei(x), [0.5, 2, 3.7]),
    ("Ei at e^x", "exp(exp(x))", lambda x: mp.exp(mp.exp(x)), lambda x: mp.ei(mp.exp(x)),
     lambda x: mp.li(mp.exp(x)), PTS),
]


def main():
    bad = 0
    for shape, inp, f, F, W, xs in CASES:
        ok = agrees(F, f, xs)
        caught = not agrees(W, f, xs)
        print(f"{shape:17} {inp:18} formula: {'ok' if ok else 'FAIL'}   wrong formula: "
              f"{'caught' if caught else 'NOT CAUGHT'}")
        bad += (not ok) + (not caught)
    print("check_special_names:", "all ok" if bad == 0 else f"{bad} problem(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
