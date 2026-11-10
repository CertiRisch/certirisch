# SymPy bug report draft: R-log-423 (`prde_cancel_liouvillian`)

> **Status: unfiled draft, held by the lead.** Sessions do not file it, and do not post it or any
> part of it to SymPy's tracker. Drafted 2026-11-10 against SymPy master `be1150c`. Before
> filing, re-check that master still fails and that no issue or PR has appeared since. The draft's
> last line names no project; the lead may add one.
>
> Context: `notes/paper-notes.md` ("Other systems"), `corpus/EXPLOG_TRIAGE.md` (R-log-423). The
> scripts that produced the evidence stayed in the session's scratch directory and are not
> committed: the reproduction, the trace, the in-memory patch test, the clone test run and the
> issue search.

---

**Title:** `risch_integrate` wrongly returns `NonElementaryIntegral` for `sinh(x)*log(cosh(x))` (written with `exp`): `prde_cancel_liouvillian` computes `Dt/t` one level too low

**SymPy version:** master at `6f70679a48996f0bfe872b504e2d1345e3e3e73b` (2026-11-10); first
checked on master at `be1150c9cdee9282ba0e0e1bc58d850127504e75` (2026-11-09). 1.14.0 gives
the same wrong answer, but there it fails earlier, in `parametric_log_deriv_heu` (the defect fixed
by 5418d73).

### Reproduction

```python
from sympy import symbols, exp, log, cosh, sinh, diff, simplify
from sympy.integrals.risch import risch_integrate

x = symbols('x')
f = (exp(x) - exp(-x))/2*log((exp(x) + exp(-x))/2)    # sinh(x)*log(cosh(x))
print(risch_integrate(f, x))
# Integral((exp(2*x)*log(exp(x)/2 + exp(-x)/2) - log(exp(x)/2 + exp(-x)/2))*exp(-x)/2, x)

F = cosh(x)*log(cosh(x)) - cosh(x)
print(simplify(diff(F, x) - sinh(x)*log(cosh(x))))     # 0
```

A `NonElementaryIntegral` from `risch_integrate` is meant to prove that no elementary
antiderivative exists. But `cosh(x)*log(cosh(x)) - cosh(x)` is one. (`integrate()` finds it by other
means; the bug is in the Risch code path.) The same happens for
`log(cosh(x)**2)*sinh(x)` rewritten with `exp`, whose antiderivative is
`cosh(x)*log(cosh(x)**2) - 2*cosh(x)`.

### Cause

The tower is `t0 = exp(x)`, `t1 = log(cosh x)`. `integrate_primitive_polynomial` needs
`limited_integrate` to find `v = cosh x = (t0**2 + 1)/(2*t0)` with `Dv = sinh x`. It returns `None`.

The failure is in `prde_cancel_liouvillian`, at `sympy/integrals/prde.py:480`:

```python
    for i in range(n, -1, -1):
        if DE.case == 'exp': # this re-checking can be avoided
            with DecrementLevel(DE):
                ba, bd = frac_in(b + (i*(derivation(DE.t, DE)/DE.t)).as_poly(b.gens),
                                DE.t, field=True)
```

For the coefficient of `t**i` in the exponential case, the equation one level down has
coefficient `b + i*Dt/t`. But `derivation(DE.t, DE)/DE.t` is evaluated inside
`DecrementLevel(DE)`, where `DE.t` is already the generator one level down. With `t0 = exp(x)`
this gives `D(x)/x = 1/x` instead of `D(t0)/t0 = 1`. A trace shows the resulting call:
`param_rischDE((2 - x)/x, ...)` for `i = 2`, `b = -1`. The correct coefficient is
`-1 + 2*1 = 1`.

### Suggested fix

Compute `Dt/t` before decrementing the level:

```diff
@@ -474,10 +474,13 @@ def prde_cancel_liouvillian(b, Q, n, DE):
         with DecrementLevel(DE):
             ba, bd = frac_in(b, DE.t, field=True)
 
+    if DE.case == 'exp':
+        # Dt/t at this level; inside DecrementLevel, DE.t is the generator below
+        eta = derivation(DE.t, DE)/DE.t
     for i in range(n, -1, -1):
         if DE.case == 'exp': # this re-checking can be avoided
             with DecrementLevel(DE):
-                ba, bd = frac_in(b + (i*(derivation(DE.t, DE)/DE.t)).as_poly(b.gens),
+                ba, bd = frac_in(b + (i*eta).as_poly(b.gens),
                                 DE.t, field=True)
```

With this change, on master `be1150c`:
- `risch_integrate` returns a correct antiderivative for both integrands above. I checked each by
  differentiating at a sample point (difference below 1e-30).
- `exp(x + exp(x))` and `exp(x + exp(x) + exp(exp(x)))` are still integrated correctly.
- `exp(-x**2)`, `exp(x)/x` and `exp(exp(x))` are still `NonElementaryIntegral`.
- `sympy/integrals/tests/test_prde.py`, `test_risch.py` and `test_rde.py` pass (64 passed).

I have not run the rest of the test suite. A regression test could assert that
`risch_integrate(f, x)` for the `f` above has no `NonElementaryIntegral`, and that its derivative
simplifies to `f`.

No existing issue or PR seems to cover this. I searched issues and PRs for
`prde_cancel_liouvillian`, `DecrementLevel`, `parametric_log_deriv_heu`, and sinh/cosh with
`NonElementaryIntegral`. PR #29710 (closed) only initializes `ba`/`bd` in this function, and the
open PR #30177 only rewrites its docstring.

Found by cross-checking a corpus of integrals from Rubi's test suite (`3.5 Logarithm functions.m`,
line 423) against a separate implementation.
