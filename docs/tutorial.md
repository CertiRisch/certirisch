<p align="center">
  <img src="../assets/certirisch-logo.png" alt="CertiRisch" width="240">
</p>

# CertiRisch: a short tutorial

`certirisch` finds antiderivatives, or proves that there is none built from the usual functions. Every answer
comes with a proof checked by Lean. Start it with no arguments for the interactive prompt `∫`, or give one
integrand: `certirisch 'x*exp(x)'`.

Each example below shows what you type and what the tool prints. In the interactive prompt, `:tutorial` walks
through them.

A note on roots: `sqrt(u)` (printed `√u`) and `u^(1/3)` mean the principal root, a real number only where u > 0;
for negative u they are undefined here. For the real cube root, type `∛u` (or `cbrt(u)`): ∛(−8) = −2. `∜u` is the
fourth root, for u ≥ 0.

<!-- example tour -->
A product of x and exp(x). The answer ends in "+ C": any constant can be added.

```input
x*exp(x)
```

```output
Read as:  x·exp(x)

∫ x·exp(x) dx = (x − 1)·exp(x) + C

  Holds for every real x.
  Proved in Lean (--details for the theorem).
```
<!-- /example -->

<!-- example tour -->
A fraction that is undefined at two points. The answer uses log|u|, and says where it holds.

```input
1/(x^2 - 1)
```

```output
Read as:  1/(x² − 1)

∫ 1/(x² − 1) dx = (1/2)·log|x − 1| − (1/2)·log|x + 1| + C

  Holds on x < −1, on −1 < x < 1, and on x > 1 (C may differ on each).
  The |…| makes it real on both sides of x = ±1.
  Proved in Lean (--details for the theorem).
```
<!-- /example -->

<!-- example tour -->
Complex roots in the denominator give arctangents, checked against a Lean certificate.

```input
x/(x^2+2*x+5)
```

```output
Read as:  x/(x² + 2x + 5)

∫ x/(x² + 2x + 5) dx = (1/2)·log(x² + 2x + 5) − (1/2)·arctan((x + 1)/2) + C

  Holds for every real x.
  Proved in Lean (--details for the theorem).
```
<!-- /example -->

<!-- example tour -->
Square roots appear when the denominator splits over a field like ℚ(√2). This form is checked numerically;
the compact form behind it is proved in Lean.

```input
1/(x^4+1)
```

```output
Read as:  1/(x⁴ + 1)

∫ 1/(x⁴ + 1) dx = (√2/8)·log(x² + √2·x + 1) − (√2/8)·log(x² − √2·x + 1) + (√2/4)·arctan(√2·x + 1)
                  + (√2/4)·arctan(√2·x − 1) + C

  Holds for every real x.
  Proved in Lean in the form shown by --details; this display rewrites it algebraically.
```
<!-- /example -->

<!-- example tour -->
Fractions of sin and cos go through tan(x/2). The ⌊…⌋ term makes the answer hold on the whole real line, not only
between the points where tan(x/2) is undefined.

```input
1/(2+cos(x))
```

```output
Read as:  1/(2 + cos(x))

∫ 1/(2 + cos(x)) dx = (2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋ + C

  Holds for every real x.
  Where tan(x/2) is undefined (cos(x/2) = 0), the formula's value is its limit; the ⌊…⌋ term keeps
  it continuous.
  Proved in Lean (--details for the theorem).
```
<!-- /example -->

<!-- example -->
Where the integrand itself has poles, as tan x does, the answer holds on each interval between them. The printed
formula is proved as printed: the library's checker confirms that its derivative is the integrand there.

```input
tan(x)
```

```output
Read as:  tan(x)

∫ tan(x) dx = −log|cos(x)| + C

  Holds on each interval where the integrand and the formula are defined (C may differ on each).
  The |…| keeps each logarithm real where its argument is negative.
  Proved as printed: the library's checker confirms that this formula's derivative is the integrand
  (--details for the theorem).
```
<!-- /example -->

<!-- example tour -->
Some integrals have no elementary antiderivative: no formula built from x, constants (complex too), + − × ÷,
powers, roots and other algebraic functions, exp, log, sin, cos, tan and their inverses has the right derivative.
The tool proves it, rather than giving up.

```input
exp(x^2)
```

```output
Read as:  exp(x²)

∫ exp(x²) dx is not an elementary function.

  No elementary formula has this derivative: proved, not a failed search.
  (Elementary: built from x, constants (complex too), + − × ÷, powers, roots and other algebraic
  functions, exp, log, sin, cos, tan and their inverses.)
  Proved in Lean (--details for the theorem).
  Its antiderivative is usually written with the imaginary error function erfi, a named special
  function.
```
<!-- /example -->

<!-- example -->
Chebyshev's integral. The square root of a quartic usually leads to an elliptic integral, which has no elementary
antiderivative. This one, studied by P. L. Chebyshev, does: a single logarithm of degree 8. It is a classic test of
integration algorithms, because deciding it means deciding whether a point on an elliptic curve has finite order.
Lean proves that an elementary antiderivative exists; the printed formula is checked numerically.

```input
x/sqrt(x^4 + 10*x^2 - 96*x - 71)
```

```output
Read as:  x/√(x⁴ + 10x² − 96x − 71)

∫ x/√(x⁴ + 10x² − 96x − 71) dx =
    (1/8)·log|x⁸ + 20x⁶ − 128x⁵ + 54x⁴ − 1408x³ + 3124x² + 10001
              + (x⁶ + 15x⁴ − 80x³ + 27x² − 528x + 781)·√(x⁴ + 10x² − 96x − 71)|
    + C

  Holds on each interval where the integrand and the formula are defined (C may differ on each).
  The |…| keeps each logarithm real where its argument is negative.
  An antiderivative is proved in Lean to exist near each point where the integrand is defined
  (--details for the theorem); this formula is checked numerically.
```
<!-- /example -->

<!-- example -->
Add a term of the first kind: (x + 1)/√(…) is Chebyshev's integrand plus 1/√(x⁴ + 10x² − 96x − 71), an elliptic
integral of the first kind, which nothing elementary can cancel. The tool proves the sum is not elementary.

```input
(x + 1)/sqrt(x^4 + 10*x^2 - 96*x - 71)
```

```output
Read as:  (x + 1)/√(x⁴ + 10x² − 96x − 71)

∫ (x + 1)/√(x⁴ + 10x² − 96x − 71) dx is not an elementary function.

  No elementary formula has this derivative: proved, not a failed search.
  (Elementary: built from x, constants (complex too), + − × ÷, powers, roots and other algebraic
  functions, exp, log, sin, cos, tan and their inverses.)
  Proved in Lean (--details for the theorem).
```
<!-- /example -->

<!-- example -->
The lemniscate integral, ∫ dx/√(1 − x⁴), which measures arc length on Bernoulli's lemniscate; studied by Fagnano,
Euler and Gauss, it led to the theory of elliptic functions. The tool proves it is not elementary.

```input
1/sqrt(1 - x^4)
```

```output
Read as:  1/√(1 − x⁴)

∫ 1/√(1 − x⁴) dx is not an elementary function.

  No elementary formula has this derivative: proved, not a failed search.
  (Elementary: built from x, constants (complex too), + − × ÷, powers, roots and other algebraic
  functions, exp, log, sin, cos, tan and their inverses.)
  Proved in Lean (--details for the theorem).
```
<!-- /example -->

<!-- example tour -->
Another variable: name it with a trailing d.

```input
t^2 dt
```

```output
Read as:  t²   (integrating with respect to t)

∫ t² dt = (1/3)·t³ + C

  Holds for every real t.
  Proved in Lean (--details for the theorem).
```
<!-- /example -->
