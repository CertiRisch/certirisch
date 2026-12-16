<p align="center">
  <img src="../assets/certirisch-logo.png" alt="CertiRisch" width="240">
</p>

# CertiRisch: a short tutorial

`certirisch` finds antiderivatives, or proves that there is none built from the usual functions. Every answer
comes with a proof checked by Lean. Start it with no arguments for the interactive prompt `∫`, or give one
integrand: `certirisch 'x*exp(x)'`.

Each example below shows what you type and what the tool prints. In the interactive prompt, `:tutorial` walks
through them.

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
  Proved in Lean in the exact form shown by --details; the display here is an algebraic rewriting of
  it.
```
<!-- /example -->

<!-- example tour -->
Some integrals have no elementary antiderivative: no formula built from x, numbers, powers, roots, exp and log
has the right derivative. The tool proves it, rather than giving up.

```input
exp(x^2)
```

```output
Read as:  exp(x²)

∫ exp(x²) dx is not an elementary function.

  No formula built from x, numbers, + − × ÷, powers, roots, exp and log has this derivative: proved,
  not a failed search.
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
