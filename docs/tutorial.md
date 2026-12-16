# CertiRisch: a short tutorial

`certirisch` finds antiderivatives, or proves that there is none built from the usual functions. Every answer
comes with a proof checked by Lean. Start it with no arguments for the interactive prompt `∫`, or give one
integrand: `certirisch 'x*exp(x)'`.

Each example below shows what you type and what the tool prints. The ones marked for the tour are the ones
`:tutorial` walks through in the REPL. (This page is the tutorial's one source: the tool embeds it, and
`Test/Adr70Tutorial.lean` checks every expected output against the tool. Stage U9 of ADR 0070 extends it.)

<!-- example tour -->
A product of x and exp(x). The answer ends in "+ C": any constant can be added.

```input
x*exp(x)
```

```output
Read as:  x·exp(x)

∫ x·exp(x) dx = (x − 1)·exp(x) + C
Note: This answer comes with a proof checked by Lean; run with --details to see the theorem.
```
<!-- /example -->

<!-- example tour -->
A fraction that is undefined at two points. The answer uses log|u|, and says where it holds.

```input
1/(x^2 - 1)
```

```output
Read as:  1/(x² − 1)

∫ 1/(x² − 1) dx = (1/2)log|x − 1| − (1/2)log|x + 1| + C
Holds for x ≠ −1, 1.
Note: Where the integrand is undefined at isolated points, the answer holds on each interval between them, and the constant C may be different on each interval.
Note: log|u| is the logarithm of the absolute value of u: it is the antiderivative on both sides of the points where u is 0, where log u itself would not be a real number.
Note: This answer comes with a proof checked by Lean; run with --details to see the theorem.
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
Note: "Not elementary" means that no formula built from x, numbers, + − × ÷, powers, roots, exp and log has this derivative. This is proved, not a failure to find one (functions such as erf exist to name integrals like this).
Note: This answer comes with a proof checked by Lean; run with --details to see the theorem.
```
<!-- /example -->

<!-- example tour -->
Another variable: name it with a trailing d.

```input
t^2 dt
```

```output
Read as:  t²   (integrating with respect to t)

∫ t² dt = (1/3)t³ + C
Note: This answer comes with a proof checked by Lean; run with --details to see the theorem.
```
<!-- /example -->
