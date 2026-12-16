# The textbook benchmark: certirisch's display against textbook forms (2026-12-16)

An untrusted side check, documentation only (ADR 0070 §20; the lead, 2026-12-16).

**Script and data:** `scripts/textbook_benchmark.py`, with `corpus/textbook.json` (55 classic integrals and their
conventional textbook forms).

**Method:**
- Each textbook form is checked numerically first, so the benchmark has no slips: 54 agree; `1/(2 + cos x)`'s
  textbook form is piecewise (it jumps at x = π + 2kπ) and is not checked.
- The tool's displayed answer is re-verified numerically, as in the corpus harness.
- Its shape is compared with the textbook form. The flags are `sigma`, `radical`, `nested`, `exp-form`, `long`
  and `not reachable`.

**Result:** 45 of 55 in textbook shape, which meets the lead's target (§20.1). Display polish stops here.

| binary | in textbook shape | shape flags |
|---|---|---|
| `a0b514c6` (before the polish) | 36 | radical 6, nested 4, sigma 3, exp-form 4, long 3, not reachable 6 |
| conventional radicals and cleared arguments (before cosh/sinh; uncommitted build) | 42 | sigma 3, exp-form 4, long 3, not reachable 6 |
| `8959bea0` (+ cosh/sinh, each re-checked) | **45** | sigma 3, exp-form 1, not reachable 6 |

**The other ten:**
- **Correct, not textbook shape (4).** Each is answered and re-verified numerically or proved in its compact form:
  - `1/(x^4+1)`, `x^2/(x^4+1)` and `(x^2+1)/(x^4+1)` are printed as Σ over the roots of a quartic or a quadratic
    with a non-constant `Q`. U3's targets will write them out: the ℚ(√d) expansion with R2-Q (§14.1) and the
    continuous (Rioboo) arctangent.
  - `tanh(x)` is printed as `log(exp(x)² + 1) − x`, which equals `log(cosh x)` up to the constant `log 2`.
- **Not reachable yet (6):** `1/(2+cos x)`, `sin(x)^2` and `sin(x)·cos(x)` (trig, U4); `sqrt(1-x^2)`,
  `1/sqrt(x^2+1)` and `x·sqrt(x+1)` (roots: the routed path, U6, and the planned front end C7).

Rerun after every U-stage, with the corpus harness. SymPy users can simplify a verified result further with
SymPy's own `simplify` through the bridge (§20.1).

## The report (`8959bea0`)

textbook forms checked: {'ok': 54, 'piecewise': 1}
tool verdicts: {'integral': 49, 'notAnswered': 6}
tool answers re-verified: {'ok': 46, 'skip': 3}
shape differences: {'sigma': 3, 'exp-form': 1, 'not reachable': 6}
answers in textbook shape (no flag): 45

| id | input | textbook | certirisch | flags |
|---|---|---|---|---|
| T-r01 | `1/(x^2+1)` | `atan(x)` | `arctan(x)` | — |
| T-r02 | `1/(x^2-1)` | `(1/2)*log(Abs((x-1)/(x+1)))` | `(1/2)·log|x − 1| − (1/2)·log|x + 1|` | — |
| T-r03 | `1/(x^2+4)` | `(1/2)*atan(x/2)` | `(1/2)·arctan(x/2)` | — |
| T-r04 | `1/(x^2+x+1)` | `(2/sqrt(3))*atan((2*x+1)/sqrt(3))` | `(2/√3)·arctan((2x + 1)/√3)` | — |
| T-r05 | `x/(x^2+2*x+5)` | `(1/2)*log(x**2+2*x+5) - (1/2)*atan((x+1)/2)` | `(1/2)·log(x² + 2x + 5) − (1/2)·arctan((x + 1)/2)` | — |
| T-r06 | `1/(x^3+1)` | `(1/3)*log(Abs(x+1)) - (1/6)*log(x**2-x+1) + (1/sqrt(3))*atan((2*x-1)/sqrt(3))` | `(1/3)·log|x + 1| − (1/6)·log(x² − x + 1) + (1/√3)·arctan((2x − 1)/√3)` | — |
| T-r07 | `1/(x^3-1)` | `(1/3)*log(Abs(x-1)) - (1/6)*log(x**2+x+1) - (1/sqrt(3))*atan((2*x+1)/sqrt(3))` | `(1/3)·log|x − 1| − (1/6)·log(x² + x + 1) − (1/√3)·arctan((2x + 1)/√3)` | — |
| T-r08 | `1/(x^4+1)` | `(sqrt(2)/8)*log((x**2+sqrt(2)*x+1)/(x**2-sqrt(2)*x+1)) + (sqrt(2)/4)*(atan(sqrt(2)*x+1)+atan(sqrt(2)*x-1))` | `Σ_{256α⁴ + 1 = 0} α·log(x + 4α)` | sigma (tool check: skip: compact root sum) |
| T-r09 | `1/(x^4-1)` | `(1/4)*log(Abs((x-1)/(x+1))) - (1/2)*atan(x)` | `(1/4)·log|x − 1| − (1/4)·log|x + 1| − (1/2)·arctan(x)` | — |
| T-r10 | `x/(x^4+1)` | `(1/2)*atan(x**2)` | `(1/2)·arctan(x²)` | — |
| T-r11 | `x^2/(x^4+1)` | `(sqrt(2)/8)*log((x**2-sqrt(2)*x+1)/(x**2+sqrt(2)*x+1)) + (sqrt(2)/4)*(atan(sqrt(2)*x+1)+atan(sqrt(2)*x-1))` | `Σ_{256α⁴ + 1 = 0} α·log(x + 64α³)` | sigma (tool check: skip: compact root sum) |
| T-r12 | `1/(x^2+1)^2` | `x/(2*(x**2+1)) + (1/2)*atan(x)` | `(1/2)·x/(x² + 1) + (1/2)·arctan(x)` | — |
| T-r13 | `1/(x*(x^2+1))` | `log(Abs(x)) - (1/2)*log(x**2+1)` | `log|x| − (1/2)·log(x² + 1)` | — |
| T-r14 | `(x^2+1)/(x^4+1)` | `(sqrt(2)/2)*(atan(sqrt(2)*x+1)+atan(sqrt(2)*x-1))` | `Σ_{8α² + 1 = 0} α·log(x² + (4x)·α − 1)` | sigma (tool check: skip: compact root sum) |
| T-r15 | `1/(x^2-2)` | `(sqrt(2)/4)*log(Abs((x-sqrt(2))/(x+sqrt(2))))` | `(√2/4)·log|(x − √2)/(x + √2)|` | — |
| T-r16 | `1/(2*x^2+3)` | `(1/sqrt(6))*atan(sqrt(6)*x/3)` | `(1/√6)·arctan(2x/√6)` | — |
| T-r17 | `(2*x+3)/(x^2+3*x+2)` | `log(Abs(x**2+3*x+2))` | `log|x² + 3x + 2|` | — |
| T-r18 | `x^3/(x^2+1)` | `x**2/2 - (1/2)*log(x**2+1)` | `(1/2)·x² − (1/2)·log(x² + 1)` | — |
| T-r19 | `1/(x^2+2*x+2)` | `atan(x+1)` | `arctan(x + 1)` | — |
| T-r20 | `1/((x+1)*(x+2))` | `log(Abs((x+1)/(x+2)))` | `log|x + 1| − log|x + 2|` | — |
| T-r21 | `1/(x^4+x^2+1)` | `(1/4)*log((x**2+x+1)/(x**2-x+1)) + (1/(2*sqrt(3)))*(atan((2*x+1)/sqrt(3))+atan((2*x-1)/sqrt(3)))` | `(1/4)·log(x² + x + 1) − (1/4)·log(x² − x + 1) + (√3/6)·arctan((2x − 1)/√3) + (√3/6)·arctan((2x + 1)/√3)` | — |
| T-r22 | `(x+1)/(x^2+1)` | `(1/2)*log(x**2+1) + atan(x)` | `(1/2)·log(x² + 1) + arctan(x)` | — |
| T-r23 | `1/(x^2+1)^3` | `x/(4*(x**2+1)**2) + 3*x/(8*(x**2+1)) + (3/8)*atan(x)` | `((3/8)·x³ + (5/8)·x)/(x⁴ + 2x² + 1) + (3/8)·arctan(x)` | — |
| T-r24 | `1/(x^2-x)` | `log(Abs((x-1)/x))` | `log|x − 1| − log|x|` | — |
| T-r25 | `(3*x+2)/(x^2+4)` | `(3/2)*log(x**2+4) + atan(x/2)` | `(3/2)·log(x² + 4) + arctan(x/2)` | — |
| T-r26 | `1/(x^4+4)` | `(1/16)*log((x**2+2*x+2)/(x**2-2*x+2)) + (1/8)*(atan(x+1)+atan(x-1))` | `(1/16)·log(x² + 2x + 2) − (1/16)·log(x² − 2x + 2) + (1/8)·arctan(x − 1) + (1/8)·arctan(x + 1)` | — |
| T-e01 | `x*exp(x)` | `(x-1)*exp(x)` | `(x − 1)·exp(x)` | — |
| T-e02 | `x^2*exp(x)` | `(x**2-2*x+2)*exp(x)` | `(x² − 2x + 2)·exp(x)` | — |
| T-e03 | `exp(x)/(1+exp(x))` | `log(1+exp(x))` | `log(exp(x) + 1)` | — |
| T-e04 | `1/(1+exp(x))` | `x - log(1+exp(x))` | `x − log(exp(x) + 1)` | — |
| T-e05 | `exp(2*x)/(1+exp(x))` | `exp(x) - log(1+exp(x))` | `exp(x) − log(exp(x) + 1)` | — |
| T-e06 | `x*exp(x^2)` | `exp(x**2)/2` | `(1/2)·exp(x²)` | — |
| T-e07 | `exp(x)/(exp(2*x)+1)` | `atan(exp(x))` | `arctan(exp(x))` | — |
| T-e08 | `x^2*exp(-x)` | `-(x**2+2*x+2)*exp(-x)` | `(−x² − 2x − 2)·exp(−x)` | — |
| T-e09 | `exp(x)*(1+x)` | `x*exp(x)` | `x·exp(x)` | — |
| T-l01 | `log(x)` | `x*log(x) - x` | `x·log(x) − x` | — |
| T-l02 | `x*log(x)` | `x**2*log(x)/2 - x**2/4` | `(1/2)·x²·log(x) − (1/4)·x²` | — |
| T-l03 | `log(x)^2` | `x*log(x)**2 - 2*x*log(x) + 2*x` | `x·log(x)² − 2x·log(x) + 2x` | — |
| T-l04 | `log(x)/x` | `log(x)**2/2` | `(1/2)·log(x)²` | — |
| T-l05 | `1/(x*log(x))` | `log(Abs(log(x)))` | `log|log(x)|` | — |
| T-l06 | `log(x)/x^2` | `-(log(x)+1)/x` | `−log(x)/x − 1/x` | — |
| T-l07 | `log(x^2+1)` | `x*log(x**2+1) - 2*x + 2*atan(x)` | `x·log(x² + 1) − 2x + 2·arctan(x)` | — |
| T-l08 | `x*log(x^2+1)` | `((x**2+1)*log(x**2+1) - x**2)/2` | `(1/2)·x²·log(x² + 1) − (1/2)·x² + (1/2)·log(x² + 1)` | — |
| T-l09 | `exp(x*log(x))*(1+log(x))` | `exp(x*log(x))` | `x^x` | — |
| T-h01 | `sinh(x)` | `cosh(x)` | `cosh(x)` | — |
| T-h02 | `cosh(x)^2` | `x/2 + sinh(2*x)/4` | `(1/4)·sinh(2x) + (1/2)·x` | — |
| T-h03 | `tanh(x)` | `log(cosh(x))` | `log(exp(x)² + 1) − x` | exp-form |
| T-h04 | `x*sinh(x)` | `x*cosh(x) - sinh(x)` | `x·cosh(x) − sinh(x)` | — |
| T-h05 | `1/cosh(x)` | `2*atan(exp(x))` | `2·arctan(exp(x))` | — |
| T-t01 | `1/(2+cos(x))` | `(2/sqrt(3))*atan(tan(x/2)/sqrt(3))` | notAnswered | not reachable |
| T-t02 | `sin(x)^2` | `x/2 - sin(2*x)/4` | notAnswered | not reachable |
| T-t03 | `sin(x)*cos(x)` | `sin(x)**2/2` | notAnswered | not reachable |
| T-q01 | `sqrt(1-x^2)` | `(x*sqrt(1-x**2) + asin(x))/2` | notAnswered | not reachable |
| T-q02 | `1/sqrt(x^2+1)` | `asinh(x)` | notAnswered | not reachable |
| T-q03 | `x*sqrt(x+1)` | `(2/5)*(x+1)**(5/2) - (2/3)*(x+1)**(3/2)` | notAnswered | not reachable |
