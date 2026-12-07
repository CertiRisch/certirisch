# Rubi 1.1.3.4:909 and 912: elementary, where Rubi answers with AppellF1

Finding of ADR 0060's S6a (milestone 3, K1 curves; §11as, §11at), 2026-12-06. Two entries of Rubi's algebraic
suite that Rubi classifies as needing special functions have elementary antiderivatives, which milestone 3's run
finds and which verify numerically. FriCAS 1.3.11 agrees with the run. Rubi and Mathematica answer with AppellF1, and
SymPy leaves the integral unevaluated.

## The entries

Rubi's suite, `sources/rubi-algebraic/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m`, lines 909 and 912, verbatim:

```
{x^6/((1 - x^3)^(2/3)*(1 + x^3)), x, 1, (1/7)*x^7*AppellF1[7/3, 2/3, 1, 10/3, x^3, -x^3]}
{1/(x^3*(1 - x^3)^(2/3)*(1 + x^3)), x, 1, -(AppellF1[-(2/3), 2/3, 1, 1/3, x^3, -x^3]/(2*x^2))}
```

## The curve and the run's input

Both entries live on the curve **y³ = 1 − x³**, the Fermat cubic x³ + y³ = 1. It has genus 1, with n = 3, d = 3 and
gcd(n, d) = 3. Milestones 1 and 2 need gcd(n, d) = 1, so these entries became reachable only with milestone 3's K1
(yⁿ = T, T squarefree, any gcd(n, d)).

Since (1 − x³)^{−2/3} = y/(1 − x³), the run receives:
- 909: f = x⁶·y / ((1 − x³)(1 + x³));
- 912: f = y / (x³(1 − x³)(1 + x³)).

## The run's antiderivatives

The run is BodyV2 (ADR 0060 §11at, signed off 2026-12-06). Each answer is v + Σ_z c(z)·log u(z). The sum runs over
the three roots z of a cubic μ(z):

| | v | μ(z) | c(z) | u(z) |
|---|---|---|---|---|
| 909 | −x·y/2 | 108z³ − 1 | z/6 | [3z²(1 + x³)² + 3xyz(1 − x³) + x²y²] / (1 + x³)² |
| 912 | −y/(2x²) | 108z³ + 1 | z/6 | [3z²(1 + x³)² − 3xyz(1 − x³) + x²y²] / (1 + x³)² |

So, with y = (1 − x³)^{1/3}:

- ∫ x⁶/((1−x³)^{2/3}(1+x³)) dx = −x·y/2 + Σ_{108z³=1} (z/6)·log(3z²(1+x³)² + 3xyz(1−x³) + x²y²) + const
- ∫ 1/(x³(1−x³)^{2/3}(1+x³)) dx = −y/(2x²) + Σ_{108z³=−1} (z/6)·log(3z²(1+x³)² − 3xyz(1−x³) + x²y²) + const

The common denominator (1 + x³)² drops out of the sum, because Σ z = 0.

**Checks:**
- Both answers satisfy F′ = f numerically to below 10⁻²⁰ at up to five points, including the real branch of y and
  x < 0 (`~/scratch/adr60/s6a/verify/check.py`). The checker rejects its negative controls (a perturbed log
  coefficient, a dropped v).
- The run's raw output is in `~/scratch/adr60/s6a/par/body3/`. The readable forms above come from
  `verify/pretty.py`, and SymPy confirms the simplified numerators.

## Other systems

| system | 909 | 912 |
|---|---|---|
| Rubi (the suite's answer) | (1/7)·x⁷·AppellF1[7/3, 2/3, 1, 10/3, x³, −x³] | −AppellF1[−2/3, 2/3, 1, 1/3, x³, −x³]/(2x²) |
| Mathematica (the lead, 2026-12-06) | AppellF1 | AppellF1 |
| SymPy 1.13.3, `integrate` | unevaluated `Integral` (0.6 s) | unevaluated `Integral` (0.8 s) |
| FriCAS 1.3.11, `integrate` | elementary | elementary |

FriCAS's answers have the same algebraic part as the run's: −x(1−x³)^{1/3}/2 and −(1−x³)^{1/3}/(2x²). Their log part
is in real form, with two logs and one atan in ∛4 and √3, which matches z = 1/∛108 = 1/(3∛4) and its complex
conjugates. The inputs and outputs are in `~/scratch/adr60/s6a/fricas/` and `~/scratch/adr60/s6a/sympy/`.

## Why they are elementary

Subtracting the algebraic part leaves, on the curve,

- 909: f − v′ = y / (2(1 + x³));
- 912: f − v′ = −y / (2(1 + x³)).

(SymPy checks both identities with y = (1 − x³)^{1/3}.)

This is a differential of the third kind. Its residues are the roots of 108z³ ∓ 1, which are irrational, so the
residue polynomial's factor is a cubic over ℚ. The run's R-B step reports the following for that factor (scratch
probe `rbn:` in `Scripts/S6Body.lean`, 2026-12-06; numbers for both entries):
- the residue divisor's common denominator from `resDivOf3` is m = 6;
- over K = ℚ[z]/(108z³ ∓ 1), the per-coordinate scales are gₖ = 1, 1, 1, with factor scale m = 2;
- each coordinate divisor has **order N = 2** in the divisor class group.

So the residue divisor is torsion on the Jacobian of the Fermat cubic, an elliptic curve. Twice each coordinate
divisor is the divisor of a function, and the log terms are built from those functions: the integral is
pseudo-elliptic.

Rubi's AppellF1 answer comes from a rule that applies to the whole family (e x)^m (a+b xⁿ)^p (c+d xⁿ)^q. That rule
does not detect that the divisor on this particular curve is torsion. Neighbouring entries on the same curve with the same
denominator, 1.1.3.4:910 (x³) and 911 (x⁰), get `notElementary` from the run. This note does not say which of the
run's exits produced that answer.

## Where this is recorded

- **ADR 0060:** §11as (sign-off of the guards) and §11at (the corpus run) link this note.
- **Corpus:** `corpus/gc_route_entries.json` annotates both entries (`rubi_note`) as differing from Rubi's
  classification.
- **Guards:** the permanent guards on 909 and 912 link this note once they are built. They come with
  `integrateK1`'s body in the library (S6a).
