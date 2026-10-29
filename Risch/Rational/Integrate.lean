import Risch.Certificate.Checker
import Risch.Rational.RationalRoots
import Risch.Rational.RothsteinTrager

/-!
# `integrateRational` (task 8)

The executable integrator for `f ∈ ℚ(x)` (ADR 0003 §3):

1. Hermite reduction: `f = g′ + h`, `h` with squarefree denominator
   (`RatFn.hermiteReduce`).
2. Split off the polynomial part: `h = P + A/D`, `deg A < deg D`
   (`decompose`); `∫ P` is `antideriv P`.
3. `R(z) = res_x(D, A − z·D′)` (`Poly.rtResultant`) and its rational roots
   (`Poly.rationalRoots`).
4. Divide every rational linear factor out of `R`, leaving `p`
   (`deflateRoots`). If `p` is constant, all residues are rational and
   `∫ f = g + ∫P + Σ_a a·log gcd(D, A − a·D′)` (Bronstein, *Symbolic
   Integration I*, 2nd ed., (2.8), p.47); otherwise `p` collects the
   irrational residues.

**Known limit.** Step 3 enumerates divisors of the coefficients of the
primitive squarefree part of `R` (`Poly.rationalRoots`): exponential in their
bit size. On generated integrands with denominators of degree about 20 the
coefficients reach 40 digits and the search does not finish (measured
2026-10-29). Callers (corpus script, CLI) must apply a time limit outside the
verified code; a polynomial-time root finder is task 8b (conditional).

The `integral` answer is validated by the certificate checker before it is
returned (`checkIntegral`); a failed check returns `internalError`, which
signals a bug in the producer, not a property of `f`. Soundness is task 9
(`integrateRational_sound`); `internalError` never occurs, on any input
(`integrateRational_ne_internalError`, task 4b; Bronstein Thm 2.4.1, p.47).
-/

namespace Risch

open CompPoly CPolynomial

/-- The result of `integrateRational`. -/
inductive RationalIntegral where
  /-- A checked certificate for `∫ f = v + Σ cᵢ log Gᵢ`. -/
  | integral (cert : IntegralCert ℚ)
  /-- Some residue is irrational: `p` (nonconstant, no rational root) divides
  the Rothstein–Trager resultant of the logarithmic part. -/
  | needsAlgebraicExtension (p : Poly ℚ)
  /-- The producer's certificate failed the check: a bug, not a property of `f`. -/
  | internalError

namespace Poly

/-- An antiderivative of `P`: `Σ cᵢ/(i+1)·x^(i+1)`. -/
def antideriv (P : Poly ℚ) : Poly ℚ :=
  ((List.range (P.natDegree + 1)).map fun i =>
    C (P.coeff i / ((i : ℚ) + 1)) * X ^ (i + 1)).sum

/-- Divide every factor `z − a`, `a ∈ roots`, out of `R` completely. -/
def deflateRoots (R : Poly ℚ) (roots : List ℚ) : Poly ℚ :=
  roots.foldl (fun p a => (splitPow (X - C a) (p.natDegree + 1) p 0).1) R

end Poly

/-- `f = g′ + P + A/D` with `deg A < deg D` and `D` squarefree: the Hermite
reduction of `f` with the polynomial part split off. -/
def decompose (f : RatFn ℚ) : RatFn ℚ × Poly ℚ × Poly ℚ × Poly ℚ :=
  let gh := f.hermiteReduce
  let D := gh.2.den
  let P := gh.2.num / D
  (gh.1, P, gh.2.num - P * D, D)

/-- The candidate certificate for the rational-residue case. -/
def rationalCert (f : RatFn ℚ) (roots : List ℚ) : IntegralCert ℚ :=
  let d := decompose f
  ⟨d.1 + RatFn.ofPoly (Poly.antideriv d.2.1),
    roots.map fun a => (a, gcdMonic d.2.2.2 (d.2.2.1 - C a * derivative d.2.2.2))⟩

/-- Return a certificate only if it passes the checker. -/
def certify (f : RatFn ℚ) (c : IntegralCert ℚ) : RationalIntegral :=
  if checkIntegral f c then .integral c else .internalError

/-- **The rational integrator** (ADR 0003 §3). -/
def integrateRational (f : RatFn ℚ) : RationalIntegral :=
  let d := decompose f
  let A := d.2.2.1
  let D := d.2.2.2
  if D.natDegree = 0 then certify f (rationalCert f [])
  else
    let R := Poly.rtResultant A D
    let roots := Poly.rationalRoots R
    let p := Poly.deflateRoots R roots
    if p.natDegree = 0 then certify f (rationalCert f roots)
    else .needsAlgebraicExtension p

end Risch
