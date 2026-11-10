import Risch.Certificate.Checker
import Risch.Rational.FastRoots
import Risch.Rational.NoRootMod
import Risch.Rational.RationalRoots
import Risch.Rational.RothsteinTrager

/-!
# `integrateRational` (task 8)

The executable integrator for `f ∈ ℚ(x)` (ADR 0003 §3):

1. Hermite reduction: `f = g′ + h`, `h` with squarefree denominator
   (`RatFn.hermiteReduce`).
2. Split off the polynomial part: `h = P + A/D`, `deg A < deg D`
   (`decompose`); `∫ P` is `antideriv P`.
3. `R(z) = res_x(D, A − z·D′)` (`Poly.rtResultant`) and its rational roots:
   first the fast `p`-adic finder (`Poly.fastRationalRoots`, unverified
   search, each root checked exactly). If a nonconstant factor `p₁` of `R`
   remains after deflation: a prime among the first 20 at which `p₁` has no
   root certifies that `p₁` has no rational root (`Poly.noRootPrime`);
   only if there is none, the proved-complete search (`Poly.rationalRoots`)
   on `p₁`.
4. Divide every rational linear factor out of `R`, leaving `p`
   (`deflateRoots`). If `p` is constant, `R` splits over `ℚ` and
   `∫ f = g + ∫P + Σ_a a·log gcd(D, A − a·D′)` (Bronstein, *Symbolic
   Integration I*, 2nd ed., (2.8), p.47; `RT.rt_identity`); otherwise `p` is
   a nonconstant factor of `R` with no rational root. That the roots of `R`
   are the residues of `f` (Thm 2.4.1(i)) is not proved here (Phase 2).

**Known limit.** The complete search (`Poly.rationalRoots`) enumerates
divisors of the coefficients of the primitive squarefree part of its input:
exponential in their bit size. It runs only on the factor left after the fast
finder, and only when no prime among the first 20 certifies that this factor
has no rational root (for example when it has a root modulo every prime, as
`(z²−2)(z²−3)(z²−6)` does); it can still be slow then if the factor has large
coefficients. Callers (corpus script, CLI) must apply a time limit outside the
verified code. The fast finder is proved complete
(`mem_fastRationalRoots_of_eval_eq_zero`; ADR 0007, option 2), so every
rational root of `R` is already in its list; the search is kept, untouched.

The `integral` answer is validated by the certificate checker before it is
returned (`checkIntegral`); a failed check returns `internalError`, which
signals a bug in the producer, not a property of `f`. Soundness is task 9
(`integrateRational_sound`); `internalError` never occurs, on any input
(`integrateRational_ne_internalError`, task 4b; Bronstein Thm 2.4.1, p.47);
`integral` is returned exactly when `logResultant f` splits over `ℚ`
(`integrateRational_integral_iff`).
-/

namespace Risch

open CompPoly CPolynomial

/-- The result of `integrateRational`. -/
inductive RationalIntegral where
  /-- A checked certificate for `∫ f = v + Σ cᵢ log Gᵢ`. -/
  | integral (cert : IntegralCert ℚ)
  /-- `p` (nonconstant, no rational root) divides `logResultant f`, the
  Rothstein–Trager resultant of the logarithmic part of `f`, so that resultant
  does not split over `ℚ` (`integrateRational_sound`,
  `integrateRational_integral_iff`). Not a claim about residues or
  non-integrability. -/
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
    let fast := Poly.fastRationalRoots R
    let p₁ := Poly.deflateRoots R fast
    if p₁.natDegree = 0 then certify f (rationalCert f fast)
    else if (Poly.noRootPrime p₁).isSome then .needsAlgebraicExtension p₁
    else
      let slow := Poly.rationalRoots p₁
      let p := Poly.deflateRoots p₁ slow
      if p.natDegree = 0 then certify f (rationalCert f (fast ++ slow))
      else .needsAlgebraicExtension p

end Risch
