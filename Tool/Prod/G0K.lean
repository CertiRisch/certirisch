import Tool.Prod.G0
import Risch.Route.Run2
import Risch.G0K.Defs
import Risch.Const.Quadratic
import Risch.Rational.HermiteReduce
import Risch.Rational.RothsteinTrager
import Risch.Rational.FastRoots
import Mathlib.Data.Rat.Sqrt

/-!
# ADR 0070 U6 (§14.7, approved §14.9): the `g0k` producer, ported to Lean

An **untrusted** producer (ADR 0070 §2) for ADR 0012's G0K: a conic `z² = r(x)` (from `y² = a`, `a ∈ ℚ(x)`) with no
rational point found by `g0`, parametrized over a quadratic field `K = ℚ(√d)`. **Every offer goes through the
signed-off checks inside the route** (`rischG0K`: `checkParamK`, `checkSrcK`, `checkIntegral` over `K`), exactly as the
Python producer's (`scripts/g0k_frontend.py`, whose method this follows), so a wrong offer is rejected and can only
cost an answer.

- **Candidate fields** (the Python producer's `candidates`, in another order): the points over the integrand's rational
  poles first, then the point at infinity (`d` the squarefree part of `r`'s leading coefficient), then the points over
  `x₀ ∈ {0, 1, −1, 2, −2, 1/2, −1/2, 3, −3}` (`d` the squarefree part of `r(x₀)`); `d` a rational square is skipped
  (that point is `g0`'s case).
- **The parametrization over `K`** through that point (as `param_over`).
- **Integration over `K`** (`integrateOver`): the library's Hermite reduction (`RatFn.hermiteReduce`, any field), the
  polynomial part, and the log part from the Rothstein–Trager resultant `R(z)` (`rtResultant`, any field). Its roots in
  `K` replace SymPy's factorization over `K` (§14.7): every root of `R` in `K` is a root of the norm
  `N(z) = R(z)·R̄(z) ∈ ℚ[z]`, so it is a root of a linear factor of `N` over `ℚ`, or of a quadratic factor whose
  discriminant is `d` times a rational square; `N` is factored by the library's `Risch.AlgC.factorQ`. Each candidate
  root is kept only if `R` vanishes there (exactly, in `K`). The first field whose certificate passes `checkIntegral`
  is offered.
-/

namespace Risch.Tool.Prod

open Risch Risch.G0 Risch.G0K Risch.Route CompPoly CPolynomial

section Generic
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `Σ P.coeff i/(i+1)·x^(i+1)` over `K`. -/
def antiderivK (P : Poly K) : Poly K :=
  ((List.range (P.natDegree + 1)).map fun i => C (P.coeff i / ((i : K) + 1)) * X ^ (i + 1)).sum

/-- **Integration over `K`**: a certificate for `∫ f` whose residues are the given candidate roots of `R(z)`, kept only
if it passes `checkIntegral` (the route checks again). `roots R` lists candidate roots of `R` in `K`. -/
def integrateOver (roots : Poly K → List K) (f : RatFn K) : Option (IntegralCert K) := do
  let gh := f.hermiteReduce
  let D := gh.2.den
  let P := gh.2.num / D
  let A := gh.2.num - P * D
  let v := gh.1 + RatFn.ofPoly (antiderivK P)
  let logs : List (K × Poly K) :=
    if D.natDegree = 0 || A == 0 then []
    else
      let R := Poly.rtResultant A D
      let cs := ((roots R).filter fun c => c != 0 && R.eval c == 0).eraseDups
      cs.map fun c => (c, gcdMonic D (A - C c * derivative D))
  let cert : IntegralCert K := ⟨v, logs⟩
  if checkIntegral f cert then some cert else none

end Generic

/-! ## Roots in `ℚ(√d)` through the norm -/

section QFd
variable {d : ℚ} [Fact (¬ IsSquare d)]

/-- `a + b√d`. -/
def qf (a b : ℚ) : QF d := ⟨a, b⟩

/-- A polynomial over `ℚ` from its coefficients (lowest first). -/
def polyOfList (cs : List ℚ) : Poly ℚ :=
  (cs.zipIdx.map fun (c, i) => C c * X ^ i).sum

/-- The norm `R·R̄`, read over `ℚ` (its coefficients' `√d` parts vanish). -/
def normQ (R : Poly (QF d)) : Poly ℚ :=
  let Rb : Poly (QF d) :=
    ((List.range (R.natDegree + 1)).map fun i => C (qf (R.coeff i).re (-(R.coeff i).im)) * X ^ i).sum
  let N := R * Rb
  polyOfList ((List.range (N.natDegree + 1)).map fun i => (N.coeff i).re)

/-- Candidate roots in `ℚ(√d)` of `R`: the roots of `N`'s linear factors, and of its quadratic factors whose
discriminant is `d` times a rational square. Unchecked (the caller tests `R(c) = 0`). -/
def rootsQF (R : Poly (QF d)) : List (QF d) :=
  (Risch.AlgC.factorQ (normQ R)).flatMap fun (f, _) =>
    match f.natDegree with
    | 1 => [qf (-(f.coeff 0) / f.coeff 1) 0]
    | 2 =>
      let a := f.coeff 2
      let b := f.coeff 1
      let c := f.coeff 0
      match ratSqrt? ((b ^ 2 - 4 * a * c) / d) with
      | some s => [qf (-b / (2 * a)) (s / (2 * a)), qf (-b / (2 * a)) (-s / (2 * a))]
      | none => []
    | _ => []

end QFd

/-! ## The conic over `ℚ(√d)` -/

/-- The signed squarefree part of a nonzero rational `q` (`q·m²` for a rational `m`). -/
def sqfreeQ (q : ℚ) : ℤ :=
  let (_, N0) := sqfInt (q.num.natAbs * q.den)
  if q < 0 then -(N0 : ℤ) else N0

/-- Rational values of a `y`-free source expression (for the integrand's rational poles); `none` otherwise. -/
def xOnly : XYExpr → Option (Lvl 0)
  | .x => some T0
  | .y => none
  | .gen _ => none
  | .rat q => some (q : Lvl 0)
  | .add a b => do pure ((← xOnly a) + (← xOnly b))
  | .neg a => do pure (-(← xOnly a))
  | .mul a b => do pure ((← xOnly a) * (← xOnly b))
  | .inv a => do pure (← xOnly a)⁻¹
  | .pow a k => do pure ((← xOnly a) ^ k)

/-- The factors of a product (through products and powers). -/
def mulFactors : XYExpr → List XYExpr
  | .mul a b => mulFactors a ++ mulFactors b
  | .pow a _ => mulFactors a
  | e => [e]

/-- The rational poles of the source integrand: rational roots of the `y`-free factors it inverts (e.g. `2x + 3` in
`1/((2x + 3)²·√(3x² + 2))`). -/
def ratPoles : XYExpr → List ℚ
  | .inv a =>
    let here := (mulFactors a).flatMap fun u => match xOnly u with
      | some v => if v = 0 then [] else Poly.fastRationalRoots (numP v)
      | none => []
    here ++ ratPoles a
  | .add a b | .mul a b => ratPoles a ++ ratPoles b
  | .neg a | .pow a _ => ratPoles a
  | _ => []

/-- The candidate points: `none` for infinity, `some x₀` for the point over `x₀`, with their `d`. -/
def candidatesK (r : Poly ℚ) (poles : List ℚ) : List (ℤ × Option ℚ) := Id.run do
  let small : List ℚ := [0, 1, -1, 2, -2, 1/2, -1/2, 3, -3]
  let mut out : List (ℤ × Option ℚ) := []
  let mut seen : List ℤ := []
  -- the integrand's rational poles first (§14.9 timing): through a pole's point the pole goes to infinity, so the
  -- integrand's denominator in `t` stays small, while another field keeps the pole's full multiplicity and fails
  -- slowly (`(5 − x)·(3x² + 2)^(5/2)/(2x + 3)^k`: up to 300 s at `k = 11`, against 3 s for the Python producer, which
  -- tries the poles last); then infinity, then the small points (the Python producer's order)
  for x0 in poles.eraseDups do
    let v := r.eval x0
    if v != 0 then
      let d := sqfreeQ v
      if !seen.contains d then
        seen := seen ++ [d]
        out := out ++ [(d, some x0)]
  let dInf := sqfreeQ r.leadingCoeff
  if !seen.contains dInf then
    seen := seen ++ [dInf]
    out := out ++ [(dInf, none)]
  for x0 in small do
    let v := r.eval x0
    if v != 0 then
      let d := sqfreeQ v
      if !seen.contains d then
        seen := seen ++ [d]
        out := out ++ [(d, some x0)]
  return out.filter (fun (d, _) => d != 1)

/-- **One candidate field**: the parametrization through the point (infinity or over `x₀`), the stored integrand, and
the integral over `K`; the offer, or `none`. -/
def offerAt (p : XYProblem) (s qL : Lvl 0) (r : Poly ℚ) (dZ : ℤ) (x0? : Option ℚ) : Option G0KOffer := do
  let d : ℚ := dZ
  if h : IsSquare d then none else do
  have _ : Fact (¬ IsSquare d) := ⟨h⟩
  let K := QF d
  let α := r.coeff 2
  let β := r.coeff 1
  let γ := r.coeff 0
  let cK (v : K) : LvlK K 0 := LvlK.const v
  let cQ (v : ℚ) : LvlK K 0 := cK (qf v 0)
  let t : LvlK K 0 := LvlK.x 0
  let (coord, Xt, Z) ← match x0? with
    | none => do
      -- s₀ = k·√d with s₀² = α
      let k ← ratSqrt? (α / d)
      let s0 : K := qf 0 k
      let Xt := (cQ γ - t ^ 2) / (cK (2 * s0) * t - cQ β)
      let Z := t + cK s0 * Xt
      pure ([-(cK s0) * t, ofQ (qL / s)], Xt, Z)
    | some x0 => do
      let k ← ratSqrt? (r.eval x0 / d)
      let z0 : K := qf 0 k
      let dr := 2 * α * x0 + β
      let u := (cQ dr - cK (2 * z0) * t) / (t ^ 2 - cQ α)
      let Xt := cQ x0 + u
      let Z := cK z0 + t * u
      pure ([-(cK z0) / (t - cQ x0), ofQ (qL / (s * (T0 - (x0 : Lvl 0))))], Xt, Z)
  let Y := substK Xt (ofQ (s / qL)) * Z
  let fs ← toTK (⟨Xt, Y, none⟩ : G0KWitness K) p.src.f
  let st : G0KStored d := ⟨coord, fs⟩
  let inp := p.toG0K st
  let w0 : G0KWitness K := ⟨Xt, Y, none⟩
  if !(checkParamK inp w0 && checkSrcK inp w0) then none
  let ic ← integrateOver rootsQF (show Frac K from gOfK inp w0).1
  pure ⟨d, st, ⟨Xt, Y, some ic⟩⟩

/-- **The `g0k` producer** (`Producers2.g0k`): `n = 2`, a conic (`deg r = 2`); the first candidate field
whose offer passes the producer's own checks. The source's steps (the radicand's own `log a`) are not G0K's: `toG0K` drops
them (ADR 0014, decision 3). -/
def g0k (p : XYProblem) : Option G0KOffer := do
  if p.kind != .g0 || p.n != 2 then none
  let (s, qL, r) ← split2 p.a
  if r.natDegree != 2 then none
  (candidatesK r (ratPoles p.src.f)).firstM fun (dZ, x0?) => offerAt p s qL r dZ x0?

end Risch.Tool.Prod
