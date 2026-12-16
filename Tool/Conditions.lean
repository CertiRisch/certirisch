import Tool.Syntax
import Risch.Rational.RationalRoots

/-!
# ADR 0070 U2: where an answer holds, in words (untrusted)

From the integrand's conditions (`Expr.conditions`, the library's: every inverse and negative power has a nonzero
argument, every `log` a positive argument at a real point), the tool says where the answer holds:
* **excluded points**: for a nonzero condition whose argument is a rational function of the variable, the rational
  zeros of its numerator, found by the library's `rationalRoots` (with `0` handled apart: the finder is complete
  only when `R(0) ≠ 0`); a numerator with other zeros is named ("and where x^2 - 2 = 0");
* **logarithms of the input**: `log u` needs `u > 0` (stated as such);
* the positivity obligations of roots and fractional powers (U1).

The sentence is display text; the theorems' own conditions are `Expr.conditions`, listed with the readings in the
JSON.
-/

namespace Risch.Tool

open Risch Risch.Build

/-- `p / q` as a pair of polynomials in `x`, when the expression is a rational function of `x` (no `exp`, `log`). -/
partial def ratFn : Expr → Option (Poly ℚ × Poly ℚ)
  | .x => some (CompPoly.CPolynomial.X, 1)
  | .rat q => some (CompPoly.CPolynomial.C q, 1)
  | .add a b => do let (p, q) ← ratFn a; let (r, s) ← ratFn b; pure (p * s + r * q, q * s)
  | .mul a b => do let (p, q) ← ratFn a; let (r, s) ← ratFn b; pure (p * r, q * s)
  | .neg a => do let (p, q) ← ratFn a; pure (-p, q)
  | .inv a => do let (p, q) ← ratFn a; if p = 0 then none else pure (q, p)
  | .zpow a k => do
      let (p, q) ← ratFn a
      if 0 ≤ k then pure (p ^ k.toNat, q ^ k.toNat) else if p = 0 then none else pure (q ^ k.natAbs, p ^ k.natAbs)
  | _ => none

/-- `p / x` when `p(0) = 0` (coefficients shifted down). -/
def divX (p : Poly ℚ) : Poly ℚ :=
  ((List.range p.natDegree).map fun i => CompPoly.CPolynomial.C (p.coeff (i + 1)) * CompPoly.CPolynomial.X ^ i).sum

/-- All rational roots of `p ≠ 0` (`0` included when it is one). -/
partial def ratRoots (p : Poly ℚ) : List ℚ :=
  if p = 0 then [] else
  if p.coeff 0 = 0 then (0 :: ratRoots (divX p)).dedup else Risch.Poly.rationalRoots p

/-- The number of roots of `p` counted once each (its squarefree part's degree), against the rational ones found:
`true` when `p` has other roots. -/
def hasOtherRoots (p : Poly ℚ) (rs : List ℚ) : Bool :=
  (Risch.Poly.sqfPart p).natDegree > rs.length

/-- Where the answer holds, gathered. -/
structure Where where
  /-- rational points where the integrand is undefined -/
  points : List ℚ := []
  /-- other zeros of a denominator: the polynomial, printed -/
  otherZeros : List String := []
  /-- arguments of the input's logarithms (each must be `> 0`) -/
  logPos : List String := []
  /-- arguments of nonzero conditions that are not rational functions of the variable -/
  nonzero : List String := []
  /-- half-lines from logarithms of linear arguments: `(r, true)` is `v > r`, `(r, false)` is `v < r` -/
  half : List (ℚ × Bool) := []

def ratStrPlain (q : ℚ) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

/-- **Where an answer holds**, from the integrand `e` (printed in the variable `v`). -/
def whereOf (e : Expr) (v : String) : Where :=
  e.conditions.foldl (fun w c => match c with
    | .nonzero a =>
      match ratFn a with
      | some (p, _) =>
        let rs := ratRoots p
        let other := if p ≠ 0 && hasOtherRoots p rs then [printFamiliar (fracNum a) v] else []
        { w with points := (w.points ++ rs).dedup, otherZeros := (w.otherZeros ++ other).dedup }
      | none => { w with nonzero := (w.nonzero ++ [printFamiliar a v]).dedup }
    | .logArg a =>
      match ratFn a with
      | some (p, q) =>
        if q = 1 && p.natDegree = 1 then
          let c := p.coeff 1; let r := -(p.coeff 0) / c
          { w with half := (w.half ++ [(r, decide (0 < c))]).dedup }
        else { w with logPos := (w.logPos ++ [printFamiliar a v]).dedup }
      | none => { w with logPos := (w.logPos ++ [printFamiliar a v]).dedup }
    | .expArg _ => w) {}
where
  /-- The expression itself stands for its numerator in the message (its zeros are what is excluded). -/
  fracNum (a : Expr) : Expr := a

/-- The excluded points inside every half-line (the others are excluded already). -/
def Where.livePoints (w : Where) : List ℚ :=
  w.points.filter fun t => w.half.all fun (r, up) => if up then r < t else t < r

/-- The plain sentence (empty when the answer holds everywhere). -/
def Where.sentence (w : Where) (v : String) : String :=
  let pts := (w.livePoints.mergeSort (· ≤ ·)).map ratStrPlain
  let parts : List String :=
    w.half.map (fun (r, up) => s!"{v} {if up then ">" else "<"} {ratStrPlain r}") ++
    (if pts.isEmpty then [] else [s!"{v} ≠ {", ".intercalate pts}"]) ++
    w.otherZeros.map (fun z => s!"{z} ≠ 0") ++
    w.nonzero.map (fun a => s!"{a} ≠ 0") ++
    w.logPos.map (fun a => s!"{a} > 0")
  if parts.isEmpty then "" else s!"Holds for {"; ".intercalate parts}."

/-- Does the answer hold on several separate intervals (isolated excluded points)? -/
def Where.pieces (w : Where) : Bool := !w.livePoints.isEmpty || !w.otherZeros.isEmpty || !w.nonzero.isEmpty

end Risch.Tool
