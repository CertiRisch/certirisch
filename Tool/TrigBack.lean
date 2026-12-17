import Tool.Conditions
import Tool.SelfCheck

/-!
# ADR 0070 U4: the rational part back in sin and cos (untrusted display rewrite, checked numerically)

With `t = tan y`, `y = qx/2`: a rational function `N(t)/(c·(1 + t²)^k)` with `deg N ≤ 2k` equals
`Σⱼ (nⱼ/c)·sinʲ y·cos^{2k−j} y` (multiply through by `cos^{2k} y`), a trigonometric polynomial of even degree, hence
a combination of `cos(r·qx)` and `sin(r·qx)` (`2y = qx`). The coefficients come from expanding in `z = e^{iy}`
(`sin y = (z − z⁻¹)/(2i)`, `cos y = (z + z⁻¹)/2`). The constant term is dropped (it joins `C`). The rewrite is
checked at sample points before it is used.
-/

namespace Risch.Tool.TrigBack

open Risch Risch.Build

/-- Gaussian rationals. -/
abbrev G := ℚ × ℚ
def gadd (a b : G) : G := (a.1 + b.1, a.2 + b.2)
def gmul (a b : G) : G := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- A Laurent polynomial in `z` with exponents `−m..m`, stored at index `l + m`. -/
def mulLin (m : Nat) (p : Array G) (a b : G) : Array G := Id.run do
  -- p·(a·z + b·z⁻¹)
  let mut out : Array G := Array.replicate (2 * m + 1) (0, 0)
  for i in [0:2 * m + 1] do
    let c := p[i]!
    if c != (0, 0) then
      if i + 1 < 2 * m + 1 then out := out.set! (i + 1) (gadd out[i + 1]! (gmul c a))
      if i ≥ 1 then out := out.set! (i - 1) (gadd out[i - 1]! (gmul c b))
  return out

/-- `(r, A, B)` for `A·cos(r·2y) + B·sin(r·2y)`, `r ≥ 1`, and the constant. -/
structure Fourier where
  const : ℚ
  terms : List (Nat × ℚ × ℚ)

/-- **The rewrite** of `N/D`, or `none` when `D` is not `c·(1 + t²)^k` or `deg N > 2k`. -/
def back (N D : Poly ℚ) : Option Fourier := do
  if D.natDegree % 2 != 0 then none
  let k := D.natDegree / 2
  let c := D.coeff D.natDegree
  if c == 0 then none
  let one : Poly ℚ := CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X ^ 2
  if D != CompPoly.CPolynomial.C c * one ^ k then none
  if N.natDegree > 2 * k then none
  let m := 2 * k
  let sinA : G := (0, -1/2)   -- sin y = (−i/2)·z + (i/2)·z⁻¹
  let sinB : G := (0, 1/2)
  let cosA : G := (1/2, 0)
  let mut tot : Array G := Array.replicate (2 * m + 1) (0, 0)
  for j in [0:N.natDegree + 1] do
    let nj := N.coeff j / c
    if nj != 0 then
      let mut p : Array G := (Array.replicate (2 * m + 1) ((0 : ℚ), (0 : ℚ))).set! m (nj, 0)
      for _ in [0:j] do p := mulLin m p sinA sinB
      for _ in [0:m - j] do p := mulLin m p cosA cosA
      tot := (tot.zip p).map fun (a, b) => gadd a b
  -- odd exponents vanish (even total degree); the imaginary parts cancel
  let c0 := tot[m]!
  if c0.2 != 0 then none
  let mut terms : List (Nat × ℚ × ℚ) := []
  for r in [1:k + 1] do
    let cp := tot[m + 2 * r]!
    let cm := tot[m - 2 * r]!
    -- c₊z^{2r} + c₋z^{−2r} = (c₊ + c₋)·cos(2ry) + i(c₊ − c₋)·sin(2ry)
    let A := gadd cp cm
    let B := gmul (0, 1) (gadd cp (gmul (-1, 0) cm))
    if A.2 != 0 || B.2 != 0 then none
    if A.1 != 0 || B.1 != 0 then terms := terms ++ [(r, A.1, B.1)]
  pure ⟨c0.1, terms⟩

/-- A rational coefficient in front of a function: `""`, `"2·"`, `"(1/4)·"`. -/
def coefText (q : ℚ) : String :=
  if q == 1 then "" else if q.den == 1 then s!"{q.num}·" else s!"({q.num}/{q.den})·"

/-- The trig polynomial as text (signed terms), in `r·q·x` via `lin`. -/
def text (f : Fourier) (lin : ℚ → String) (q : ℚ) : String := Id.run do
  let mut parts : List (Bool × String) := []
  for (r, A, B) in f.terms do
    if A != 0 then parts := parts ++ [(decide (A < 0), coefText |A| ++ s!"cos({lin (r * q)})")]
    if B != 0 then parts := parts ++ [(decide (B < 0), coefText |B| ++ s!"sin({lin (r * q)})")]
  match parts with
  | [] => return "0"
  | (n0, t0) :: rest =>
    return (if n0 then "−" else "") ++ t0 ++ String.join (rest.map fun (n, t) => (if n then " − " else " + ") ++ t)

/-- The numerical check: `N/D` at `t = tan y` against the trig polynomial (plus the constant) at `y`. -/
def check (V : Expr) (f : Fourier) : Bool :=
  [0.31, -0.77, 1.13, -1.37, 0.05, 0.9].all fun y =>
    match SelfCheck.evalF [] V (Float.tan y) with
    | none => false
    | some lhs =>
      let rhs := f.terms.foldl (fun acc (r, A, B) =>
        let a := Float.ofScientific 0 false 0 + Float.ofNat (2 * r) * y
        acc + (Float.ofInt A.num / Float.ofNat A.den) * Float.cos a + (Float.ofInt B.num / Float.ofNat B.den) * Float.sin a)
        (Float.ofInt f.const.num / Float.ofNat f.const.den)
      Float.abs (lhs - rhs) ≤ 1e-9 * (1 + Float.abs lhs)

end Risch.Tool.TrigBack
