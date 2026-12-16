import Tool.Conditions
import Tool.RootSums

/-!
# ADR 0070 U3c: the numerical self-check of a rewritten display (untrusted)

A display that is an algebraic rewriting of the certificate (real-root pairs written with `√d`, complex pairs with
arctangents) and is not covered by a library certificate is checked numerically before it is shown: at sample points
inside the "Holds" domain, the central-difference derivative of the displayed formula must agree with the integrand.
If any point disagrees, the tool falls back to the compact form (the certificate's own, `Σ`). This guards the
rewriting; it is not a proof, and the answer keeps the wording "the display here is an algebraic rewriting of it".

Doubles are enough for a guard: a sign error or a wrong coefficient moves the derivative by far more than the
tolerance.
-/

namespace Risch.Tool.SelfCheck

open Risch Risch.Build

/-- `e` at `x` in doubles (`log|u|` for the arguments in `absArgs`); `none` where undefined or not finite. -/
partial def evalF (absArgs : List Expr) (e : Expr) (x : Float) : Option Float := do
  let r ← match e with
    | .x => some x
    | .rat q => some (Float.ofInt q.num / Float.ofNat q.den)
    | .add a b => do pure ((← evalF absArgs a x) + (← evalF absArgs b x))
    | .mul a b => do pure ((← evalF absArgs a x) * (← evalF absArgs b x))
    | .neg a => do pure (-(← evalF absArgs a x))
    | .inv a => do let v ← evalF absArgs a x; if v == 0 then none else pure (1 / v)
    | .zpow a k => do
      let v ← evalF absArgs a x
      if k < 0 && v == 0 then none else pure (if k ≥ 0 then v ^ (Float.ofNat k.toNat) else 1 / v ^ (Float.ofNat k.natAbs))
    | .exp a => do pure (Float.exp (← evalF absArgs a x))
    | .log a => do
      let v ← evalF absArgs a x
      let v := if absArgs.contains a then Float.abs v else v
      if v ≤ 0 then none else pure (Float.log v)
  if r.isNaN || r.isInf then none else some r

/-! ## Complex doubles, for the compact sums' derivatives -/

structure C where
  re : Float
  im : Float
  deriving Inhabited

instance : Add C := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Sub C := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul C := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
def C.div (a b : C) : C := let n := b.re * b.re + b.im * b.im; ⟨(a.re * b.re + a.im * b.im) / n, (a.im * b.re - a.re * b.im) / n⟩
def C.ofF (x : Float) : C := ⟨x, 0⟩
def C.abs (a : C) : Float := Float.sqrt (a.re * a.re + a.im * a.im)

/-- `p(z)` for coefficients lowest first. -/
def peval (cs : List C) (z : C) : C := cs.foldr (fun c acc => acc * z + c) ⟨0, 0⟩

/-- All complex roots of a polynomial (coefficients lowest first, leading nonzero), by Durand–Kerner. -/
def roots (cs : List Float) : List C := Id.run do
  let n := cs.length - 1
  if n < 1 then return []
  let lc := cs.getLast!
  let mc := cs.map fun c => C.ofF (c / lc)
  let mut zs : Array C := (List.range n).toArray.map fun k =>
    -- initial guesses on a circle: (0.4 + 0.9i)^k
    (List.range k).foldl (fun z _ => z * ⟨0.4, 0.9⟩) ⟨1, 0⟩
  for _ in [0:500] do
    let mut nz := zs
    for i in [0:n] do
      let mut den : C := ⟨1, 0⟩
      for j in [0:n] do
        if i != j then den := den * (zs[i]! - zs[j]!)
      nz := nz.set! i (zs[i]! - C.div (peval mc zs[i]!) den)
    zs := nz
  return zs.toList

/-- The displayed formula: signed `Expr` terms, arctangent terms `coef·arctan(arg)`, and compact sums
`Σ_{R(α)=0} α·log S(α, x)` given as `R`'s coefficients (lowest first) and `S`'s coefficients as `Expr`s in `x`. -/
structure Disp where
  terms : Expr
  absArgs : List Expr
  atans : List (Bool × Option Expr × Expr)
  sums : List (List Float × List Expr) := []

def Disp.eval (d : Disp) (x : Float) : Option Float := do
  let mut s ← evalF d.absArgs d.terms x
  for (neg, c, a) in d.atans do
    let cv ← match c with | some c => evalF [] c x | none => some 1
    let av ← evalF [] a x
    s := s + (if neg then -1 else 1) * cv * Float.atan av
  pure s

/-- The compact sums' derivative at `x`: `Σ α·(∂S/∂x)(α, x)/S(α, x)`, the `x`-derivative by central differences
of each coefficient (no branch of `log` is involved). -/
def Disp.sumsDeriv (d : Disp) (x h : Float) : Option Float := do
  let mut tot : C := ⟨0, 0⟩
  for (rc, sc) in d.sums do
    let rs := roots rc
    let cAt (y : Float) : Option (List C) := sc.mapM fun e => (evalF [] e y).map C.ofF
    let s0 ← cAt x
    let sp ← cAt (x + h)
    let sm ← cAt (x - h)
    for α in rs do
      let S := peval s0 α
      if S.abs == 0 then none
      let dS := C.div (peval sp α - peval sm α) (C.ofF (2 * h))
      tot := tot + α * C.div dS S
  pure tot.re

/-- Candidate sample points. -/
def candidates : List Float := [-3.7, -2.3, -1.45, -0.61, 0.37, 0.83, 1.31, 2.74, 4.13, 6.9]

/-- **The self-check.** `true` if at least two sample points inside the domain (`inside`) were checked and all
agreed; points where the integrand or the display is undefined, or that lie near an excluded point, are skipped. -/
def check (integrand : Expr) (d : Disp) (inside : Float → Bool) : Bool := Id.run do
  let mut good := 0
  for x in candidates do
    if !inside x then continue
    match evalF [] integrand x with
    | none => continue
    | some fx =>
      let h := 1e-5 * (if Float.abs x > 1 then Float.abs x else 1)
      match d.eval (x + h), d.eval (x - h), d.sumsDeriv x h with
      | some a, some b, some ds =>
        let dv := (a - b) / (2 * h) + ds
        let tol := 1e-4 * (if Float.abs fx > 1 then Float.abs fx else 1)
        if Float.abs (dv - fx) > tol then return false
        good := good + 1
      | _, _, _ => continue
  return good ≥ 2

/-- The domain test for the samples: inside every half-line, and not within `0.05` of an excluded point. -/
def insideOf (w : Where) (x : Float) : Bool :=
  let q (r : ℚ) : Float := Float.ofInt r.num / Float.ofNat r.den
  w.half.all (fun (r, up) => if up then x > q r else x < q r) &&
  w.points.all (fun p => Float.abs (x - q p) > 0.05) &&
  w.approx.all (fun (p, _) => Float.abs (x - q p) > 0.05)

end Risch.Tool.SelfCheck
