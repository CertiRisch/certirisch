import Tool.RootSums
import Tool.Syntax
import Risch.Route.Run

/-!
# ADR 0070 U6 (§14.5, item 6): printing a routed answer back in `x`

A routed answer (G0, G0.Sub, Sq) is a certificate over a tower in the coordinate `t`. It is printed by U1's machinery in
`t` (the certificate's part `v` and logs, and the root sums written out by `RootSums.expand` as real logs and
arctangents), and `t` is then replaced by the coordinate written in `x` and `y`: `t = Σ coordᵢ(x)·yⁱ`, `y` the principal
root of the radicand (`sqrt(a)`, or `a^(1/n)`). Untrusted display code: the printed formula is checked numerically
against the input (DispCheck) and read back (the round trip) before it is shown.
-/

namespace Risch.Tool.Routed

open Risch Risch.Build Risch.Tool

/-- `e` with every `x` replaced by `r` (the coordinate's expression). -/
def substX (r : Expr) : Expr → Expr
  | .x => r
  | .rat q => .rat q
  | .add a b => .add (substX r a) (substX r b)
  | .mul a b => .mul (substX r a) (substX r b)
  | .neg a => .neg (substX r a)
  | .inv a => .inv (substX r a)
  | .zpow a k => .zpow (substX r a) k
  | .exp a => .exp (substX r a)
  | .log a => .log (substX r a)

/-- The principal `n`-th root `a^(1/n)` as an expression (`exp((1/n)·log a)`, printed `sqrt(a)` or `a^(1/n)`); for
`n = 1`, `a` itself (G0.Sub's trivial curve `y = θ₀`, as for `exp(2x)·exp(3x)`: before this case the display printed
`exp(log(exp(x)))`). -/
def rootE (n : ℕ) (a : Expr) : Expr := if n = 1 then a else .exp (.mul (.rat ((1 : ℚ) / n)) (.log a))

/-- `t = Σ coordᵢ(u)·yⁱ`, the coordinate in `u` (`x` for G0; `θ₀ = exp(q·x)` or `log x` for G0.Sub) and `y`. -/
def coordE (coord : List (Lvl 0)) (u y : Expr) : Expr :=
  sumE (coord.zipIdx.filterMap fun (c, i) =>
    let ce := substX u (toExpr 0 #[] c)
    match exprCoef ce with
    | some (neg, a) => some (neg, if i = 0 then a else .mul a (if i = 1 then y else .zpow y i))
    | none => none)

/-- An answer in `t`, ready to substitute: the terms (sign, expression), the log arguments, and the arctangents
(sign, coefficient, argument). `none` when a root sum stays compact (not printed yet). -/
structure InT where
  terms : List (Bool × Expr)
  logArgs : List Expr
  atans : List RootSums.Atan

def inT {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) : Option InT :=
  let g := gensOf T
  let ex := c.roots.map (RootSums.expand g)
  if ex.any (fun e => !e.compact.isEmpty) then none else
  let extra := ex.flatMap (·.terms)
  some { terms := antiTerms T f c ++ extra.map (fun t => (t.neg, t.term)),
         logArgs := (c.logs.map fun (cu : ℚ × Lvl n) => toExpr n g cu.2) ++ (extra.filter (!·.positive)).map (·.arg),
         atans := ex.flatMap (·.atans) }

/-- **The printed answer** after `t ↦ r`: the display (real logs `log|u|`), the exact form, and the ASCII form. -/
def render (a : InT) (r : Expr) (v : String) : String × String × String :=
  let G := substX r (sumE a.terms)
  let absArgs := (a.logArgs.map (substX r)).filter fun u => !alwaysPos u
  let atanText (disp : Bool) (t : RootSums.Atan) : String :=
    let arg := substX r t.arg
    let argT := if disp then printFamiliar arg v else pr (fun _ => false) arg 0 false v
    match t.coef with
    | none => s!"arctan({argT})"
    | some c => s!"{pr (fun _ => false) (substX r c) 2 disp v}*arctan({argT})"
  let join (base : String) (disp : Bool) : String := Id.run do
    let mut out := if G = .rat 0 then "" else base
    for t in a.atans do
      let tx := atanText disp t
      out := if out = "" then (if t.neg then "-" ++ tx else tx) else out ++ (if t.neg then " - " else " + ") ++ tx
    return if out = "" then "0" else out
  -- the exact form in the user's variable, as the display (it read `x` for every variable: the round trip failed)
  (join (printReal absArgs G v) true, join (pr (fun _ => false) G 0 false v) false,
   join (pr (fun _ => false) G 0 false v) false)

end Risch.Tool.Routed
