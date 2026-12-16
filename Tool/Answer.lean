import Tool.Syntax
import Risch.Build.Integrate
import Risch.Const.Defs
import Risch.Exp.Driver

/-!
# ADR 0070 U1: answers of `integrateExpr`, read back in `x` (untrusted)

* `toExpr` writes an element of the run's tower back as an `Expr` in `x`: each generator `tᵢ` by its step
  (`exp(b)` or `log(u)`, with `b`, `u` written back in turn).
* `antiderivative` assembles `G = v + Σ cᵢ·log uᵢ` from an `integral` certificate (root sums are kept apart: they
  have algebraic constants and are not an `Expr`; U3 prints them as arctangents).
* `closure` checks the **printed** antiderivative: it parses the text the tool prints, and runs the library's
  `Risch.Const.integrateC e G x₀` (ADR 0026) at sample points until one is accepted. Then
  `integrateC_hasDerivAt_all` certifies `G′ = e` wherever the conditions of `e` and `G` hold, so a bug in this file
  cannot pass silently on those answers. Without an accepted sample point the answer is labelled "display".
-/

namespace Risch.Tool

open Risch Risch.Build

/-! ## Polynomials and fractions as `Expr` -/

/-- `c·vᵏ` with `c` already an `Expr` (`1` and `k = 0, 1` simplified). -/
def monoE (c : Expr) (k : ℕ) (v : Expr) : Expr :=
  let p : Expr := if k = 1 then v else .zpow v k
  if k = 0 then c else if c = .rat 1 then p else .mul c p

/-- A signed sum: terms `(negative?, |term|)`, written with `+` and `-`. -/
def sumE (ts0 : List (Bool × Expr)) : Expr :=
  -- a leading negative term gives way to the first positive one (`1 - x`, not `-x + 1`); the value is the same
  let ts : List (Bool × Expr) := match ts0 with
    | (true, t) :: rest =>
      match rest.findIdx? (fun (p : Bool × Expr) => !p.1) with
      | some i => rest[i]! :: (true, t) :: rest.eraseIdx i
      | none => ts0
    | _ => ts0
  match ts with
  | [] => .rat 0
  | (n, t) :: rest =>
    rest.foldl (fun acc (p : Bool × Expr) => if p.1 then .add acc (.neg p.2) else .add acc p.2)
      (if n then .neg t else t)

/-- A polynomial in `v`, highest degree first; `coef c` gives `(negative?, |c|)` or `none` for zero. -/
def polyE {K : Type} [Field K] [DecidableEq K] (coef : K → Option (Bool × Expr)) (v : Expr) (p : Poly K) : Expr :=
  sumE ((List.range (p.natDegree + 1)).reverse.filterMap fun k =>
    (coef (p.coeff k)).map fun (n, c) => (n, monoE c k v))

def fracE {K : Type} [Field K] [DecidableEq K] (coef : K → Option (Bool × Expr)) (v : Expr) (f : Frac K) : Expr :=
  let num := polyE coef v f.1.num
  if f.1.den = 1 then num else .mul num (.inv (polyE coef v f.1.den))

def ratCoef (q : ℚ) : Option (Bool × Expr) :=
  if q = 0 then none else some (q < 0, .rat |q|)

/-- An `Expr` coefficient, with a leading `neg` taken as the sign. -/
def exprCoef (e : Expr) : Option (Bool × Expr) :=
  match e with
  | .rat 0 => none
  | .neg a => some (true, a)
  | .rat q => ratCoef q
  | a => some (false, a)

/-- **An element of level `n`**, with the generators `gens` (`gens[i]` is `t_{i+1}`). -/
def toExpr : (n : ℕ) → Array Expr → Lvl n → Expr
  | 0, _, a => fracE ratCoef .x (Risch.Exp.ofL0 a)
  | n + 1, g, a => fracE (fun c => exprCoef (toExpr n g c)) (g[n]?.getD .x) (Risch.Exp.ofL a)

/-- The generators of a tower, each written in `x`. -/
def gensOf : {n : ℕ} → Tower n → Array Expr
  | 0, .base => #[]
  | n + 1, .snoc T (.exp b) => let g := gensOf T; g.push (.exp (toExpr n g b))
  | n + 1, .snoc T (.log u _) => let g := gensOf T; g.push (.log (toExpr n g u))

/-! ## The antiderivative -/

/-- `v + Σ cᵢ·log uᵢ` (the certificate's `Expr` part). -/
def antiderivative {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) : Expr :=
  let g := gensOf T
  let vTerm : List (Bool × Expr) := match exprCoef (toExpr n g c.v) with
    | some t => [t] | none => []
  let logTerms := c.logs.filterMap fun (q, u) =>
    (ratCoef q).map fun (neg, a) => (neg, monoE a 1 (.log (toExpr n g u)))
  sumE (vTerm ++ logTerms)

/-- A polynomial in a named variable with `Expr` coefficients, as text (root sums only). -/
def polyText {K : Type} [Field K] [DecidableEq K] (coef : K → Option (Bool × Expr)) (v : String) (p : Poly K) :
    String :=
  let terms := (List.range (p.natDegree + 1)).reverse.filterMap fun k =>
    (coef (p.coeff k)).map fun (n, c) =>
      let cs := if c = .rat 1 && k ≠ 0 then "" else s!"{pr (fun _ => false) c 3}{if k = 0 then "" else "*"}"
      let vs := if k = 0 then "" else if k = 1 then v else s!"{v}^{k}"
      (n, cs ++ vs)
  match terms with
  | [] => "0"
  | (n, t) :: rest => rest.foldl (fun acc (n, t) => acc ++ (if n then " - " else " + ") ++ t)
      ((if n then "-" else "") ++ t)

/-- A root sum `Σ_{R(α)=0} α·log S(α)`, as text (display only). -/
def rootSumText {n : ℕ} (g : Array Expr) (rs : RootSumX n) : String :=
  s!"sum over the roots a of {polyText ratCoef "a" rs.R} = 0 of a*log({polyText (fun c => exprCoef (toExpr n g c)) "a" rs.S})"

/-! ## The closure check -/

/-- The sample points tried, in order (a search heuristic only: `integrateC` certifies every condition near the
point it accepts). -/
def samples : List ℚ := [1/2, 3/2, 5/2, 7/3, 1/3, 4, 10, -1/2, -3/2, -5/2, -7/3, -4, 2/7, -2/7]

/-- **The closure check.** The printed text of `G` is parsed again; `some x₀` if `integrateC e G x₀` answers
`integral`. -/
def closure (e : Expr) (printed : String) : Option ℚ := do
  let l ← (read printed).toOption
  samples.find? fun x₀ => match Risch.Const.integrateC e l.expr x₀ with
    | .integral .. => true
    | .refused _ => false

end Risch.Tool
