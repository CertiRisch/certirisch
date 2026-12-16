import Tool.Conditions
import Tool.Answer

/-!
# ADR 0070 §20.1: cosh and sinh in answers (untrusted display polish)

When the integrand uses hyperbolic functions, an answer of the shape `N(E)/E^k` with `E = exp(u)` (the run writes
`cosh x` as `(exp(x)² + 1)/(2·exp(x))`) is rewritten as `Σ_m (a_m + b_m)·cosh(m·u) + (a_m − b_m)·sinh(m·u) + c₀`,
where `a_m, b_m` are the coefficients of `e^{mu}` and `e^{−mu}` (polynomials in the variable). Bounded polish
(the lead's scope guard): nothing else is attempted, and the caller keeps the rewrite only if the library's closure
check accepts the printed text (`Answer.closure`), so every rewritten display is checked.
-/

namespace Risch.Tool.Hyperbolic

open Risch Risch.Build

/-- A product's factors. -/
partial def factors : Expr → List Expr
  | .mul a b => factors a ++ factors b
  | e => [e]

partial def hasExp (E : Expr) : Expr → Bool
  | e => if e == E then true else match e with
    | .add a b | .mul a b => hasExp E a || hasExp E b
    | .neg a | .inv a | .zpow a _ | .exp a | .log a => hasExp E a
    | _ => false

/-- A term as `(power of E, coefficient)` (the coefficient free of `E`). -/
def splitTerm (E : Expr) (neg : Bool) (t : Expr) : Option (Int × Expr) := do
  let fs := factors t
  let mut k : Int := 0
  let mut rest : List Expr := []
  for f in fs do
    let j : Option Int := if f == E then some 1 else match f with
      | .zpow b j => if b == E then some j else none
      | _ => none
    match j with
    | some j => k := k + j
    | none =>
      if hasExp E f then none
      rest := rest ++ [f]
  let c : Expr := match rest with
    | [] => .rat 1
    | r :: rs => rs.foldl .mul r
  pure (k, if neg then .neg c else c)

def polyOf (e : Expr) : Option (Poly ℚ) := do
  let (p, q) ← ratFn e
  if q = 1 then pure p else none

/-- The rewritten text (ASCII, in the variable `v`), or `none` if `G` is not of the shape. -/
def rewrite (G : Expr) (v : String) : Option String := do
  let (N, D) ← match G with
    | .mul n (.inv d) => some (n, d)
    | n => some (n, .rat 1)
  -- the exponential: the first `exp(u)` in the numerator
  let rec firstExp : Expr → Option Expr
    | .exp u => some (.exp u)
    | .add a b | .mul a b => firstExp a <|> firstExp b
    | .neg a | .zpow a _ | .inv a => firstExp a
    | _ => none
  let E ← firstExp N
  let k : Int ← if D == E then some 1 else match D with
    | .zpow b j => if b == E then some j else none
    | .rat 1 => some 0
    | _ => none
  let ts ← (sumTerms N).mapM fun (neg, t) => splitTerm E neg t
  -- coefficients by exponent `j − k`
  let exps := (ts.map fun (j, _) => j - k).eraseDups
  let coef (m : Int) : Option (Poly ℚ) :=
    (ts.filter fun (j, _) => j - k == m).foldlM (fun (acc : Poly ℚ) (_, c) => do pure (acc + (← polyOf c))) 0
  let u := match E with | .exp u => u | e => e
  let arg (m : Nat) : String := if m = 1 then printFamiliar u v else printFamiliar (.mul (.rat m) u) v
  let mut parts : List (Poly ℚ × String) := []
  let ms := ((exps.map Int.natAbs).eraseDups.filter (· ≠ 0)).mergeSort (· ≤ ·)
  if ms.isEmpty then none
  for m in ms do
    let a ← coef m
    let b ← coef (-(m : Int))
    parts := parts ++ [(a + b, s!"cosh({arg m})"), (a - b, s!"sinh({arg m})")]
  let c0 ← coef 0
  let term (p : Poly ℚ) (f : String) : Option String :=
    if p = 0 then none else
    let pe := polyE ratCoef .x p
    some (if pe == .rat 1 then f else if pe == .neg (.rat 1) then s!"-{f}" else s!"{pr (fun _ => false) pe 2 false v}*{f}")
  let texts := (parts.filterMap fun (p, f) => term p f) ++
    (if c0 = 0 then [] else [pr (fun _ => false) (polyE ratCoef .x c0) 0 false v])
  if texts.isEmpty then none
  pure (texts.foldl (fun acc t => if acc = "" then t else if t.startsWith "-" then s!"{acc} - {(t.drop 1).toString}"
    else s!"{acc} + {t}") "")

end Risch.Tool.Hyperbolic
