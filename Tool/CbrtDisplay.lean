import Tool.RadDisplay
import Tool.RoundTrip

/-!
# ADR 0070 §28.18: answers to `∛` inputs printed with `∛` (untrusted display code)

An input with `∛U` is lowered to `U·(U²)^(−1/3)` (§28.17), so a printed answer carries radicals of `U²`
(`((x² + 2x + 1)^(1/3))²/(x + 1)` for `∛(x + 1)`). Here the printed answer is rewritten with `t = ∛U`, the real cube
root, by one identity and the field arithmetic of `ℚ(x)[t]/(t³ − U)`:

- **The identity:** `(κ³·U²)^(k/3) = κ^k·t^(2k)` for every real `U ≠ 0` and rational `κ > 0` (both sides are
  `κ^k·|U|^(2k/3)`). Only radicals of this form are rewritten: a principal `U^(k/3)` is never read as `∛`.
- **The arithmetic:** each maximal subtree built from `x`, numbers, `+ − · /`, integer powers and such radicals is
  evaluated to `p₀ + p₁·t + p₂·t²` (`pᵢ ∈ ℚ(x)`, `t³ = U`) and printed from there; logarithms, arctangents and
  constant roots are kept, with their arguments rewritten.

The rewrite is shown only if the whole formula passes DispCheck against the input on **both signs of `U`** (at least
three sample points where `U < 0` and three where `U > 0`, counting only points where the input is defined, unless a
side has fewer) and reads back from its
Unicode form (`RoundTrip.unicodeOk`); otherwise the earlier print stays (it is correct, only longer).
-/

namespace Risch.Tool.CbrtDisplay

open Risch Risch.Build Risch.Tool RadDisplay

/-- `p₀ + p₁·t + p₂·t²` with `t³ = U`. -/
structure K where
  p0 : Q0 := 0
  p1 : Q0 := 0
  p2 : Q0 := 0

namespace K
def c (v : Q0) : K := { p0 := v }
def t : K := { p1 := 1 }
def hasT (a : K) : Bool := !(decide (a.p1 = 0) && decide (a.p2 = 0))
def add (a b : K) : K := ⟨a.p0 + b.p0, a.p1 + b.p1, a.p2 + b.p2⟩
def neg (a : K) : K := ⟨-a.p0, -a.p1, -a.p2⟩
def mul (U : Q0) (a b : K) : K :=
  ⟨a.p0 * b.p0 + U * (a.p1 * b.p2 + a.p2 * b.p1),
   a.p0 * b.p1 + a.p1 * b.p0 + U * (a.p2 * b.p2),
   a.p0 * b.p2 + a.p1 * b.p1 + a.p2 * b.p0⟩
/-- The inverse through the norm: `(a₀ + a₁t + a₂t²)·(A + Bt + Ct²) = N` with `A = a₀² − U·a₁a₂`,
`B = U·a₂² − a₀a₁`, `C = a₁² − a₀a₂`. -/
def inv (U : Q0) (a : K) : Option K :=
  let A := a.p0 * a.p0 - U * (a.p1 * a.p2)
  let B := U * (a.p2 * a.p2) - a.p0 * a.p1
  let C := a.p1 * a.p1 - a.p0 * a.p2
  let N := a.p0 * A + U * (a.p1 * C + a.p2 * B)
  if N = 0 then none else some ⟨A / N, B / N, C / N⟩
def pow (U : Q0) (a : K) : ℕ → K
  | 0 => c 1
  | n + 1 => mul U (pow U a n) a
def zpow (U : Q0) (a : K) (k : ℤ) : Option K :=
  if 0 ≤ k then some (pow U a k.toNat) else (inv U a).map fun b => pow U b k.natAbs
end K

/-- `κ` with `A = κ³·Uᵉ`, `κ > 0` rational (`A`, `U` in `ℚ(x)`; `e = 2`, or `1` for the principal twin). -/
def kappa? (U A : Q0) (e : ℕ := 2) : Option ℚ := do
  let r : Q0 := A / (if e = 1 then U else U * U)
  let n := numQ r; let d := denQ r
  if n.natDegree ≠ 0 || d.natDegree ≠ 0 then none
  let q : ℚ := n.coeff 0 / d.coeff 0
  if q ≤ 0 then none
  ratRoot? q (1 / 3)

/-- A subtree as an element of `ℚ(x)[t]`, if it is built from `v`, numbers, `+ − · /`, integer powers and radicals
`(κ³U²)^(k/3)`. -/
partial def toK (U : Q0) (v : String) (s : Src) (principal : Bool := false) : Option K := do
  if let some q := lit? s then return K.c (q : Q0)
  match s with
  | .ident n => if n = v then return K.c (ofPQ CompPoly.CPolynomial.X) else none
  | .paren a => toK U v a principal
  | .add a b => return K.add (← toK U v a principal) (← toK U v b principal)
  | .sub a b => return K.add (← toK U v a principal) (K.neg (← toK U v b principal))
  | .mul a b => return K.mul U (← toK U v a principal) (← toK U v b principal)
  | .div a b => return K.mul U (← toK U v a principal) (← K.inv U (← toK U v b principal))
  | .neg a => return K.neg (← toK U v a principal)
  | .pow a b =>
    let c ← expLit? b
    if c.den = 1 then K.zpow U (← toK U v a principal) c.num
    else if c.den = 3 then
      -- the identity: `(κ³U²)^(k/3) = κ^k·t^(2k)` (real, every `U ≠ 0`); nothing else is a cube root here
      let A ← toK U v a principal
      if A.hasT then none
      let κk (κ : ℚ) : K := K.c ((κ ^ c.num.natAbs : ℚ) ^ (if c.num < 0 then -1 else 1 : ℤ) : ℚ)
      match kappa? U A.p0 with
      | some κ => return K.mul U (κk κ) (← K.zpow U K.t (2 * c.num))
      | none =>
        -- the principal twin's radical `(κ³U)^(k/3)`, read on the real branch `t` (display only, checked below)
        if !principal then none
        let κ ← kappa? U A.p0 1
        return K.mul U (κk κ) (← K.zpow U K.t c.num)
    else none
  | _ => none

/-- `p` printed in `v` (a rational function, its denominator factored as RD6 does). -/
def q0Text (p : Q0) (v : String) : String := printFamiliar (exprOf .x p) v

/-- `p₀ + p₁·∛U + p₂·(∛U)²`, as parser-readable text (`cbrt(U)`). -/
def kText (U : Q0) (v : String) (a : K) : String :=
  let r := s!"cbrt({q0Text U v})"
  let term (p : Q0) (tp : String) : Option String :=
    if p = 0 then none
    else if tp = "" then some (q0Text p v)
    else if p = 1 then some tp
    else if p = -1 then some s!"-{tp}"
    else
      let pt := q0Text p v
      -- a sum, or a fraction (`1/2·∛u` reads as `1/(2·∛u)`), is parenthesized
      let topSlash := (pt.toList.foldl (fun (d, f) c =>
        if c == '(' then (d + 1, f) else if c == ')' then (d - 1, f) else (d, f || (c == '/' && d == 0))) ((0 : Int), false)).2
      let simple := !pt.contains '+' && !((pt.drop 1).toString.contains '-') && !topSlash
      some (if simple then s!"{pt}*{tp}" else s!"({pt})*{tp}")
  let ts := [term a.p2 s!"{r}^2", term a.p1 r, term a.p0 ""].filterMap id
  match ts with
  | [] => "0"
  | t0 :: rest => rest.foldl (fun acc t => if t.startsWith "-" then s!"{acc} - {(t.drop 1).toString}" else s!"{acc} + {t}") t0

/-- Does the subtree contain a radical with denominator 3 (the only thing worth rewriting)? -/
partial def hasCubeRad : Src → Bool
  | .pow a b => (expLit? b).any (·.den = 3) || hasCubeRad a || hasCubeRad b
  | .add a b | .sub a b | .mul a b | .div a b => hasCubeRad a || hasCubeRad b
  | .neg a | .paren a | .app _ a | .call _ a => hasCubeRad a
  | _ => false

/-- A sum or difference (or a negation) needs parentheses as a factor, a divisor, a base or a subtrahend. -/
def isSum : Src → Bool
  | .add .. | .sub .. | .neg .. => true
  | _ => false

/-- The rewrite of a printed formula's tree: each maximal subtree in `ℚ(x)[t]` that has a cube radical is replaced by
its normal form, parenthesized only where its context needs it (`tight`: a factor, divisor, base or subtrahend); other
nodes are kept, with their children rewritten. -/
partial def rewrite (U : Q0) (v : String) (tight : Bool) (s : Src) (principal : Bool := false) : Src :=
  if hasCubeRad s then
    match toK U v s principal with
    | some a =>
      match parseRaw (kText U v a) with
      | .ok t => if tight && isSum t then .paren t else t
      | .error _ => s
    | none =>
      match s with
      | .add a b => .add (rewrite U v false a principal) (rewrite U v false b principal)
      | .sub a b => .sub (rewrite U v false a principal) (rewrite U v true b principal)
      | .mul a b => .mul (rewrite U v true a principal) (rewrite U v true b principal)
      | .div a b => .div (rewrite U v true a principal) (rewrite U v true b principal)
      | .neg a => .neg (rewrite U v true a principal)
      | .paren a => .paren (rewrite U v false a principal)
      | .pow a b => .pow (rewrite U v true a principal) b
      | .app f a => .app f (rewrite U v false a principal)
      | .call f a => .call f (rewrite U v false a principal)
      | _ => s
  else s

/-- Parentheses around a single atom or application are dropped (`(cbrt(x))`). -/
partial def tidy : Src → Src
  | .paren a =>
    match tidy a with
    | .num n => .num n | .ident n => .ident n | .app f b => .app f b | .paren b => .paren b
    | b => .paren b
  | .add a b => .add (tidy a) (tidy b) | .sub a b => .sub (tidy a) (tidy b)
  | .mul a b => .mul (tidy a) (tidy b) | .div a b => .div (tidy a) (tidy b)
  | .neg a => .neg (tidy a) | .pow a b => .pow (tidy a) (tidy b)
  | .app f a => .app f (tidy a) | .call f a => .call f (tidy a)
  | s => s

/-- A parenthesized argument without its parentheses (inside `f(…)` or `|…|`). -/
def unparen : Src → Src
  | .paren a => a
  | a => a

/-- The display's text: as `srcText`, with `log(abs(A))` as `log|A|` and `abs(A)` as `|A|` (the inverse of
`DispCheck.bars`). -/
partial def txt : Src → String
  | .app "log" (.app "abs" a) => s!"log|{txt (unparen a)}|"
  | .app "abs" a => s!"|{txt (unparen a)}|"
  | .num s => s
  | .ident n => n
  | .add a b => s!"{txt a} + {txt b}"
  | .sub a b => s!"{txt a} - {txt b}"
  | .mul a b => s!"{txt a}*{txt b}"
  | .div a b => s!"{txt a}/{txt b}"
  | .neg a => s!"-{txt a}"
  | .pow a b => s!"{txt a}^{txt b}"
  | .app f a => s!"{f}({txt (unparen a)})"
  | .paren a => s!"({txt a})"
  | .call n a => s!"{n}({txt (unparen a)})"

/-- The real cube root's argument in the input, when every `∛` (`cbrt`) has the same one. -/
partial def cbrtArgs : Src → List Src
  | .app "cbrt" a => a :: cbrtArgs a
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => cbrtArgs a ++ cbrtArgs b
  | .neg a | .paren a | .app _ a | .call _ a => cbrtArgs a
  | _ => []

/-- Sample points for the two-sided check. -/
def pts : List Float :=
  (List.range 41).map fun i => (i.toFloat - 20) * 0.37 + 0.013

/-- **The rewrite of a printed answer**, or `none` (the earlier print stays). `disp`: the display (ASCII, `log|u|`);
`input`: the input's tree; `v`: the variable. -/
def rewriteAnswer (disp : String) (input : Src) (v : String) (principal : Bool := false) : Option String := do
  let args := (cbrtArgs input).map srcText |>.eraseDups
  let [uS] := args | none
  let uSrc ← (parseRaw uS).toOption
  let uE ← (lowerIn v uSrc).toOption
  let (un, ud) ← ratFn uE.expr
  let U : Q0 := ofPQ un / ofPQ ud
  let F ← (parse (DispCheck.prep disp)).toOption
  if !hasCubeRad F then none
  let F' := tidy (rewrite U v false F principal)
  let out := txt F'
  if out == disp || hasCubeRad (← (parse (DispCheck.prep out)).toOption) then none
  -- the check on each sign of U where it has at least three sample points
  let uAt (x : Float) : Option Float := DispCheck.evalSrc v uSrc x
  -- a side counts where the integrand is defined (with `√x` beside `∛x`, it is not for x < 0)
  let defd (x : Float) : Bool := (DispCheck.evalSrc v input x).isSome
  let neg := pts.filter fun x => (uAt x).any (· < -1e-6) && defd x
  let pos := pts.filter fun x => (uAt x).any (· > 1e-6) && defd x
  if neg.length < 3 && pos.length < 3 then none
  if neg.length ≥ 3 && !DispCheck.check out input v neg then none
  if pos.length ≥ 3 && !DispCheck.check out input v pos then none
  if !RoundTrip.unicodeOk out then none
  return out

/-- The input with every `∛u` written `(u)^(1/3)`: the principal twin, whose printed formula `F(x, y)` is an
antiderivative in the function field of `y³ = u`, so on every branch of `y`, the real cube root included (display
only: the formula read with `∛` is checked against the input on both signs of `u` before it is shown). -/
partial def toPrincipal : Src → Src
  | .app "cbrt" a => .pow (.paren (toPrincipal a)) (.paren (.div (.num "1") (.num "3")))
  | .add a b => .add (toPrincipal a) (toPrincipal b) | .sub a b => .sub (toPrincipal a) (toPrincipal b)
  | .mul a b => .mul (toPrincipal a) (toPrincipal b) | .div a b => .div (toPrincipal a) (toPrincipal b)
  | .neg a => .neg (toPrincipal a) | .pow a b => .pow (toPrincipal a) (toPrincipal b)
  | .paren a => .paren (toPrincipal a) | .app f a => .app f (toPrincipal a) | .call f a => .call f (toPrincipal a)
  | s => s

end Risch.Tool.CbrtDisplay
