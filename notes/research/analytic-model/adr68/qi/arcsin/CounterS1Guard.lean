import Risch.Analytic.QI.Adm
import Risch.Rational.RatFn

/-!
# ADR 0076 §16: arcsin/arccos at genus 0 (frozen draft v1, for sign-off; 2026-12-23)

For `|v| < 1`, `w = √(1 − v²)`: `arcsin v = 2·arctan(v/(1 + w))`, `arccos v = 2·arctan(w/(1 + v))` (AS-S0). For an
integrand `f(x, √(1 − u²), arcsin u)` (or arccos; not both), `u` a rational function of `x`, and a rational
parametrization `(X(s), Y(s))` of the genus-0 curve `y² = 1 − u(x)²` with inverse `S(x, y)` (a witness, checked), the
integrand in `s` is `g(s) = f(X, Y, 2·arctan T)·X′`, `T = u(X)/(1 + Y)`, in ADR 0076 §13's class; the answer is
`G ∘ σ`, `σ(x) = S(x, √(1 − u²))`. The rest of `f` may contain `exp`, `log`, trigonometric functions of `x` (they
become functions of `X(s)`) and `√(1 − u²)` itself (it becomes `Y(s)`).
-/

set_option autoImplicit false

namespace Risch.Analytic.ArcG0

open Risch Risch.Printed

/-! ## Definitions (for sign-off) -/

/-- **AS-D1.** Which inverse function, with its argument `u`. -/
inductive Arc where
  | asin (u : DExpr)
  | acos (u : DExpr)

/-- The arcsin/arccos nodes of an expression (their arguments). -/
def arcs : DExpr → List Arc
  | .arcsin a => .asin a :: arcs a
  | .add a b | .mul a b => arcs a ++ arcs b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
  | .arctan a | .rpow a _ => arcs a
  | _ => []

/-- `u` is a rational function of `x` (no transcendental node, no parameter). -/
def IsRat : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => IsRat a && IsRat b
  | .neg a | .inv a | .zpow a _ => IsRat a
  | _ => false

/-- Structural equality on rational expressions (`DExpr` has no `BEq`). -/
def sameR : DExpr → DExpr → Bool
  | .x, .x => true
  | .rat p, .rat q => p == q
  | .add a b, .add c d | .mul a b, .mul c d => sameR a c && sameR b d
  | .neg a, .neg b | .inv a, .inv b => sameR a b
  | .zpow a k, .zpow b l => k == l && sameR a b
  | _, _ => false

/-- **AS-D1 `InArcG0 e`** (the fragment): one inverse function, always with the same rational argument `u`
(arcsin and arccos together refused: π). (`DExpr` has no `arccos` node yet: the draft treats `arcsin`; arccos enters
with its node, ADR 0072's semantics `Real.arccos`, as a §16 addition at the build.) -/
def InArcG0 (e : DExpr) : Option DExpr :=
  match arcs e with
  | [] => none
  | .asin u :: rest => if IsRat u && rest.all (fun a => match a with | .asin v => sameR v u | _ => false) then some u
    else none
  | .acos _ :: _ => none

/-- **AS-W `ParamW`** (a witness, rule 9c): `X(s)`, `Y(s)` as rational expressions in `s` (written with `.x` for `s`),
and `S(x, y)` with `.x` for `x` and `.param 0` for `y`. -/
structure ParamW where
  X : DExpr
  Y : DExpr
  S : DExpr

/-- `vᵏ` by repeated multiplication. -/
def powR (v : RatFn ℚ) : ℕ → RatFn ℚ
  | 0 => 1
  | k + 1 => v * powR v k

/-- Evaluate a rational expression (`.x ↦ vx`, `.param 0 ↦ vy`) in `ℚ(t)`. -/
def evalR (vx vy : RatFn ℚ) : DExpr → Option (RatFn ℚ)
  | .x => some vx
  | .param 0 => some vy
  | .rat q => some (RatFn.ofPoly (CompPoly.CPolynomial.C q))
  | .add a b => do pure ((← evalR vx vy a) + (← evalR vx vy b))
  | .mul a b => do pure ((← evalR vx vy a) * (← evalR vx vy b))
  | .neg a => do pure (-(← evalR vx vy a))
  | .inv a => do let v ← evalR vx vy a; if v.num == 0 then none else pure v⁻¹
  | .zpow a k => do let v ← evalR vx vy a; if k ≥ 0 then pure (powR v k.toNat) else
      if v.num == 0 then none else pure (powR v⁻¹ k.natAbs)
  | _ => none

/-- `ℚ(x)[y]/(y² − q)`: pairs `a + b·y`. -/
structure QY where
  a : RatFn ℚ
  b : RatFn ℚ

/-- Products and powers in `ℚ(x)[y]/(y² − q)`. -/
def mulQY (q : RatFn ℚ) (u v : QY) : QY := ⟨u.a * v.a + u.b * v.b * q, u.a * v.b + u.b * v.a⟩
def invQY (q : RatFn ℚ) (u : QY) : Option QY :=
  let n := u.a * u.a - u.b * u.b * q
  if n.num == 0 then none else some ⟨u.a * n⁻¹, -u.b * n⁻¹⟩
def powQY (q : RatFn ℚ) (u : QY) : ℕ → QY
  | 0 => ⟨1, 0⟩
  | k + 1 => mulQY q u (powQY q u k)
def zpowQY (q : RatFn ℚ) (u : QY) (k : ℤ) : Option QY :=
  if k ≥ 0 then some (powQY q u k.toNat) else (invQY q u).map fun v => powQY q v k.natAbs

/-- Evaluate in `ℚ(x)[y]/(y² − q)` (`.x ↦ x`, `.param 0 ↦ y`). -/
def evalQY (q : RatFn ℚ) : DExpr → Option QY
  | .x => some ⟨RatFn.ofPoly CompPoly.CPolynomial.X, 0⟩
  | .param 0 => some ⟨0, 1⟩
  | .rat r => some ⟨RatFn.ofPoly (CompPoly.CPolynomial.C r), 0⟩
  | .add e f => do let u ← evalQY q e; let v ← evalQY q f; pure ⟨u.a + v.a, u.b + v.b⟩
  | .mul e f => do let u ← evalQY q e; let v ← evalQY q f; pure ⟨u.a * v.a + u.b * v.b * q, u.a * v.b + u.b * v.a⟩
  | .neg e => do let u ← evalQY q e; pure ⟨-u.a, -u.b⟩
  | .zpow e k => do zpowQY q (← evalQY q e) k
  | .inv e => do
      let u ← evalQY q e
      let n := u.a * u.a - u.b * u.b * q
      if n.num == 0 then none else pure ⟨u.a * n⁻¹, -u.b * n⁻¹⟩
  | _ => none

/-- A rational expression `F(x)` composed with an element of `ℚ(x)[y]/(y² − q)` (for `X(S(x, y))`). -/
def composeQY (q : RatFn ℚ) (F : DExpr) (z : QY) : Option QY :=
  let rec go : DExpr → Option QY
    | .x => some z
    | .rat r => some ⟨RatFn.ofPoly (CompPoly.CPolynomial.C r), 0⟩
    | .add e f => do let u ← go e; let v ← go f; pure ⟨u.a + v.a, u.b + v.b⟩
    | .mul e f => do let u ← go e; let v ← go f; pure ⟨u.a * v.a + u.b * v.b * q, u.a * v.b + u.b * v.a⟩
    | .neg e => do let u ← go e; pure ⟨-u.a, -u.b⟩
    | .zpow e k => do zpowQY q (← go e) k
    | .inv e => do
        let u ← go e
        let n := u.a * u.a - u.b * u.b * q
        if n.num == 0 then none else pure ⟨u.a * n⁻¹, -u.b * n⁻¹⟩
    | _ => none
  go F

def eqR (f g : RatFn ℚ) : Bool := decide (RatFn.Equiv f g)

/-- `X(s)`, `Y(s)` and `u(X(s))` in `ℚ(s)`, and `u(x)` in `ℚ(x)`. -/
def sVar : RatFn ℚ := RatFn.ofPoly (CompPoly.CPolynomial.X (R := ℚ))

/-- **AS-D2, check 1:** `Y(s)² = 1 − u(X(s))²`. -/
def checkCurve (u : DExpr) (w : ParamW) : Bool :=
  match evalR sVar 0 w.X, evalR sVar 0 w.Y with
  | some Xs, some Ys => match evalR Xs 0 u with
    | some uX => eqR (Ys * Ys) (1 - uX * uX)
    | none => false
  | _, _ => false

/-- **AS-D2, check 2:** `S(X(s), Y(s)) = s`. -/
def checkLeft (w : ParamW) : Bool :=
  match evalR sVar 0 w.X, evalR sVar 0 w.Y with
  | some Xs, some Ys => match evalR Xs Ys w.S with
    | some SXY => eqR SXY sVar
    | none => false
  | _, _ => false

/-- **AS-D2, check 3:** `X(S(x, y)) = x` and `Y(S(x, y)) = y` modulo `y² = 1 − u(x)²`. -/
def checkRight (u : DExpr) (w : ParamW) : Bool :=
  match evalR sVar 0 u with
  | none => false
  | some ux =>
    let q := 1 - ux * ux
    match evalQY q w.S with
    | some Sxy =>
      match composeQY q w.X Sxy, composeQY q w.Y Sxy with
      | some xs, some ys => eqR xs.a sVar && eqR xs.b 0 && eqR ys.a 0 && eqR ys.b 1
      | _, _ => false
    | none => false

/-- **AS-D2 `checkParam u w`** (exact): the three checks. -/
def checkParam (u : DExpr) (w : ParamW) : Bool := checkCurve u w && checkLeft w && checkRight u w

/-- **AS-D3.** `T(s) = u(X(s))/(1 + Y(s))` (arcsin), as an expression in `s`. -/
def Tof (u : DExpr) (w : ParamW) : DExpr := .mul (substX w.X u) (.inv (.add (.rat 1) w.Y))
where
  substX (X : DExpr) : DExpr → DExpr
    | .x => X
    | .add a b => .add (substX X a) (substX X b)
    | .mul a b => .mul (substX X a) (substX X b)
    | .neg a => .neg (substX X a)
    | .inv a => .inv (substX X a)
    | .zpow a k => .zpow (substX X a) k
    | e => e

/-- The circle's witness in the parameter `t = s/(1 - 2s)` (so `s = t/(1 + 2t)`), with a pole at `s = 1/2`, `x = 4/5`. -/
def dT : DExpr := .inv (.add (.add (.mul (.rat 5) (.zpow .x 2)) (.mul (.rat 4) .x)) (.rat 1))
def wPole : ParamW := ⟨.mul (.add (.mul (.rat 4) (.zpow .x 2)) (.mul (.rat 2) .x)) dT,
  .mul (.add (.add (.mul (.rat 3) (.zpow .x 2)) (.mul (.rat 4) .x)) (.rat 1)) dT,
  .mul .x (.inv (.add (.add (.rat 1) (.param 0)) (.neg (.mul (.rat 2) .x))))⟩
#guard checkParam .x wPole
#guard !checkParam (.mul (.rat 2) .x) wPole

end Risch.Analytic.ArcG0
