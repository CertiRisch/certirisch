import Risch.Analytic.QI.Adm
import Risch.Rational.RatFn
import Risch.Display.Tower
import Risch.Analytic.QI.Route

/-!
# ADR 0076 §16: arcsin/arccos at genus 0, the definitions (signed by the lead, 2026-12-23)

The integrand `e(x, √(1 − u²), arcsin u)`, `u` rational in `x`, a checked parametrization `(X(s), Y(s), S(x, y))` of
`y² = 1 − u(x)²`. `fwd` turns `e` into a function of `s`; the ℚ(i) route runs on `gOf = fwd e · X′`. The printed formula
`P(x)` is checked the same way: `checkQ` on `fwd P` against `gOf e`. Proofs: `ArcSound.lean`; `u = αx + β` on its whole
interval: `ArcAffine.lean`. Tests: `Test/Adr76Arcsin.lean`.
-/

set_option autoImplicit false

namespace Risch.Analytic.ArcG0

open Risch Risch.Printed Risch.Display Risch.Analytic.QI Risch.M2I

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

/-- The environment reading `y` as `√(1 − u(x)²)`. -/
noncomputable def envY (u : DExpr) (x : ℝ) : ℕ → ℝ := fun i => if i = 0 then Real.sqrt (1 - (u.val (fun _ => 0) x) ^ 2) else 0

/-! ## The transform (AS-D3) -/

/-- Two rational expressions with the same value in `ℚ(x)`. -/
def sameV (a b : DExpr) : Bool :=
  match evalR sVar 0 a, evalR sVar 0 b with
  | some va, some vb => eqR va vb
  | _, _ => false
/-- `1 − u²`. -/
def circ (u : DExpr) : DExpr := .add (.rat 1) (.neg (.mul u u))
/-- `u(X(s))`. -/
def uX (u : DExpr) (w : ParamW) : DExpr := Tof.substX w.X u
/-- `Y/(1 + u(X))` (arccos). -/
def Tac (u : DExpr) (w : ParamW) : DExpr := .mul w.Y (.inv (.add (.rat 1) (uX u w)))

/-- **AS-D3.** `x ↦ X(s)`, `(1 − u²)^(k/2) ↦ Y(s)^k`, `arcsin u ↦ 2·arctan(u(X)/(1 + Y))`,
`arccos u ↦ 2·arctan(Y/(1 + u(X)))`. -/
def fwd (u : DExpr) (w : ParamW) : DExpr → DExpr
  | .x => w.X
  | .add a b => .add (fwd u w a) (fwd u w b)
  | .mul a b => .mul (fwd u w a) (fwd u w b)
  | .neg a => .neg (fwd u w a)
  | .inv a => .inv (fwd u w a)
  | .zpow a k => .zpow (fwd u w a) k
  | .rpow a q => if sameV a (circ u) && q.den == 2 then .zpow w.Y q.num else .rpow (fwd u w a) q
  | .exp a => .exp (fwd u w a)
  | .log a => .log (fwd u w a)
  | .sin a => .sin (fwd u w a)
  | .cos a => .cos (fwd u w a)
  | .tan a => .tan (fwd u w a)
  | .cot a => .cot (fwd u w a)
  | .sec a => .sec (fwd u w a)
  | .csc a => .csc (fwd u w a)
  | .arctan a => .arctan (fwd u w a)
  | .arcsin a => if sameV a u then .mul (.rat 2) (.arctan (Tof u w)) else .arcsin (fwd u w a)
  | .arccos a => if sameV a u then .mul (.rat 2) (.arctan (Tac u w)) else .arccos (fwd u w a)
  | e => e

/-- The nodes `fwd` handles. -/
def Plain : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => Plain a && Plain b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
  | .arctan a | .arcsin a | .arccos a => Plain a
  | _ => false

/-- The integrand in `s`: `f(X, Y, 2·arctan T)·X′`. -/
def gOf (u : DExpr) (w : ParamW) (e : DExpr) : DExpr := .mul (fwd u w e) (derivD w.X)

/-- `σ x = S(x, √(1 − u(x)²))`. -/
noncomputable def sig (u : DExpr) (w : ParamW) (x : ℝ) : ℝ := (w.S).val (envY u x) x

/-- **Where the parametrization is usable:** `u` and `S` defined at `x`, `|u x| < 1`, `X` and `Y` defined at `σ x`. -/
def ParamAt (u : DExpr) (w : ParamW) (x : ℝ) : Prop :=
  u.DefinedAt (fun _ => 0) x ∧ |u.val (fun _ => 0) x| < 1 ∧ (w.S).DefinedAt (envY u x) x ∧
    (w.X).DefinedAt (fun _ => 0) (sig u w x) ∧ (w.Y).DefinedAt (fun _ => 0) (sig u w x)

abbrev e0 : ℕ → ℝ := fun _ => 0

end Risch.Analytic.ArcG0
