import Risch.Analytic.QI.ArcSound

/-!
# ADR 0076 §18: one square root `√q`, the definitions (CQ-D1 to D4; signed by the lead, 2026-12-24)

The integrand uses `x`, square roots of `q·r²`, and arcsin or arccos of `a` with `1 − a² = q·r²`. `(X(s), Y(s), S(x, y))` is a
checked parametrization of `y² = q`. `fwdC` turns a formula in `x` into one in `s`; the ℚ(i) route runs on `gOfC = fwdC e · X′`.
Theorems: `ConicSound.lean`. §16 is the case `q = 1 − u²`, `r = 1`: `ArcConic.lean`. Tests: `Test/Adr76Conic.lean`.
-/

set_option autoImplicit false
namespace Risch.Analytic.Conic
open Risch Risch.Printed Risch.Display Risch.Analytic Risch.Analytic.QI Risch.Analytic.ArcG0 Risch.Analytic.AC1 Risch.M2I Filter Topology

/-- CQ-W (witness): square-root radicands `a = q·r²` and arcsin/arccos arguments with `1 − a² = q·r²`, as pairs `(a, r)`;
`red`: reduced forms, in `s`, of the arctan arguments `fwdC` writes for arcsin and arccos. -/
structure RootW where
  rad : List (DExpr × DExpr)
  arc : List (DExpr × DExpr)
  red : List DExpr

def checkCurveC (q : DExpr) (w : ParamW) : Bool :=
  match evalR sVar 0 w.X, evalR sVar 0 w.Y with
  | some Xs, some Ys => match evalR Xs 0 q with
    | some qX => eqR (Ys * Ys) qX
    | none => false
  | _, _ => false
def checkRightC (q : DExpr) (w : ParamW) : Bool :=
  match evalR sVar 0 q with
  | none => false
  | some qx =>
    match evalQY qx w.S with
    | some Sxy =>
      match composeQY qx w.X Sxy, composeQY qx w.Y Sxy with
      | some xs, some ys => eqR xs.a sVar && eqR xs.b 0 && eqR ys.a 0 && eqR ys.b 1
      | _, _ => false
    | none => false
/-- CQ-D1: `Y² = q(X)`, `S(X, Y) = s`, `X(S) = x` and `Y(S) = y` modulo `y² = q`. -/
def checkConic (q : DExpr) (w : ParamW) : Bool := checkCurveC q w && checkLeft w && checkRightC q w
/-- CQ-D2: each pair `(a, r)` is a witness; `a = q·r²` (or `1 − a² = q·r²`) is checked. This does not fix the sign of `r`: `r` and `−r`
both pass. `ConicAt` asks `0 < r`. Each form in `red` must be one `evalR` reads, so not `1/0`, which no point could satisfy. -/
def checkRoots (q : DExpr) (rs : RootW) : Bool :=
  rs.rad.all (fun p => sameV p.1 (.mul q (.mul p.2 p.2))) && rs.arc.all (fun p => sameV (circ p.1) (.mul q (.mul p.2 p.2))) &&
    rs.red.all fun t => (evalR sVar 0 t).isSome

def isOne : DExpr → Bool | .rat c => c == 1 | _ => false
/-- `r(X)·Y`, and `Y` itself for `r = 1`. -/
def rootS (w : ParamW) (r : DExpr) : DExpr := if isOne r then w.Y else .mul (uX r w) w.Y
def findR (l : List (DExpr × DExpr)) (a : DExpr) : Option (DExpr × DExpr) := l.find? fun p => sameV a p.1

/-- `raw`, or the first listed form with the same value in `ℚ(s)` (checked here, so a wrong form is never written). -/
def argT (rs : RootW) (raw : DExpr) : DExpr := (rs.red.find? fun t => sameV raw t).getD raw

/-- CQ-D3 (amended: the arctan arguments go through `argT`; every constructor is listed): `x ↦ X`, `a^(k/2) ↦ (r(X)·Y)^k`, `arcsin a ↦ 2·arctan(a(X)/(1 + r(X)·Y))`, `arccos a ↦ 2·arctan(r(X)·Y/(1 + a(X)))`, each argument up to `argT`. -/
def fwdC (w : ParamW) (rs : RootW) : DExpr → DExpr
  | .x => w.X
  | .rat c => .rat c
  | .add a b => .add (fwdC w rs a) (fwdC w rs b)
  | .mul a b => .mul (fwdC w rs a) (fwdC w rs b)
  | .neg a => .neg (fwdC w rs a)
  | .inv a => .inv (fwdC w rs a)
  | .zpow a k => .zpow (fwdC w rs a) k
  | .rpow a p => match (if p.den == 2 then findR rs.rad a else none) with
    | some b => .zpow (rootS w b.2) p.num
    | none => .rpow (fwdC w rs a) p
  | .exp a => .exp (fwdC w rs a)
  | .log a => .log (fwdC w rs a)
  | .sin a => .sin (fwdC w rs a)
  | .cos a => .cos (fwdC w rs a)
  | .tan a => .tan (fwdC w rs a)
  | .cot a => .cot (fwdC w rs a)
  | .sec a => .sec (fwdC w rs a)
  | .csc a => .csc (fwdC w rs a)
  | .arctan a => .arctan (fwdC w rs a)
  | .arcsin a => match findR rs.arc a with
    | some b => .mul (.rat 2) (.arctan (argT rs (.mul (uX b.1 w) (.inv (.add (.rat 1) (rootS w b.2))))))
    | none => .arcsin (fwdC w rs a)
  | .arccos a => match findR rs.arc a with
    | some b => .mul (.rat 2) (.arctan (argT rs (.mul (rootS w b.2) (.inv (.add (.rat 1) (uX b.1 w))))))
    | none => .arccos (fwdC w rs a)
  -- unchanged: the constructors `Plain` refuses, so no theorem speaks about them
  | .param i => .param i
  | .pi => .pi
  | .abs a => .abs a
  | .sinh a => .sinh a
  | .cosh a => .cosh a
  | .tanh a => .tanh a
  | .coth a => .coth a
  | .sech a => .sech a
  | .csch a => .csch a
  | .floor a => .floor a
  | .algRoot P k => .algRoot P k
  | .y => .y

def gOfC (w : ParamW) (rs : RootW) (e : DExpr) : DExpr := .mul (fwdC w rs e) (derivD w.X)
noncomputable def envQ (q : DExpr) (x : ℝ) : ℕ → ℝ := fun i => if i = 0 then Real.sqrt (q.val e0 x) else 0
noncomputable def sigC (q : DExpr) (w : ParamW) (x : ℝ) : ℝ := (w.S).val (envQ q x) x

/-- CQ-D4, where the parametrization is usable. The clause on the pairs is CQ-S4: `√(q·r²) = r·√q` only for `r > 0`.
It covers every listed pair and every form in `red`, used or not, so a producer lists only what it uses. Points where `S` has a pole are left out: that
depends on the witness, not on the integrand. -/
def ConicAt (q : DExpr) (w : ParamW) (rs : RootW) (x : ℝ) : Prop :=
  q.DefinedAt e0 x ∧ 0 < q.val e0 x ∧ (w.S).DefinedAt (envQ q x) x ∧ (w.X).DefinedAt e0 (sigC q w x) ∧
    (w.Y).DefinedAt e0 (sigC q w x) ∧ (∀ p ∈ rs.rad ++ rs.arc, p.1.DefinedAt e0 x ∧ p.2.DefinedAt e0 x ∧ 0 < p.2.val e0 x) ∧
    ∀ t ∈ rs.red, t.DefinedAt e0 (sigC q w x)

end Risch.Analytic.Conic
