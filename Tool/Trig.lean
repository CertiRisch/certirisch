import Tool.Syntax
import Risch.Trig.Run3
import Risch.Analytic.FloorForm

/-!
# ADR 0070 U4: trigonometric input (untrusted front end)

A trigonometric input (`sin`, `cos`, `tan`, `cot`, `sec`, `csc` of `q·x`, `q` rational) is written over `ℚ(i)`
(`sin a = (e^{ia} − e^{−ia})/(2i)`, `cos a = (e^{ia} + e^{−ia})/2`, the others as quotients) and passed to the
library's trig route, `routeTrig3` with no producers (ADR 0024). The route substitutes `t = tan(qx/2)`; when its
answer is the direct one on a rational `e_t` (`o.n = 0`), `trig_floor` (ADR 0066 A6d-1b) gives the real
antiderivative `H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋` on all of `ℝ`, with `P = Lp − Lm` (`trig_period_rioboo`).
-/

namespace Risch.Tool.Trig

open Risch Risch.Build Risch.M2I Risch.Trig Risch.Route

abbrev EK := ExprK QI

def ofQ (q : ℚ) : QI := (q : QI)

/-- `Expr` (over `ℚ`) into `ExprK QI`. -/
def ofExpr : Expr → EK
  | .x => .x
  | .rat q => .cst (ofQ q)
  | .add a b => .add (ofExpr a) (ofExpr b)
  | .mul a b => .mul (ofExpr a) (ofExpr b)
  | .neg a => .neg (ofExpr a)
  | .inv a => .inv (ofExpr a)
  | .zpow a k => .zpow (ofExpr a) k
  | .exp a => .exp (ofExpr a)
  | .log a => .log (ofExpr a)

def iE : EK := .cst ι
def eip (a : EK) : EK := .exp (.mul iE a)
def eim (a : EK) : EK := .exp (.neg (.mul iE a))
def sinK (a : EK) : EK := .mul (.add (eip a) (.neg (eim a))) (.inv (.mul (.cst (ofQ 2)) iE))
def cosK (a : EK) : EK := .mul (.add (eip a) (eim a)) (.cst (ofQ (1 / 2)))

/-- Does the source use a trigonometric function? -/
partial def hasTrig : Src → Bool
  | .app f a => f ∈ trigNames || hasTrig a
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => hasTrig a || hasTrig b
  | .neg a | .paren a => hasTrig a
  | .call _ a => hasTrig a
  | _ => false

/-- **Lower a trigonometric input** to `ExprK QI`; subterms without trigonometric functions go through the ordinary
lowering. -/
partial def lowerK (v : String) (s : Src) : Except Unsupported EK := do
  if !hasTrig s then return ofExpr (← lowerIn v s).expr
  match s with
  | .paren a => lowerK v a
  | .add a b => return .add (← lowerK v a) (← lowerK v b)
  | .sub a b => return .add (← lowerK v a) (.neg (← lowerK v b))
  | .mul a b => return .mul (← lowerK v a) (← lowerK v b)
  | .div a b => return .mul (← lowerK v a) (.inv (← lowerK v b))
  | .neg a => return .neg (← lowerK v a)
  | .pow a b =>
    match expLit? b with
    | some c => if c.den = 1 then return .zpow (← lowerK v a) c.num
                -- U6 (§14.5 item 9): a fractional power `u^c = exp(c·log u)`, the radical routes' reading
                else return .exp (.mul (.cst (ofQ c)) (.log (← lowerK v a)))
    | none => throw (.other "a non-numeric power of a trigonometric expression is not in this tool yet.")
  | .app f a =>
    let a ← lowerK v a
    match f with
    | "sin" => return sinK a
    | "cos" => return cosK a
    | "tan" => return .mul (sinK a) (.inv (cosK a))
    | "cot" => return .mul (cosK a) (.inv (sinK a))
    | "sec" => return .inv (cosK a)
    | "csc" => return .inv (sinK a)
    | "exp" => return .exp a
    | "log" | "ln" => return .log a
    | "inv" => return .inv a
    | "sqrt" => return .exp (.mul (.cst (ofQ (1 / 2))) (.log a))
    -- the real cube root `a·(a²)^(−1/3)` (as `Syntax.cbrtE`); the fourth root as `a^(1/4)`
    | "cbrt" => return .mul a (.exp (.mul (.cst (ofQ (-1 / 3))) (.log (.zpow a 2))))
    | "∜" => return .exp (.mul (.cst (ofQ (1 / 4))) (.log a))
    | g => throw (.other s!"'{g}' of a trigonometric expression is not in this tool yet.")
  | _ => throw (.other "this trigonometric input is not in this tool yet.")

def noPr : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def noPr2 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

end Risch.Tool.Trig
