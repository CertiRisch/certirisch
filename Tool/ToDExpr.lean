import Tool.Syntax
import Risch.Printed.Semantics

/-!
# The tool's parsed input as ADR 0072's `DExpr`, and back (untrusted; ADR 0076 Q4)

One converter from the parser's `Src` to the printed-formula language `Risch.Printed.DExpr`, for every route that
takes a `DExpr` (ADR 0076's `runQ` first) and for main's display work, so that there is only one (the lead,
2026-12-22).

- `ofSrc v s`: `none` for what `DExpr` cannot say or the tool does not read as input here (other letters, unknown
  calls, `cbrt`, `∜`, `acos`, a non-numeric power not of `e`). `e` is `exp(1)`, `π` is `pi`.
- Printing is `Tool/Print.lean`'s (ADR 0074 §17 step 0), which replaced this module's stopgap `toText`.
-/

namespace Risch.Tool.ToDExpr

open Risch.Printed Risch.Tool Risch.Build

/-- `Src → DExpr` in the variable `v`. -/
partial def ofSrc (v : String) : Src → Option DExpr
  | .num s => (DExpr.rat ·) <$> parseNum s
  | .ident s =>
    if s == v then some .x
    else if s == "pi" || s == "π" then some .pi
    else if s == "e" then some (.exp (.rat 1))
    else none
  | .paren a => ofSrc v a
  | .add a b => do pure (.add (← ofSrc v a) (← ofSrc v b))
  | .sub a b => do pure (.add (← ofSrc v a) (.neg (← ofSrc v b)))
  | .mul a b => do pure (.mul (← ofSrc v a) (← ofSrc v b))
  | .div a b => do pure (.mul (← ofSrc v a) (.inv (← ofSrc v b)))
  | .neg a => do pure (.neg (← ofSrc v a))
  | .pow a b =>
    match a with
    | .ident "e" => do pure (.exp (← ofSrc v b))
    | _ => match expLit? b with
      | some c => do
        let a ← ofSrc v a
        pure (if c.den = 1 then .zpow a c.num else .rpow a c)
      | none => none
  | .app f a => do
    let a ← ofSrc v a
    match f with
    | "sin" => pure (.sin a) | "cos" => pure (.cos a) | "tan" => pure (.tan a)
    | "cot" => pure (.cot a) | "sec" => pure (.sec a) | "csc" => pure (.csc a)
    | "sinh" => pure (.sinh a) | "cosh" => pure (.cosh a) | "tanh" => pure (.tanh a)
    | "coth" => pure (.coth a) | "sech" => pure (.sech a) | "csch" => pure (.csch a)
    | "exp" => pure (.exp a)
    | "log" | "ln" => pure (.log a)
    | "inv" => pure (.inv a)
    | "sqrt" => pure (.rpow a (1 / 2))
    | "abs" => pure (.abs a)
    | "arctan" | "atan" => pure (.arctan a)
    -- read when §16's route lands (the parser still refuses arccos by name; ADR 0076 §16)
    | "arccos" | "acos" => pure (.arccos a)
    | "arcsin" | "asin" => pure (.arcsin a)
    | "floor" => pure (.floor a)
    | _ => none
  | .call _ _ => none

end Risch.Tool.ToDExpr
