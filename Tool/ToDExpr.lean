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

/-- `Src → DExpr` in the variable `v`, with `yv` (if given) read as the curve variable `.y` (ADR 0074 §17.5: a typed
curve's answer read back for `checkC`), and the names `ps` read as parameters `.param i` (ADR 0078). -/
partial def ofSrcP (v : String) (yv : Option String) (ps : List String) : Src → Option DExpr
  | .num s => (DExpr.rat ·) <$> parseNum s
  | .ident s =>
    if s == v then some .x
    else if yv == some s then some .y
    -- ADR 0078: a parameter, numbered by its place in `ps` (one map for the formula and the integrand)
    else if let some i := ps.idxOf? s then some (.param i)
    else if s == "pi" || s == "π" then some .pi
    else if s == "e" then some (.exp (.rat 1))
    else none
  | .paren a => ofSrcP v yv ps a
  | .add a b => do pure (.add (← ofSrcP v yv ps a) (← ofSrcP v yv ps b))
  | .sub a b => do pure (.add (← ofSrcP v yv ps a) (.neg (← ofSrcP v yv ps b)))
  | .mul a b => do pure (.mul (← ofSrcP v yv ps a) (← ofSrcP v yv ps b))
  | .div a b => do pure (.mul (← ofSrcP v yv ps a) (.inv (← ofSrcP v yv ps b)))
  | .neg a => do pure (.neg (← ofSrcP v yv ps a))
  | .pow a b =>
    match a with
    | .ident "e" => do pure (.exp (← ofSrcP v yv ps b))
    | _ => match expLit? b with
      | some c => do
        let a ← ofSrcP v yv ps a
        pure (if c.den = 1 then .zpow a c.num else .rpow a c)
      | none => none
  | .app f a => do
    let a ← ofSrcP v yv ps a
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
    -- answered by `ArcRoute` (ADR 0076 §16)
    | "arccos" | "acos" => pure (.arccos a)
    | "arcsin" | "asin" => pure (.arcsin a)
    | "floor" => pure (.floor a)
    | _ => none
  | .call _ _ => none

/-- `Src → DExpr` without parameters. -/
def ofSrcY (v : String) (yv : Option String) : Src → Option DExpr := ofSrcP v yv []

/-- `Src → DExpr` in the variable `v` (no curve variable). -/
def ofSrc (v : String) : Src → Option DExpr := ofSrcY v none

end Risch.Tool.ToDExpr
