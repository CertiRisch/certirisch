import Tool.Syntax
import Risch.Printed.Semantics

/-!
# The tool's parsed input as ADR 0072's `DExpr`, and back (untrusted; ADR 0076 Q4)

One converter from the parser's `Src` to the printed-formula language `Risch.Printed.DExpr`, for every route that
takes a `DExpr` (ADR 0076's `runQ` first) and for main's display work, so that there is only one (the lead,
2026-12-22).

- `ofSrc v s`: `none` for what `DExpr` cannot say or the tool does not read as input here (other letters, unknown
  calls, `cbrt`, `∜`, `acos`, a non-numeric power not of `e`). `e` is `exp(1)`, `π` is `pi`.
- `toText v d`: ASCII that the tool's parser reads back (the round trip), `|a|` for `abs` (DispCheck reads bars).
  It is a stopgap until main's single `DForm` printer exists, and is to be replaced by it, not grown.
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
    | "arcsin" | "asin" => pure (.arcsin a)
    | "floor" => pure (.floor a)
    | _ => none
  | .call _ _ => none

/-- A rational in ASCII: `3`, `(-3)`, `(2/3)`, `(-2/3)`. -/
def ratText (q : ℚ) : String :=
  if q.den == 1 then (if q < 0 then s!"({q.num})" else toString q.num)
  else s!"({q.num}/{q.den})"

/-- `toText`'s worker: the text and its precedence (1 sum, 2 product, 3 power base, 4 atom). -/
partial def go (v : String) : DExpr → String × Nat
  | .x => (v, 4)
  | .param i => (s!"p{i}", 4)
  | .rat q => (ratText q, 4)
  | .pi => ("pi", 4)
  | .add a (.mul (.rat c) m) =>
    let t := fun (k : ℚ) => if k == 1 then wrap v 2 m else wrap v 2 (.mul (.rat k) m)
    if c < 0 then (s!"{(go v a).1} - {t (-c)}", 1) else (s!"{(go v a).1} + {t c}", 1)
  | .add a (.neg b) => (s!"{(go v a).1} - {wrap v 2 b}", 1)
  | .add a b => (s!"{(go v a).1} + {wrap v 1 b}", 1)
  | .mul (.rat c) m => if c == -1 then (s!"-{wrap v 2 m}", 1) else (s!"{ratText c}*{wrap v 2 m}", 2)
  | .mul a (.inv b) => (s!"{wrap v 2 a}/{wrap v 3 b}", 2)
  | .mul a b => (s!"{wrap v 2 a}*{wrap v 3 b}", 2)
  | .neg a => (s!"-{wrap v 2 a}", 1)
  | .inv a => (s!"1/{wrap v 3 a}", 2)
  | .zpow a k => (s!"{wrap v 4 a}^{if k < 0 then s!"({k})" else toString k}", 3)
  | .rpow a q => (s!"{wrap v 4 a}^{ratText q}", 3)
  | .abs a => (s!"|{(go v a).1}|", 4)
  | .exp a => (s!"exp({(go v a).1})", 4)
  | .log (.abs a) => (s!"log|{(go v a).1}|", 4)
  | .log a => (s!"log({(go v a).1})", 4)
  | .sin a => (s!"sin({(go v a).1})", 4) | .cos a => (s!"cos({(go v a).1})", 4)
  | .tan a => (s!"tan({(go v a).1})", 4) | .cot a => (s!"cot({(go v a).1})", 4)
  | .sec a => (s!"sec({(go v a).1})", 4) | .csc a => (s!"csc({(go v a).1})", 4)
  | .sinh a => (s!"sinh({(go v a).1})", 4) | .cosh a => (s!"cosh({(go v a).1})", 4)
  | .tanh a => (s!"tanh({(go v a).1})", 4) | .coth a => (s!"coth({(go v a).1})", 4)
  | .sech a => (s!"sech({(go v a).1})", 4) | .csch a => (s!"csch({(go v a).1})", 4)
  | .arctan a => (s!"arctan({(go v a).1})", 4)
  | .arcsin a => (s!"arcsin({(go v a).1})", 4)
  | .floor a => (s!"floor({(go v a).1})", 4)
  | .algRoot _ _ => ("?", 4)
where
  /-- The text, in parentheses when its precedence is below `p`. -/
  wrap (v : String) (p : Nat) (d : DExpr) : String :=
    let (s, q) := go v d
    if q < p then s!"({s})" else s

/-- **The ASCII text of a formula** in the variable `v`. **TEMPORARY** (the lead, 2026-12-22): kept only until main's
single `DForm` printer exists, which replaces it; not to be extended. -/
def toText (v : String) (d : DExpr) : String := (go v d).1

end Risch.Tool.ToDExpr
