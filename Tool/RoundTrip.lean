import Tool.Syntax
import Tool.DispCheck

/-!
# ADR 0070 §24.3: the parse–print round trip (approved §24.6; at launch, right after U5)

A runtime check on every answer and every echo, so a printer slip never reaches the user:
- **the exact form** (`--details`, JSON, the parser's syntax): `read (print e)` gives back `e`, the same tree;
- **the display**: it agrees with the exact form numerically (it is the exact form after the printer's sign and order
  normalization, A4, and `log|u|` for `log u`), at sample points where both are defined;
- **the Unicode display**: taken back through `Display.asciiText`, it parses to the same tree as the ASCII display;
- **the echo** ("Read as"): the parsed input printed and parsed again gives the same input.

Each check takes the printer as an argument, so the tests run them on deliberately broken printers (dropped
parentheses, `-(2)` folded into `-2`) and show they are caught. Untrusted tool code (ADR 0070 §2): a failure only
changes what is shown (the exact form, with an internal-check line), never a verdict.
-/

namespace Risch.Tool.RoundTrip

open Risch.Build

/-- **The exact form:** printing `e` and reading it back gives `e`. -/
def exactOk (print : Expr → String) (e : Expr) : Bool :=
  match read (print e) with
  | .ok l => l.expr == e
  | .error _ => false

/-- The sample points for the numerical comparisons. -/
def points : List Float := [-2.3, -1.4, -0.65, -0.2, 0.3, 0.75, 1.3, 2.1, 3.7]

/-- Every `log u` read as `log|u|`: the display's real form of the exact form's `log u` (the two differ by imaginary
constants `iπ` only, so their real parts agree wherever both are defined). -/
partial def absLogs : Src → Src
  | .app "log" a | .app "ln" a => .app "log" (.app "abs" (absLogs a))
  | .app f a => .app f (absLogs a)
  | .add a b => .add (absLogs a) (absLogs b)
  | .sub a b => .sub (absLogs a) (absLogs b)
  | .mul a b => .mul (absLogs a) (absLogs b)
  | .div a b => .div (absLogs a) (absLogs b)
  | .pow a b => .pow (absLogs a) (absLogs b)
  | .neg a => .neg (absLogs a)
  | .paren a => .paren (absLogs a)
  | .call f a => .call f (absLogs a)
  | s => s

/-- **A display against its exact form:** equal (to `1e-9` relative) at every sample point where both are defined and
finite, at least three of them, with the exact form's `log u` read as `log|u|` (the display's real form) on both. -/
def displayOk (display exact : String) (v : String := "x") (pts : List Float := points) : Bool := Id.run do
  let some d := (parse (DispCheck.prep display)).toOption.map absLogs | return false
  let some x := (parse (DispCheck.prep exact)).toOption.map absLogs | return false
  let mut good := 0
  for t in pts do
    match DispCheck.evalSrc v d t, DispCheck.evalSrc v x t with
    | some a, some b =>
      if a.isFinite && b.isFinite then
        if (a - b).abs > 1e-9 * (1 + b.abs) then return false
        good := good + 1
    | _, _ => pure ()
  return good ≥ 3

/-- A parsed text without its grouping parentheses (the tree, not the spelling: `(sqrt(x))^7` and `sqrt(x)^7` are one
tree). -/
partial def noParen : Src → Src
  | .paren a => noParen a
  | .add a b => .add (noParen a) (noParen b)
  | .sub a b => .sub (noParen a) (noParen b)
  | .mul a b => .mul (noParen a) (noParen b)
  | .div a b => .div (noParen a) (noParen b)
  | .pow a b => .pow (noParen a) (noParen b)
  | .neg a => .neg (noParen a)
  | .app f a => .app f (noParen a)
  | .call f a => .call f (noParen a)
  | e => e

/-- **The Unicode display** reads back to the same tree as its ASCII form (grouping parentheses aside: a power of a
root is printed `(√x)⁷`, which reads back as `(sqrt(x))^7`). -/
def unicodeOk (display : String) : Bool :=
  match parse (DispCheck.prep (Display.asciiText (Display.uniMath display))), parse (DispCheck.prep display) with
  | .ok a, .ok b => srcText (noParen a) == srcText (noParen b)
  | _, _ => false

/-- **The echo:** the parsed input printed by `srcText` and parsed again is the same input. -/
def echoOk (input : String) : Bool :=
  match parse input with
  | .ok s =>
    match parse (srcText s) with
    | .ok s' => srcText s' == srcText s
    | .error _ => false
  | .error _ => true

end Risch.Tool.RoundTrip
