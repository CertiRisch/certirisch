import Tool.Run

/-!
# ADR 0070 §28.26: every `where` input gets a plain reason (the lead, 2026-12-22)

A typed curve is `r where F(x, y) = 0` (`C7a.typedOutcome?`). An input with "where" that the curve reader cannot take
is refused there, in the input's terms, never by the usual run's "unexpected character '='" (Preview.2 refused
`exp(1/(3*y^2 + 1)) where y = x` that way).
- **A function in `r`** (exp, log, trig, …): "Functions like exp aren't supported together with "where" yet"
  (`C7a.typedFunction?`); a root in `r` keeps its reason ("name such a root y instead").
- **The shape** (`C7a.whereShapeReason?`): "where" twice, in another case or without a space on each side, nothing
  before it, or a curve with no "=" or with several (`==`, `… and z = 1`).
- **Controls:** a purely algebraic typed input still answers; inputs without "where" are untouched.
-/

open Risch.Tool

namespace Risch.Tool.TestWhereRefusals

def r (s : String) : Outcome := run s
def plain (s : String) : String := (r s).plainReason.getD ""
/-- refused in the typed-curve reader, never by the usual run's parser -/
def typedRefusal (s : String) : Bool :=
  (r s).kind == "refused" && (r s).reason == some "typed curve: not read" && !(plain s).contains "unexpected character"

/-! ## Functions in `r` -/

-- exp and log in `r` are answered on genus-0 curves `yⁿ = a(x)` since §28.27 (`Test/Adr70TypedG0.lean`); before, both
-- were refused here with "Functions like exp (log) aren't supported together with "where" yet"
#guard (r "exp(1/(3*y^2 + 1)) where y = x").verdict == "notElementary"
#guard (r "log(y) where y^2 = x").verdict == "integral"
-- other functions keep the plain reason
#guard typedRefusal "sin(y) where y^3 + y = x"
#guard (plain "sin(y) where y^3 + y = x").startsWith "Functions like sin aren't supported"
#guard (plain "arctan(y) where y^2 = x").startsWith "Functions like arctan aren't supported"
#guard (plain "cos(x)*y where y^2 = x").startsWith "Functions like cos aren't supported"
-- a root in `r` keeps its own reason
#guard (plain "sqrt(x)*y where y^2 = x^3 - x").startsWith "In r where F = 0, r must be built"

/-! ## The shape: no `where` input reaches the usual run -/

#guard typedRefusal "y where y^2 == x"
#guard typedRefusal "y where y^2 = x = 1"
#guard typedRefusal "y where y^2 = x and z = 1"
#guard (plain "y where y^2 == x").startsWith "After \"where\", write one equation"
#guard typedRefusal "y where y^2 = x where y = 2"
#guard (plain "y where y^2 = x where y = 2").startsWith "Write \"where\" once"
#guard typedRefusal "y\twhere y^2 = x"
#guard typedRefusal "y WHERE y^2 = x"
#guard typedRefusal "y Where y^2 = x"
#guard typedRefusal "y where(y^2 = x)"
#guard typedRefusal "y,where y^2 = x"
#guard (plain "y WHERE y^2 = x").startsWith "Write a typed curve as r where F(x, y) = 0"
#guard typedRefusal "where y^2 = x"
#guard (plain "where y^2 = x").startsWith "Nothing before \"where\""
#guard typedRefusal "y where y^2 - x"
#guard (plain "y where y^2 - x").startsWith "After \"where\", write the curve as an equation"

/-! ## Controls -/

-- a purely algebraic typed input still answers (both forms)
#guard (r "1/(3*y^2 + 1) where y^3 + y = x^3 + 1").verdict == "notElementary"
#guard (r "y where y^2 = x").verdict == "integral"
#guard (r "y, where y^2 = x").verdict == "integral"
-- inputs without "where" are untouched
#guard C7a.whereShapeReason? "x*exp(x)" == none
#guard (r "x*exp(x)").verdict == "integral"
#guard C7a.whereShapeReason? "y where y^2 = x" == none
#guard C7a.typedFunction? "1/(3*y^2 + 1)" == none
#guard C7a.typedFunction? "arctan(y)" == some "arctan"

end Risch.Tool.TestWhereRefusals
