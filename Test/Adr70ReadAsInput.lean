import Tool.Repl

/-!
# ADR 0070: input accepts what "Read as" prints; `∛` and `∜` (the lead, 2026-12-20 and 2026-12-21): part 1, `r, where F`

- **`r, where F`**: the "Read as" line prints a typed curve as `r, where F`; typed back (ASCII or the line's Unicode,
  verbatim) it answers as `r where F` (`C7a.whereParts?`, the one splitter every reader uses). A `where` input that the
  curve reader cannot take gets its reason in the input's terms, not "unexpected character '='".
- **`∛u` is the real cube root** (`∛(−8) = −2`, as in calculus), lowered as `u·(u²)^(−1/3)` (`Syntax.cbrtE`), exact for
  every real `u ≠ 0`; `u^(1/3)` keeps its principal reading `exp((1/3)·log u)`. "Read as" shows `∛` and says it is the
  real cube root (`cbrtClause`). ASCII: `cbrt(u)`.
- **`∜u` is the fourth root for radicands ≥ 0**: the same reading as `u^(1/4)` (obligation `u > 0`); a negative
  constant radicand is refused.
-/

open Risch.Tool Risch.Build

-- Split in three (the lead, 2026-12-23: the whole file took 180–300 s alone and hit a 600 s cap under load):
-- Adr70ReadAsInput (`r, where F`), Adr70ReadAsInput2 (`∛`, `∜`), Adr70ReadAsInput3 (printed forms as input).
namespace Risch.Tool.TestReadAsInput

def r (s : String) : Outcome := run s
def lowered (s : String) : Option Expr :=
  match analyze s (userInput := true) with
  | .ok inp => some inp.lowered.expr
  | .error _ => none
def folded (s : String) : Option String := (parseD s).toOption.map fun p => srcText p.1

/-! ## `r, where F` -/

-- the splitter: one comma (and spaces) before " where " is dropped, and only one
#guard C7a.whereParts? "a, where b" == some ("a", "b")
#guard C7a.whereParts? "a ,  where b" == some ("a", "b")
#guard C7a.whereParts? "a where b" == some ("a", "b")
#guard C7a.whereParts? "a,, where b" == some ("a,", "b")
#guard C7a.whereParts? "a where b where c" == none
#guard C7a.whereParts? "a" == none

-- the lead's input, with and without the comma, and the "Read as" line pasted verbatim (Unicode)
def abelian : List String :=
  ["1/(3*y^2 + 1) where y^3 + y = x^3 + 1", "1/(3y^2 + 1), where y^3 + y = x^3 + 1",
   "1/(3y² + 1), where y³ + y = x³ + 1"]
#guard abelian.all fun s => (r s).verdict == "notElementary" && (r s).route == "runC7a"
#guard (abelian.map fun s => (r s).readAs) ==
  [some "1/(3*y^2 + 1) where y^3 + y = x^3 + 1", some "1/(3y^2 + 1), where y^3 + y = x^3 + 1",
   some "1/(3y² + 1), where y³ + y = x³ + 1"]
-- the round trip: the "Read as" text (`r, where F`, as the JSON's "read_as" and the line print it), typed back, reads
-- as itself and answers the same
def readAsText (s : String) : String := (((r s).toResult "cli").read_as).getD ""
#guard abelian.all fun s => readAsText (readAsText s) == readAsText s &&
  (r (readAsText s)).verdict == (r s).verdict && (readAsText s).contains ','
-- an integral: `y/x` on y² = x³ − x, with the comma
#guard (r "y/x, where y^2 = x^3 - x").verdict == (r "y/x where y^2 = x^3 - x").verdict
-- negative controls: a second comma is not dropped; a root in r, a non-polynomial curve: reasons in the input's terms
#guard (r "y/x,, where y^2 = x^3 - x").kind == "refused" &&
  (r "y/x,, where y^2 = x^3 - x").plainReason == some "I could not read y/x, (the part before \"where\")."
#guard (r "sqrt(x)*y where y^2 = x^3 - x").kind == "refused" &&
  ((r "sqrt(x)*y where y^2 = x^3 - x").plainReason.getD "").startsWith "In r where F = 0, r must be built"
#guard (r "y/x where y^2 = exp(x)").plainReason == some "The curve after \"where\" must be a polynomial equation in x and y."

end Risch.Tool.TestReadAsInput
