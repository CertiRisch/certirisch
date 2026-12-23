import Tool.Repl

/-!
# ADR 0070: input accepts what "Read as" prints; `∛` and `∜` (the lead, 2026-12-20 and 2026-12-21)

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

/-! ## `∛`: the real cube root -/

-- the lowering: `u·exp((−1/3)·log(u²))`, never the principal `exp((1/3)·log u)` of `u^(1/3)`
#guard lowered "∛x" == some (cbrtE .x)
#guard lowered "cbrt(x)" == some (cbrtE .x)
#guard lowered "x^(1/3)" == some (.exp (.mul (.rat (1 / 3)) (.log .x)))
#guard lowered "∛x" != lowered "x^(1/3)"
#guard lowered "∛(x+1)" == some (cbrtE (.add .x (.rat 1)))
-- its obligation is `u² > 0` (u ≠ 0), not `u > 0`
#guard (match analyze "∛x" (userInput := true) with
  | .ok inp => inp.lowered.obligations == [.zpow .x 2] | .error _ => false)
-- numerically: the real cube root on both sides of 0 (the display check's evaluator)
#guard (match (parseD "∛x").toOption with
  | some (s, _) => (DispCheck.evalSrc "x" s (-8)).any (fun y => (y + 2).abs < 1e-9) &&
                   (DispCheck.evalSrc "x" s 27).any (fun y => (y - 3).abs < 1e-9)
  | none => false)
-- constants: exact real cube roots fold (`∛(−8) = −2`); an inexact one is refused in the input's terms
#guard folded "∛(-8)" == some "(-2)"
#guard folded "∛(1/27)" == some "(1/3)"
#guard folded "∛(-8)*x" == some "(-2)*x"
#guard (r "∛(-8)*x").verdict == "integral"
#guard (r "∛2*x").kind == "unsupported"
-- "Read as": `∛` (stored as `cbrt`), with the clause; `^(1/3)` has neither
#guard (r "∛x").readAs == some "cbrt(x)" && (r "∛x").readNotes.contains cbrtClause
#guard (r "cbrt(x)").readNotes.contains cbrtClause
#guard !(r "x^(1/3)").readNotes.contains cbrtClause && (r "x^(1/3)").readAs == some "x^(1/3)"
#guard Display.uniMath "cbrt(x)" == "∛x" && Display.uniMath "cbrt(x + 1)/x" == "∛(x + 1)/x"
#guard Display.asciiText "∛x" == "cbrt(x)" && Display.asciiText "∛(x + 1)" == "cbrt(x + 1)"
-- a name ending in "cbrt" is not the root sign
#guard Display.uniMath "acbrt(x)" == "acbrt(x)"
-- answered (the routed answer passed the display check against the real cube root), and the same verdict as the
-- principal form where the radicand is positive
#guard (r "∛x").verdict == "integral" && (r "∛(x+1)/x").verdict == "integral"
-- a refusal names the cube root as typed, never its internal factor `(u²)^(−1/3)` (§28.9's rule)
def mentions (s t : String) : Bool := (((r s).plainReason.getD "").splitOn t).length ≥ 2
#guard mentions "sqrt(x + ∛x)" "∛x" && !mentions "sqrt(x + ∛x)" "^(−1/3)"
#guard mentions "exp(x)*∛(x^3+1)" "∛(x³ + 1), a cube root" && !mentions "exp(x)*∛(x^3+1)" "^(−1/3)"
-- control: a principal fractional power is still named as typed, as before
#guard mentions "exp(x)*(x^3+1)^(1/3)" "(x³ + 1)^(1/3), a fractional power"
-- the REPL reads it the same way
#guard (Repl.evalHere "∛x").verdict == "integral" && (Repl.evalHere "∛x").read_clauses.contains cbrtClause

/-! ## `∜`: radicands ≥ 0 -/

#guard lowered "∜(x^2+1)" == lowered "(x^2+1)^(1/4)"
#guard lowered "∜x" == some (.exp (.mul (.rat (1 / 4)) (.log .x)))
#guard (r "∜(x^2+1)").verdict == (r "(x^2+1)^(1/4)").verdict
#guard (r "∜(x^2+1)").readAs == some "∜(x^2 + 1)"
#guard Display.uniMath "∜(x)" == "∜x" && Display.asciiText "∜(x² + 1)" == "(x^2 + 1)^(1/4)"
#guard folded "∜16" == some "2"
-- negative control: a negative constant radicand is refused
#guard (r "∜(-16)").kind == "unsupported"
#guard (Repl.evalHere "∜(x^2+1)").verdict == (Repl.evalHere "(x^2+1)^(1/4)").verdict

/-! ## Forms answers print, refused as input with a plain reason, never a parse error (the lead, 2026-12-21) -/

def plain (s : String) : String := (r s).plainReason.getD ""
def refusedPlainly (s : String) : Bool := (r s).kind == "unsupported" && !(plain s).startsWith "I could not read"
-- arctan and atan are read since ADR 0076 §13 (answered through the ℚ(i) route); tan⁻¹ too, read as arctan (the lead,
-- 2026-12-22; ADR 0070 §28.29; rule 14: tan⁻¹(x), tan^-1(x), tan^(-1) x were refused, now integral)
#guard ["arctan(x)", "atan(x)", "tan⁻¹(x)", "tan^-1(x)", "tan^(-1) x", "tan^(-1)(x)"].all fun s =>
  (r s).verdict == "integral"
#guard ["sin⁻¹(x)", "cos⁻¹(x)", "sinh⁻¹(x)", "|x|", "abs(x)",
  "pi*x", "π*x", "⌊x⌋", "floor(x)", "x*⌊x⌋"].all refusedPlainly
-- "Read as" prints arctan for every spelling, so the reading is unambiguous (rule 14: it printed tan⁻¹(x) and atan(x))
#guard ["arctan(x)", "atan(x)", "tan⁻¹(x)", "tan^-1(x)", "tan^(-1) x", "tan^(-1)(x)"].all fun s =>
  (r s).readAs == some "arctan(x)"
-- the other inverses are still read under their written name, and refused by it until arcsin/arccos are input
#guard (r "sin⁻¹(x)").readAs == some "sin⁻¹(x)"
#guard plain "sin⁻¹(x)" == Explain.notYetInput "sin⁻¹" && (plain "sin⁻¹(x)").startsWith "sin⁻¹ (the inverse of sin)"
-- reciprocal powers of trig functions read back as 1/…, never as (…)⁻¹, which reads like the inverse (the lead,
-- 2026-12-22); the run is unchanged: the same answer as before
#guard (r "(tan(x))^(-1)").readAs == some "1/tan(x)"
#guard (r "tan(x)^-1").readAs == some "1/tan(x)"
#guard (r "tan(x)⁻¹").readAs == some "1/tan(x)"
#guard (r "sin(x)^(-2)").readAs == some "1/sin(x)^2"
#guard (r "cos(2*x)^-3").readAs == some "1/cos(2*x)^3"
#guard (r "(tan(x))^(-1)").display == (r "1/tan(x)").display && (r "(tan(x))^(-1)").verdict == "integral"
#guard (r "(tan(x))^(-1)").integrand == some "1/tan(x)"
-- controls: a positive power, a non-trig base and a hyperbolic one keep their form
#guard (r "tan(x)^2").readAs == some "tan(x)^2"
#guard (r "x^(-1)").readAs == some "x^(-1)"
#guard (r "(log(x))^(-1)").readAs == some "(log(x))^(-1)"
#guard plain "⌊x⌋" == Explain.notYetInput "floor" && plain "floor(x)" == Explain.notYetInput "floor"
#guard Display.asciiText "tan⁻¹(x)" == "tan^(-1)(x)"
-- negative controls: only a trigonometric or hyperbolic name takes `⁻¹`, and only `^-1`: these stay parse errors
#guard (r "exp^-1(x)").kind == "parseError" && (r "tan^-2(x)").kind == "parseError"

/-! ## One "Not answered." (the lead, 2026-12-21) and the LaTeX hint for `\sqrt[3]` -/

-- the C7a curve refusals no longer repeat the headline's "Not answered."
#guard !(plain "(x^2)^(1/2)").startsWith "Not answered" && !(plain "y/x where y^2 = x^2").startsWith "Not answered"
#guard (plain "y/x where y^2 = x^2").startsWith "y² = x² factors"
-- `\sqrt[3]{a}` is suggested as the real cube root; other indices as the power
#guard Latex.toPlain "\\sqrt[3]{x+1}" == some "∛(x+1)"
#guard Latex.toPlain "\\sqrt[4]{x}" == some "x^(1/4)"

end Risch.Tool.TestReadAsInput
