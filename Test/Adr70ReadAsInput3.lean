import Tool.Repl

/-!
# ADR 0070: input accepts what "Read as" prints; `∛` and `∜` (the lead, 2026-12-20 and 2026-12-21): part 3, printed forms as input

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
namespace Risch.Tool.TestReadAsInput3

def r (s : String) : Outcome := run s
def lowered (s : String) : Option Expr :=
  match analyze s (userInput := true) with
  | .ok inp => some inp.lowered.expr
  | .error _ => none
def folded (s : String) : Option String := (parseD s).toOption.map fun p => srcText p.1

/-! ## Forms answers print, refused as input with a plain reason, never a parse error (the lead, 2026-12-21) -/

def plain (s : String) : String := (r s).plainReason.getD ""
def refusedPlainly (s : String) : Bool := (r s).kind == "unsupported" && !(plain s).startsWith "I could not read"
-- arctan and atan are read since ADR 0076 §13 (answered through the ℚ(i) route); tan⁻¹ too, read as arctan (the lead,
-- 2026-12-22; ADR 0070 §28.29; rule 14: tan⁻¹(x), tan^-1(x), tan^(-1) x were refused, now integral)
#guard ["arctan(x)", "atan(x)", "tan⁻¹(x)", "tan^-1(x)", "tan^(-1) x", "tan^(-1)(x)"].all fun s =>
  (r s).verdict == "integral"
-- tanh⁻¹(x) was in this list until arctanh became input (ADR 0076 §16.6, 2026-12-23; rule 14: refused, now integral)
#guard ["sinh⁻¹(x)", "coth⁻¹(x)", "|x|", "abs(x)",
  "pi*x", "π*x", "⌊x⌋", "floor(x)", "x*⌊x⌋"].all refusedPlainly
-- "Read as" prints arctan for every spelling, so the reading is unambiguous (rule 14: it printed tan⁻¹(x) and atan(x))
#guard ["arctan(x)", "atan(x)", "tan⁻¹(x)", "tan^-1(x)", "tan^(-1) x", "tan^(-1)(x)"].all fun s =>
  (r s).readAs == some "arctan(x)"
-- sin⁻¹ and cos⁻¹ are arcsin and arccos (ADR 0076 §16; rule 14: they were refused by name, now integral); the other
-- inverses are still read under their written name, and refused by it
#guard (r "sin⁻¹(x)").readAs == some "arcsin(x)" && (r "cos⁻¹(x)").readAs == some "arccos(x)"
#guard (r "sinh⁻¹(x)").readAs == some "sinh⁻¹(x)"
#guard (r "tanh⁻¹(x)").readAs == some "arctanh(x)" && (r "tanh⁻¹(x)").verdict == "integral"
#guard plain "sinh⁻¹(x)" == Explain.notYetInput "sinh⁻¹" && (plain "sinh⁻¹(x)").startsWith "sinh⁻¹ (the inverse of sinh)"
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

end Risch.Tool.TestReadAsInput3
