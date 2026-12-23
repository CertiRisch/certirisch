import Tool.Repl

/-!
# ADR 0070: input accepts what "Read as" prints; `∛` and `∜` (the lead, 2026-12-20 and 2026-12-21): part 2, `∛` and `∜`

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
namespace Risch.Tool.TestReadAsInput2

def r (s : String) : Outcome := run s
def lowered (s : String) : Option Expr :=
  match analyze s (userInput := true) with
  | .ok inp => some inp.lowered.expr
  | .error _ => none
def folded (s : String) : Option String := (parseD s).toOption.map fun p => srcText p.1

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

end Risch.Tool.TestReadAsInput2
