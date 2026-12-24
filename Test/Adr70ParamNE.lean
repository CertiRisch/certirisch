import Tool.Run

/-!
# Parametric `notElementary` answers carry their qualifier (the lead's plan, 2026-12-19, part (1))

A `notElementary` answer about symbolic constants never reads as an unqualified "is not an elementary function": the
headline is "For symbolic n, ∫ … dx is not an elementary function.", the JSON has `headline.qualifier = "symbolic"`,
and the note says what "symbolic" means. **Negative control** (rule 9): a `notElementary` answer with no constants
(`exp(x^2)`) keeps the plain headline and has no qualifier.
-/

open Risch.Tool

namespace Risch.Tool.TestParamNE

def res (s : String) : Result := (run s).toResult
def txt (s : String) : String := (res s).toText .unicode
def has (t w : String) : Bool := (t.splitOn w).length > 1

def u5NE : List String := ["x^n*exp(x)", "x^n*exp(b*x)", "exp(a*x^2)", "exp(a*x)/x", "log(x)/(x+a)"]

#guard u5NE.all fun s => (res s).verdict == "notElementary"
-- ADR 0077 B2 (rule 14; the lead's text 6, 2026-12-23): "For a generic n, ∫ … dx cannot be written as an elementary
-- formula.", then the proof line with the theorem's reading of n, then "Other values can differ: …"; was "For symbolic
-- n, ∫ … dx is not an elementary function." and "Proved in Lean for n treated as a symbol (…); particular values can
-- differ."
#guard u5NE.all fun s => (res s).headline.qualifier == some "generic"
#guard u5NE.all fun s => (txt s).startsWith "Read as" && has (txt s) "\n\nFor a generic "
#guard has (txt "x^n*exp(x)") "For a generic n, ∫ x^n·exp(x) dx cannot be written as an elementary formula."
#guard has (txt "x^n*exp(b*x)") "For a generic n and b, ∫"
-- the proof line (the text wraps it, so its parts are checked separately)
#guard has (txt "x^n*exp(x)") "Proved in Lean, not a failed search, for n treated as a symbol"
#guard has (txt "x^n*exp(x)") "Other values can differ: at n = 0, exp(x)"
-- control: no constants, no qualifier, the plain headline
#guard (res "exp(x^2)").headline.qualifier == none
#guard has (txt "exp(x^2)") "\n∫ exp(x²) dx cannot be written as an elementary formula." && !has (txt "exp(x^2)") "For a generic"

end Risch.Tool.TestParamNE
