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
#guard u5NE.all fun s => (res s).headline.qualifier == some "symbolic"
#guard u5NE.all fun s => (txt s).startsWith "Read as" && has (txt s) "\n\nFor symbolic "
#guard has (txt "x^n*exp(x)") "For symbolic n, ∫ x^n·exp(x) dx is not an elementary function."
#guard has (txt "x^n*exp(b*x)") "For symbolic n and b, ∫"
-- the note (the text wraps it, so its two halves are checked separately)
#guard has (txt "x^n*exp(x)") "Proved in Lean for n treated as a symbol (no polynomial relation over ℚ, such as n = π);"
#guard has (txt "x^n*exp(x)") "particular values can differ."
-- control: no constants, no qualifier, the plain headline
#guard (res "exp(x^2)").headline.qualifier == none
#guard has (txt "exp(x^2)") "\n∫ exp(x²) dx is not an elementary function." && !has (txt "exp(x^2)") "For symbolic"

end Risch.Tool.TestParamNE
