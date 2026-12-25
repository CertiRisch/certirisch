import Tool.Run

/-!
# ADR 0070: answers in a variable other than `x` (the lead, 2026-12-20; Preview.1's bug)

Preview.1 showed `∫ t^a dt = inv(a + 1)·exp((a + 1)·log(x)) + C` under "checked numerically". The parametric run's exact
form was printed in the internal variable `x`; the round trip (display against exact form) then failed for every other
variable, and the fallback showed the exact form unchecked. With a parameter named `x` (`∫ y^x dy`), the parameter and
the variable became indistinguishable. Now the exact forms (parametric, routed, C7a) are printed in the user's
variable, and a parametric fallback is shown only if it passes the numerical check itself, else proved, not printed.

Each expected answer below was checked by differentiating it by hand.
-/

open Risch.Tool

namespace Risch.Tool.TestVarNames

def text (s : String) : String := ((run s).toResult "cli").toText
def anti (s : String) : Option String := ((run s).toResult "cli").antiderivative.map (·.text)
def shows (s line : String) : Bool := (text s).contains line

-- parametric answers (runE) in t and y, a parameter named x included
#guard shows "t^a dt" "∫ t^a dt = t^(a + 1)/(a + 1) + C"
#guard shows "y^x dy" "∫ y^x dy = y^(x + 1)/(x + 1) + C"
#guard shows "exp(a*t) dt" "∫ exp(a·t) dt = exp(a·t)/a + C"
#guard shows "exp(x*y) dy" "∫ exp(x·y) dy = exp(x·y)/x + C"
#guard shows "1/(y^2 + x^2) dy" "∫ 1/(y² + x²) dy = arctan(y/x)/x + C"
-- (rule 14, 2026-12-24: the one display rule writes a factor after a bracketed fraction without ·; was "(1/3)·t³" style)
#guard shows "y*log(x*y) dy" "∫ y·log(x·y) dy = (1/2)y²·log(x·y) − (1/4)y² + C"
-- the routed and C7a answers in t are printed (they were proved but not printed: the same exact form in x)
#guard shows "sqrt(1 - t^2) dt" "∫ √(1 − t²) dt = (1/2)t·√(1 − t²) + (1/2)·arcsin(t) + C"
#guard shows "t^2/(t^3+1)^(2/3) dt" "∫ t²/(t³ + 1)^(2/3) dt = (t³ + 1)^(1/3) + C"
-- no internal form leaks into a display: no inv(…), no log(x) where the variable is t
#guard ["t^a dt", "y^x dy", "exp(a*t) dt", "exp(x*y) dy", "1/(y^2 + x^2) dy", "y*log(x*y) dy"].all fun s =>
  !(text s).contains "inv(" && !(text s).contains "log(x)"
-- the checked form (--details, JSON) is in the user's variable too
#guard (((run "t^a dt").toResult "cli").antiderivative.bind (·.checked_form)).map (·.contains "log(t)") == some true
-- controls: the same answers in x are unchanged; a non-parametric answer in t is unchanged
#guard shows "x^a" "∫ x^a dx = x^(a + 1)/(a + 1) + C"
#guard shows "sqrt(1 - x^2)" "∫ √(1 − x²) dx = (1/2)x·√(1 − x²) + (1/2)·arcsin(x) + C"
#guard shows "t*exp(t) dt" "∫ t·exp(t) dt = (t − 1)·exp(t) + C"

-- the symbol guard (a safety net on every route): words of a printed field not in the input nor a function name
#guard asciiWords "(1/2)·cos(5x) + log|t − 1|" == ["cos", "x", "log", "t"]
#guard strangers "t^a dt" "inv(a + 1)·exp((a + 1)·log(x))" "t" == ["x"]
#guard strangers "t^a dt" "t^(a + 1)/(a + 1)" "t" == []
#guard strangers "1/(y^2 + x^2) dy" "arctan(y/x)/x" "y" == []
#guard strangers "1/(t^3 - 2) dt" "Σ_{108α³ − 1 = 0} α·log(t − 6α)" "t" == []
-- an answer in the wrong variable becomes proved, not printed; a right one is unchanged
def wrongVar : Outcome :=
  { input := "t^a dt", verdict := "integral", var := "t", display := some "inv(a + 1)·exp((a + 1)·log(x))",
    answer := some "inv(a + 1)*exp((a + 1)*log(x))" }
def rightVar : Outcome :=
  { input := "t^a dt", verdict := "integral", var := "t", display := some "t^(a + 1)/(a + 1)",
    answer := some "t^(a + 1)/(a + 1)" }
#guard (symbolGuard wrongVar).verdict == "unsupported"
#guard (symbolGuard rightVar).verdict == "integral"
-- the variable is always allowed, even when the input does not name it (∫ 5 dx = 5x)
#guard (symbolGuard { rightVar with input := "5", var := "x", display := some "5x", answer := some "5*x" }).verdict
  == "integral"
#guard (symbolGuard { rightVar with input := "5 dt", var := "t", display := some "5x", answer := some "5*x" }).verdict
  == "unsupported"
-- end to end: the run's answers pass the guard (the pins above), and the guard never touches other verdicts
#guard (symbolGuard { input := "exp(x^2)", verdict := "notElementary", display := some "zz" }).verdict == "notElementary"

end Risch.Tool.TestVarNames
