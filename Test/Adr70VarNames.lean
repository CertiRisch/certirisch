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
#guard shows "y*log(x*y) dy" "∫ y·log(x·y) dy = (1/2)·y²·log(x·y) − (1/4)·y² + C"
-- the routed and C7a answers in t are printed (they were proved but not printed: the same exact form in x)
#guard shows "sqrt(1 - t^2) dt" "∫ √(1 − t²) dt = (1/2)·t·√(1 − t²) + (1/2)·arcsin(t) + C"
#guard shows "t^2/(t^3+1)^(2/3) dt" "∫ t²/(t³ + 1)^(2/3) dt = (t³ + 1)^(1/3) + C"
-- no internal form leaks into a display: no inv(…), no log(x) where the variable is t
#guard ["t^a dt", "y^x dy", "exp(a*t) dt", "exp(x*y) dy", "1/(y^2 + x^2) dy", "y*log(x*y) dy"].all fun s =>
  !(text s).contains "inv(" && !(text s).contains "log(x)"
-- the checked form (--details, JSON) is in the user's variable too
#guard (((run "t^a dt").toResult "cli").antiderivative.bind (·.checked_form)).map (·.contains "log(t)") == some true
-- controls: the same answers in x are unchanged; a non-parametric answer in t is unchanged
#guard shows "x^a" "∫ x^a dx = x^(a + 1)/(a + 1) + C"
#guard shows "sqrt(1 - x^2)" "∫ √(1 − x²) dx = (1/2)·x·√(1 − x²) + (1/2)·arcsin(x) + C"
#guard shows "t*exp(t) dt" "∫ t·exp(t) dt = (t − 1)·exp(t) + C"

end Risch.Tool.TestVarNames
