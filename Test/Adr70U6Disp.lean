import Tool.Run

/-!
# ADR 0070 U6 (§14.9 item 2, §14.10): routed radical answers in textbook form

The textbook benchmark's radical row, all 14 in textbook form (`Tool/RadDisplay.lean`, rules RD1–RD6), plus completing
the square (RD4b) and G0K's real form over `ℚ(√d)`. Each display passed DispCheck and the round trip in the run (it
is shown only then). **Control:** the plain substitution of §14.8 (`Routed.render`) is what the run printed before;
the first input's old form is pinned as different from the new one, so the test is not passing on the fallback.
-/

open Risch.Tool

namespace Risch.Tool.TestU6Disp

def disp (s : String) : String := (run s).display.getD "-"

#guard disp "sqrt(1-x^2)" == "(1/2)*x*sqrt(1 - x^2) + (1/2)*arcsin(x)"
#guard disp "1/sqrt(x^2+1)" == "log|x + sqrt(x^2 + 1)|"
#guard disp "x*sqrt(x+1)" == "(2/5)*sqrt(x + 1)^5 - (2/3)*sqrt(x + 1)^3"
#guard disp "1/sqrt(1-x^2)" == "arcsin(x)"
#guard disp "x/sqrt(x^2+1)" == "sqrt(x^2 + 1)"
#guard disp "sqrt(x)/sqrt(1-x)" == "-sqrt(x)*sqrt(1 - x) + arcsin(sqrt(x))"
#guard disp "1/(x*sqrt(x^2-1))" == "arctan(sqrt(x^2 - 1))"
#guard disp "sqrt(x^2+1)" == "(1/2)*x*sqrt(x^2 + 1) + (1/2)*log|x + sqrt(x^2 + 1)|"
#guard disp "1/sqrt(x^2-1)" == "log|x + sqrt(x^2 - 1)|"
#guard disp "x*sqrt(1-x^2)" == "-(1/3)*sqrt(1 - x^2)^3"
#guard disp "1/(x^2*sqrt(1+x^2))" == "-sqrt(x^2 + 1)/x"
#guard disp "sqrt(x)/(1+x)" == "2*sqrt(x) - 2*arctan(sqrt(x))"
#guard disp "x^2/sqrt(1-x^2)" == "-(1/2)*x*sqrt(1 - x^2) + (1/2)*arcsin(x)"
#guard disp "1/(1+sqrt(x))" == "2*sqrt(x) - 2*log(1 + sqrt(x))"
-- RD4b: completing the square (the Euler substitution through (1, 2) gives an arctangent shifted by a constant)
#guard disp "1/sqrt(7-3*x^2)" == "(1/sqrt(3))*arcsin(3*x/sqrt(21))"
-- G0K over ℚ(√3) (RD2 with the √d-conjugate) and its status
#guard disp "1/sqrt(3*x^2+7)" == "(1/sqrt(3))*log|sqrt(3*x^2 + 7) + sqrt(3)*x|"
-- (rule 14, ADR 0078: the one checker's reading first, the route's under `also`; was the route's first)
#guard (let o := run "1/sqrt(3*x^2+7)"
  o.main.map (·.thm) == some rAtoms.thm && o.also.any (·.thm == "Risch.Analytic.AC2.g0k_germ6"))
-- nowhere real: answered by the route, not shown
#guard (run "sqrt(-4*x^2 - 9)").verdict == "notAnswered"
-- the Hyp family (§14.11): stage 2a, HypK over ℚ(√2) (one log term after combining), a notElementary answer
#guard disp "x^2/sqrt(x^3+1)" == "(2/3)*sqrt(x^3 + 1)"
-- (ADR 0078's final claim, rule 14: the one checker's reading first, the route's under `also`)
#guard (run "x^2/sqrt(x^3+1)").also.any (·.thm == "Risch.Analytic.A5b.hyp_germ6_base")
#guard ((disp "x*sqrt(2*x^4 + 3)").splitOn "log").length == 2
-- (rule 14, ADR 0078: as above)
#guard (let o := run "x*sqrt(2*x^4 + 3)"
  o.main.map (·.thm) == some rAtoms.thm && o.also.any (·.thm == "Risch.Analytic.A5b.hypK_germ6_base"))
#guard (run "1/sqrt(x^3 + 1)").verdict == "notElementary"
-- control: the textbook form is not the plain substitution
#guard disp "sqrt(1-x^2)" != "-arctan(-1/x + sqrt(1 - x^2)/x)"
#guard ((disp "sqrt(1-x^2)").splitOn "1/x").length == 1

end Risch.Tool.TestU6Disp
