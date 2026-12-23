/-! ## Tests (sanity guards, non-vacuity, honest controls) -/

namespace Risch.Analytic.QI
open Risch.Printed
def X : DExpr := .x
#guard AdmQAt 1 (.sin (.log X))                                            -- sin(log x) at c = 1
#guard !AdmQAt 0 (.sin (.log X))                                           -- … not at 0
#guard AdmQAt (-5/3) (.cos (.log (.add (.mul (.rat 3) X) (.rat 6))))       -- cos(log(3x + 6)) at −5/3
#guard AdmQAt (-1) (.arctan (.add X (.rat 1)))                             -- arctan(x + 1) at −1
#guard !AdmQAt 1 (.arctan (.add X (.rat 1)))                               -- arctan(2) irrational: refused at 1
#guard AdmQAt 1 (.sin (.mul (.zpow X 5) (.log X)))                         -- x⁵·log x at 1
#guard AdmQAt (1/3) (.sin (.exp (.add (.mul (.rat 3) X) (.rat (-1)))))     -- sin(e^{3x−1}) at 1/3
-- out: no anchor makes arctan(eˣ) zero (valAt never gives exp a value 0)
#guard [(-2 : ℚ), -1, 0, 1, 2, 1/3].all fun c => !AdmQAt c (.arctan (.exp X))
-- the reduction at 0 on today's admissible inputs (the full 1,006 in the test file at the build)
#guard [DExpr.sin X, .mul (.exp X) (.sin X), .sin (.sin X), .arctan X].all fun e => !AdmQ e || AdmQAt 0 e
-- valAt at log: log of an argument with value 1 is 0 (a log at value 2 has no rational value)
#guard valAt 1 (.log X) == some 0
#guard valAt 2 (.log X) == none
-- arctan: only value 0 accepted
#guard !AdmQAt 2 (.arctan (.add X (.rat (-1))))
#guard AdmQAt 1 (.arctan (.add X (.rat (-1))))
-- segArgs covers trig, arctan and log arguments
#guard (segArgs (.sin (.log X))).length == 2
#guard (segArgs (.arctan X)).length == 1
#guard (segArgs (.mul (.exp X) (.log X))).length == 1
-- the inverse: no value at a zero (sin(1/x) has no rational value at 0)
#guard !AdmQAt 0 (.sin (.inv X))
#guard AdmQAt 1 (.sin (.inv X))
end Risch.Analytic.QI

namespace Risch.Display
open Risch.Printed Risch.M2I Risch.Analytic.QI
-- checkQ' reads the anchor: the same display and witness with c = 0 or c = −1 for arctan(x + 1)
def dA : DExpr := .add (.mul (.add .x (.rat 1)) (.arctan (.add .x (.rat 1)))) (.mul (.rat (-1/2)) (.log (.add (.rat 1) (.zpow (.add .x (.rat 1)) 2))))
def fA : DExpr := .arctan (.add .x (.rat 1))
def wA (c : ℚ) : CheckQW' := match lowerQ ιI (diffQ ⟨dA, []⟩ fA true) with
  | some k => match buildK k with | .rep rc => ⟨true, rc, c⟩ | _ => ⟨true, ⟨[]⟩, c⟩
  | none => ⟨true, ⟨[]⟩, c⟩
#guard !checkQ' ⟨dA, []⟩ fA (wA 0)
#guard checkQ' ⟨dA, []⟩ fA (wA (-1))
end Risch.Display
