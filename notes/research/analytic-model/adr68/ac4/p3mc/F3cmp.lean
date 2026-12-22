import Risch.Analytic.Coverage4c
import Risch.Analytic.Coverage4d
import Risch.Analytic.SepWitProd
open Risch Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.Analytic.A8 Risch.Analytic.AC1 Risch.C7a Risch.Sturm Risch.Interval Risch.G0 Risch.GCRoute
def tag {inp : AlgInput} : AlgResult2 inp → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .refused _ => "refused"
def e13 : Expr :=
  .mul (.mul (.zpow .x 6) (.exp (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3)))))))
    (.inv (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3))))
def eFone : Expr := .exp (.mul (.rat (-1 / 2)) (.log (.add (.zpow .x 3) (.neg .x))))
def cmpRun (e : Expr) : Option (String × String) := do
  let p ← toXY e
  let inp ← inpOf3 p
  pure (tag (runC7a inp), tag (Risch.GC.C6c7.integrateMC inp))
#eval cmpRun e13
#eval cmpRun eFone
