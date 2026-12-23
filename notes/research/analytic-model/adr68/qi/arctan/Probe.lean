import Tool.QIRoute
open Risch Risch.Tool Risch.Printed Risch.Analytic.QI Risch.M2I Risch.Tool.RealForm Risch.Tool.QIRoute
/-- arctan b, lowered by hand as the proposed QI-D2 case: (ι/2)·(log(1 − ι·b) − log(1 + ι·b)). -/
def atanK (b : ExprK KI) : ExprK KI :=
  .mul (.cst (ιI / 2)) (.add (.log (.add (.cst 1) (.neg (.mul (.cst ιI) b)))) (.neg (.log (.add (.cst 1) (.mul (.cst ιI) b)))))
def show1 (name : String) (k : ExprK KI) : IO Unit := do
  let r := match runOn PE k with
    | .refused (.report r) => s!"refused: {reportText r}"
    | .refused _ => "refused (other)"
    | .ran _ _ _ _ .notElementary => "notElementary"
    | .ran _ _ o _ (.integral c _) =>
      match ofTower conjKI o.T c.v c.logs c.roots with
      | .ok d => s!"integral; display: {ToDExpr.toText "x" d.main}"
      | .error e => s!"integral; ofTower refuses: {reprStr e}; gens {genNames "x" _ o.T}; proved {provedText "x" o.T c}"
    | _ => "other"
  IO.println s!"{name}: {r}"
def X : ExprK KI := .x
#eval show1 "arctan x" (atanK X)
#eval show1 "x*arctan x" (.mul X (atanK X))
#eval show1 "e^x*arctan(e^x)... e^{3x}arctan(e^x)" (.mul (.exp (.mul (.cst 3) X)) (atanK (.exp X)))
#eval show1 "arctan(x)/(1+x^2)" (.mul (atanK X) (.inv (.add (.cst 1) (.mul X X))))
#eval show1 "sin(4 arctan x)" (sinQ ιI (.mul (.cst 4) (atanK X)))
#eval show1 "cos(arctan x)" (cosQ ιI (atanK X))
#eval show1 "arctan 1" (atanK (.cst 1))
#eval show1 "arctan 0 * x" (.mul X (atanK (.cst 0)))
#eval show1 "(arctan x - x arctan x)/(1-x+x^2-x^3)" (.mul (.add (atanK X) (.neg (.mul X (atanK X)))) (.inv (.add (.add (.cst 1) (.neg X)) (.add (.mul X X) (.neg (.mul X (.mul X X)))))))
#eval show1 "arctan(x)^2/(1+x^2)" (.mul (.mul (atanK X) (atanK X)) (.inv (.add (.cst 1) (.mul X X))))
def lg2 : ExprK KI := .log (.add (.cst 1) (.mul X X))
def bk (name : String) (k : ExprK KI) : IO Unit := do
  let r := match buildK k with
    | .rep rc => match repOfK k rc with | .ok _ => "rep ok" | .error _ => "rep error"
    | .report rw => s!"report: {reportText rw.rep}"
    | .failed _ => "failed"
  IO.println s!"build {name}: {r}"
#eval bk "log(1+x^2) + arctan x" (.add lg2 (atanK X))
#eval bk "log(1+x^2)*arctan x" (.mul lg2 (atanK X))
#eval bk "arctan x + log(1+x^2)" (.add (atanK X) lg2)
#eval show1 "exp(arctan x)" (.exp (atanK X))
#eval show1 "sin(arctan x)" (sinQ ιI (atanK X))
#eval show1 "exp(2*arctan x)" (.exp (.mul (.cst 2) (atanK X)))
#eval show1 "cos(2*arctan x)" (cosQ ιI (.mul (.cst 2) (atanK X)))
#eval show1 "arctan(x+1)" (atanK (.add X (.cst 1)))
