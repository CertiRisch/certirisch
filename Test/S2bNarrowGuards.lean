import Risch.S2b.IntegrateE

/-!
# ADR 0051 S2b-P: the scope predicates' guards (narrow import, for the mutation harness)

The sanity guards of `expArgHasLog`, `expArgHasXFreeExp` (the first narrowing, signed off
2026-12-07) and `xFreeExpArgHasExp` (the second, signed off 2026-12-07), importing only
`Risch.S2b.IntegrateE` so that `scripts/mutate_common.py` can mutate that library file (rule 10).
`Test/S2bP.lean` keeps the same guards beside the builder runs.
-/

namespace Risch.S2b.TestsNarrow

open Risch Risch.FF Risch.TB Risch.M2I Risch.S2b

abbrev E := ExprK (FQ 0)
def X : E := .x
def q (r : ℚ) : E := .cst (r : FQ 0)
def e0 : E := .exp (q 1)
def ee : E := .mul e0 e0
/-- C′ (known debt 27's in-scope trigger). -/
def eC : E := .mul (.mul (.mul (.mul (.exp (.mul (q 2) e0)) (.exp (.add X e0)))
  (.exp (.add (.add X e0) ee))) (.exp (.mul ee (q (1/2))))) (.exp e0)

-- `expArgHasLog`: a log anywhere inside an exp's argument
#guard expArgHasLog (.exp (.mul X (.log X))) == true
#guard expArgHasLog (.exp (.mul (q 2) (.log (q 2)))) == true
#guard expArgHasLog (.mul (.log X) (.exp X)) == false
#guard expArgHasLog e0 == false

-- `expArgHasXFreeExp`: an x-free exp inside an x-dependent exp's argument
#guard expArgHasXFreeExp eC == true
#guard expArgHasXFreeExp (.exp (.mul X e0)) == true
#guard expArgHasXFreeExp (.mul (.exp (.add X (q (1/2)))) (.exp (q (1/3)))) == false
#guard expArgHasXFreeExp (.mul (.exp X) e0) == false
#guard expArgHasXFreeExp e0 == false
#guard expArgHasXFreeExp (.exp (.add X (.exp X))) == false
#guard expArgHasXFreeExp (.exp (.mul e0 (q 2))) == false

-- `xFreeExpArgHasExp`: an exp inside an x-free exp's argument
#guard xFreeExpArgHasExp (.exp e0) == true
#guard xFreeExpArgHasExp (.exp (.mul ee (q (1/2)))) == true
#guard xFreeExpArgHasExp (.exp (q (1/2))) == false
#guard xFreeExpArgHasExp (.mul e0 (.exp X)) == false
#guard xFreeExpArgHasExp (.exp (.add X e0)) == false
#guard xFreeExpArgHasExp (.mul (.log (q 2)) (.exp (.mul X X))) == false

end Risch.S2b.TestsNarrow
