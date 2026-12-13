import Risch.GC.R2RefuseSound

/-! ADR 0065 C1: the refusal soundness (`checkConstants_sound`, with `const_iff`/`notConst_iff`: the checker's
"c is not a constant" clause means `c ∉ K` in E's canonical representation) and `Δ ≠ 0` on absolutely irreducible
inputs (finite and at infinity). -/

open Risch.GC Risch.GC.R2 CompPoly

def C2x2 : Curve := ⟨2, [ofList [(0 : ℚ), 0, -2], 0]⟩
def X : PQ := ofList [(0 : ℚ), 1]
def T : PQ := ofList [(0 : ℚ), 1]

-- the certificate for `y² − 2x²` (c = y/x, m = T² − 2) checks (evaluated, not in the kernel) ...
#guard checkConstants C2x2 [0, 1, X] (T ^ 2 - 2)
-- ... and the soundness theorem turns any such check into `¬ AbsIrr` (the check itself is a `#guard`: `checkConstants`
-- does not reduce in the kernel, so the hypothesis is taken as an argument here)
example (h : checkConstants C2x2 [0, 1, X] (T ^ 2 - 2) = true) : ¬ AbsIrr C2x2 :=
  checkConstants_sound C2x2 _ _ h
-- control: the clause for `c = 3` (a constant) fails, matching `notConst_iff`
#guard !notConstClause (F := ℚ) 2 [3, 0] 1
#guard notConstClause (F := ℚ) 2 [0, 1] X

#print axioms checkConstants_sound
#print axioms const_iff
#print axioms notConst_iff
#print axioms discOf_powBasis_ne_zero
#print axioms discOf_atInf_powBasis_ne_zero
#print axioms irreducible_atInf
