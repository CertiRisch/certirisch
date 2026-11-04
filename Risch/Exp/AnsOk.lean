import Risch.Exp.Cancel
import Risch.Rde.Basic

/-!
# P11a: what an element-form answer may be assumed to mean (draft v5's `AnsOk`)

A decided correct answer, or `undecided` with the question in fact unsolvable (the two regimes of
the `unknown` corollary).
-/

namespace Risch.Exp

open scoped Differential

variable {k : Type*} [Field k] [Differential k]

/-- What an answer may be assumed to mean. -/
def AnsOk (η α : k) : ExpLogDerivAns k → Prop
  | .yes m z => z ≠ 0 ∧ α = (m : k) * η + z′ / z
  | .no => ¬ IsExpLogDerivElt η α
  | .undecided => ¬ IsExpLogDerivElt η α

end Risch.Exp
