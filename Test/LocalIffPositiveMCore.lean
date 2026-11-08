import Risch

/-!
# The local corollary, both ways: one run fact (`#guard`, timed)

One run fact of `Test/LocalIffPositive.lean`, whose theorems take it as a hypothesis; split from it
so the four evaluations run in parallel: the run with the pre-M-1 oracle `coreFam` on `TM` leaves
one in-scope question (`isQM`). The definitions are copied verbatim from
`Test/LocalIffPositive.lean`, in the same namespace.
-/

open Risch Risch.Exp Risch.Run
open scoped Differential

namespace Risch.Test.LocalIffPositive

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def X : Lvl 1 := Lvl.up x
def T3 : Tower 2 := T1.snoc (.exp (X ^ 2))
def φ3 : Lvl 2 := Lvl.t 1
def X3 : Lvl 2 := Lvl.up X
def bM : Lvl 2 := -X3 ^ 2 + 1 / φ3
def TM : Tower 3 := T3.snoc (.exp bM)
def ψM : Lvl 3 := Lvl.t 2
def fM : Lvl 3 := -2 * Lvl.up X3 * ψM

/-- The pre-M-1 oracle (Lemma 7.3.1 alone); correct, so the local corollary applies to it. -/
def coreFam : ElemOracleFam := fun T => expLogDerivCore T

/-- The run's question under `coreFam`: `j = 1` (the step `e^{x²}`), degree bound, bound 0, with
its RDE, `α = 2x`. -/
def isQM (q : PLDQ TM) : Bool :=
  match q with
  | ⟨1, _, b, _, α, .degreeBound, 0, some _⟩ => decide (b = X ^ 2) && decide (α = 2 * X)
  | _ => false

-- **the run with the pre-M-1 oracle**: `unknown`, one in-scope question
#guard match runUWith coreFam TM fM with
  | .undecided [q] => isQM q
  | _ => false

end Risch.Test.LocalIffPositive
