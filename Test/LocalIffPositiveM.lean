import Risch

/-!
# The local corollary, both ways: one run fact (`#guard`, timed)

One run fact of `Test/LocalIffPositive.lean`, whose theorems take it as a hypothesis; split from it
so the four evaluations run in parallel: P11a review M-1, fixed: `risch TM fM` answers `integral`
with `v = e^{x²}·ψ`. The definitions are copied verbatim from `Test/LocalIffPositive.lean`, in the
same namespace.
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

-- **P11a review M-1, fixed**: with the cheap candidates the run answers `integral` (`α = 2x =
-- 1·D(x²)`, `z = 1`), and the antiderivative is `e^{x²}·ψ`.
#guard match risch TM fM with | .integral c _ => decide (c.v = Lvl.up φ3 * ψM) | _ => false

end Risch.Test.LocalIffPositive
