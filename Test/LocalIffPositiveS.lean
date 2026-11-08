import Risch

/-!
# The local corollary, both ways: one run fact (`#guard`, timed)

One run fact of `Test/LocalIffPositive.lean`, whose theorems take it as a hypothesis; split from it
so the four evaluations run in parallel: `risch TS fS` answers `notElementary`. The definitions are
copied verbatim from `Test/LocalIffPositive.lean`, in the same namespace.
-/

open Risch Risch.Exp Risch.Run
open scoped Differential

namespace Risch.Test.LocalIffPositive

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def X : Lvl 1 := Lvl.up x
def θ : Lvl 1 := Lvl.t 0
def bS : Lvl 1 := -X + 1 / θ
def TS : Tower 2 := T1.snoc (.exp bS)
def ψS : Lvl 2 := Lvl.t 1
def fS : Lvl 2 := Lvl.up X * ψS

-- `risch` decides `∫ x·ψ` (at `ℚ(x)`): not elementary
#guard match risch TS fS with | .notElementary => true | _ => false

end Risch.Test.LocalIffPositive
