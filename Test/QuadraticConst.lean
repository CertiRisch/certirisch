import Risch.Const.Quadratic
import Risch.Tower.Level
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# ADR 0012, stage S2: the parametric core and quadratic constant fields (Appendix B, Part R/Q)

The signed-off draft's Part R and Part Q guards (ADR 0012, Appendix B as at `5a759ea`), with the
draft's names now the library's: at `K = ℚ` the generic derivation is the `ℚ` one; over `ℚ(i)`
it is not the zero derivation and kills `K`; `θ = e^{ix}` has `θ′ = i·θ`. Then K0's sanity
tests: it applies to `√3` inside `ℚ(√3)(x)`, and its hypothesis is load-bearing (`x`, with
`x′ = 1`, is therefore not algebraic over `ℚ`).
-/

namespace Risch.Test.QuadraticConst
open Risch
open scoped Differential

instance : Fact (¬ IsSquare (3 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

/-- `d = 4` is a square: no `Field (QF 4)` instance can be built (its `Fact` is false). -/
example : IsSquare (4 : ℚ) := ⟨2, by norm_num⟩

/-! ### Part R: the parametric core -/

-- At `K = ℚ`, `TowerK.D` agrees with `Tower.D` on generators and sample elements.
def x0 : LvlK ℚ 0 := LvlK.x 0
def Tq1 : TowerK ℚ 1 := TowerK.base.snoc (.log x0 (by decide))
def T1 : Tower 1 := Tower.base.snoc (.log (Lvl.x 0) (by decide))
#guard ((Tq1.D (LvlK.t 0) : LvlK ℚ 1) : Lvl 1) == T1.D (Lvl.t 0)
#guard ((Tq1.D (LvlK.t 0 * LvlK.x 1 + 3) : LvlK ℚ 1) : Lvl 1) == T1.D (Lvl.t 0 * Lvl.x 1 + 3)
def Tq2 : TowerK ℚ 2 := Tq1.snoc (.exp (LvlK.t 0 * LvlK.x 1))
def T2 : Tower 2 := T1.snoc (.exp (Lvl.t 0 * Lvl.x 1))
#guard ((Tq2.D (LvlK.t 1) : LvlK ℚ 2) : Lvl 2) == T2.D (Lvl.t 1)
#guard ((Tq2.D (LvlK.t 1 / (LvlK.x 2 + 1)) : LvlK ℚ 2) : Lvl 2) == T2.D (Lvl.t 1 / (Lvl.x 2 + 1))

-- Sanity over `K = ℚ(i)` (not the zero derivation; constants of `K` are constants).
abbrev Ki := QF (-1)
def ii : Ki := QF.ω (-1)
#guard ii * ii == -1
#guard (TowerK.base : TowerK Ki 0).D (LvlK.x 0) == 1
#guard (TowerK.base : TowerK Ki 0).D (LvlK.const ii) == 0
#guard (TowerK.base : TowerK Ki 0).D (LvlK.x 0 * LvlK.const ii) == LvlK.const ii
#guard (TowerK.base : TowerK Ki 0).D (LvlK.x 0) != 0
-- `θ = e^{ix}`: `θ′ = i·θ` (the shape M2 needs).
def Tθ : TowerK Ki 1 := TowerK.base.snoc (.exp (LvlK.const ii * LvlK.x 0))
#guard Tθ.D (LvlK.t 0) == LvlK.up (LvlK.const ii) * LvlK.t 0

/-! ### Part Q -/

abbrev K3 := QF 3
#guard QF.ω 3 * QF.ω 3 == (3 : K3)
#guard QF.ω 3 != (0 : K3)
example : Algebra.IsAlgebraic ℚ K3 := inferInstance
example : Algebra.IsAlgebraic ℚ Ki := inferInstance

/-! ### K0's sanity tests -/

section K0
local instance : Differential (LvlK K3 0) := ⟨(TowerK.base : TowerK K3 0).D⟩

/-- K0 applies: `√3` in `ℚ(√3)(x)` is algebraic over `ℚ`, hence a constant. -/
example : (LvlK.const (QF.ω 3) : LvlK K3 0)′ = 0 :=
  deriv_eq_zero_of_isAlgebraic
    ((Algebra.IsAlgebraic.isAlgebraic (QF.ω 3)).algHom (LvlK.const (K := K3)).toRatAlgHom)

/-- K0's hypothesis is load-bearing: `x′ = 1`, so `x` is not algebraic over `ℚ`. -/
example : ¬ IsAlgebraic ℚ (LvlK.x 0 : LvlK K3 0) := fun h => by
  have h1 := deriv_eq_zero_of_isAlgebraic h
  have h2 : (TowerK.base : TowerK K3 0).D (LvlK.x 0) = 1 := by decide +kernel
  exact one_ne_zero (h2.symm.trans h1)
end K0

end Risch.Test.QuadraticConst
