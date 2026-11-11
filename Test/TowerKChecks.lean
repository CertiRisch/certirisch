import Risch.TowerK.Algebraic
import Risch.StructureK.RegularIffK

/-!
# ADR 0018 S1: the tower check over `K` (Appendix B's tower part, verbatim)

Sanity values of the derivation over `ℚ(i)` and the tower check `checkTowerK`: a regular tower,
two irregular ones, the coordinate trap (projection on `1` alone would find a spurious `r` and
answer `failed`: a completeness loss, review L-4), the flattening of `i`, and a forged span
answer (rule 9b: **KEEP**, it kills mutant Q3).
-/

namespace Risch.M2I.Tests
open Risch

instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

abbrev Ki := QF (-1)
/-- `i` and rational constants of `ℚ(i)`. -/
def iK : Ki := ⟨0, 1⟩
def qK (q : ℚ) : Ki := ⟨q, 0⟩

/-! ## Sanity: `x′ = 1`, `i′ = 0`, `θ′ = i·θ` (over the tower `exp(i·x)`) -/

def T1 : TowerK Ki 1 := TowerK.base.snoc (.exp (LvlK.cst 0 iK * LvlK.x 0))
#guard T1.D (LvlK.x 1) = 1
#guard T1.D (LvlK.cst 1 iK) = 0
#guard T1.D (LvlK.t 0) = LvlK.cst 1 iK * LvlK.t 0
#guard T1.D (LvlK.t 0) ≠ LvlK.t 0          -- not the derivation of `eˣ`

/-! ## The tower check over `K` -/

#guard (match checkTowerK T1 with | .regular => true | _ => false)
-- `log θ` is `i·x`: `u′/u = i` is in the ℚ-span of `w = (i)`: a new constant `t₂ − i·x`... over
-- `K` the span finds `r = 1` and the relation is checked: irregular
def T2 : TowerK Ki 2 := T1.snoc (.log (LvlK.t 0) (LvlK.t_ne_zero 0))
#guard (match checkTowerK T2 with | .relation _ => true | _ => false)
-- `exp(2ix)` over `θ`: `2i = 2·w`: irregular (`t₂/θ²` constant)
def T3 : TowerK Ki 2 := T1.snoc (.exp (LvlK.cst 1 (qK 2) * LvlK.cst 1 iK * LvlK.x 1))
#guard (match checkTowerK T3 with | .relation _ => true | _ => false)
-- the coordinate trap: `exp((1+i)x)` then `exp(x)`: projecting on `1` alone would read
-- `1 = r·(1+i)` as `r = 1`; all coordinates give no solution: regular
def T4 : TowerK Ki 2 :=
  (TowerK.base.snoc (.exp (LvlK.cst 0 ⟨1, 1⟩ * LvlK.x 0))).snoc (.exp (LvlK.x 1))
#guard (match checkTowerK T4 with | .regular => true | _ => false)
#guard flatQK 0 (fun _ : Fin 1 => (LvlK.cst 0 iK : LvlK Ki 0)) = [fun _ => 0, fun _ => 1]
-- a forged span answer (rule 9b; `stepFromK` takes it as an argument): over `θ = e^{ix}`, the
-- step `log x` with the forged `r = (1)` claims `D(i·x) = 1/x`; the identity is decided: `failed`
#guard (match stepFromK T1 (.log (LvlK.x 1) (LvlK.x_ne_zero 1)) (some fun _ => 1) with
  | .failed => true | _ => false)

end Risch.M2I.Tests
