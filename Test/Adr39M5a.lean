import Risch.Const.StageNoK
import Risch.Const.EvalQT
import Risch.Const.Biquadratic
import Risch.NumField.Field

/-!
# ADR 0039 M5: the run over `QF`, `BQ`, `NF` and `ℚ(c)` (examples, part a: `QF`, `BQ`)

`dyn`'s parameters (`PD`: `dyn`'s stages, `limitedIntegrateXK`) with `checkTowerS`, over
`QF 2 = ℚ(√2)`, `BQ (−1) 2 = ℚ(i, √2)`, `NF (z⁴ + 1) = ℚ(ζ₈)` and `QT 0 = ℚ(c)` (`QT 1` at the base
only: §17.3's costs). Since M5, `dyn`'s parameters are `Sound` (`RunParamsK.dyn_sound`), so S10a
makes **every** answer here, `notElementary` included, true in every realization over the field
(the `Sound` instances below type-check for each field). Every `integral` answer's certificate is
re-checked by `checkTowerIntegralK` (`ans` answers `BADCERT` otherwise). The negative control: a
perturbed implementation (`Ppert`: the log stage answers `no` everywhere) changes integral answers
to `notElementary`, so the guards can fail.
-/

namespace Risch.S2.T5

open Risch Risch.Run Risch.S2

section Gen
variable (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

/-- `dyn`'s parameters over `K₀`. -/
def PD : RunParamsK K₀ :=
  RunParamsK.ofFP (FactorProducer.dyn0 K₀) (fun n => FactorProducer.dyn K₀ (LvlK K₀ n))
    (fun T lc w => limitedIntegrateXK T lc w)

/-- The perturbed implementation: every log stage answers `no`. -/
def Ppert : RunParamsK K₀ := { PD K₀ with stage := fun _ _ _ => .no }

/-- The answer's kind, with the certificate re-checked. -/
def ans (P : RunParamsK K₀) {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) : String :=
  match rischK₀ P checkTowerS T f with
  | .integral c _ => if checkTowerIntegralK T f c then "integral" else "BADCERT"
  | .notElementary => "notElementary"
  | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

abbrev B : TowerK K₀ 0 := TowerK.base
abbrev X : LvlK K₀ 0 := LvlK.x 0
abbrev cc (a : K₀) : LvlK K₀ 0 := LvlK.cst 0 a
abbrev up (a : LvlK K₀ 0) : LvlK K₀ 1 := LvlK.up a
abbrev t : LvlK K₀ 1 := LvlK.t 0
/-- `log x` over `K₀`. -/
abbrev Tlog : TowerK K₀ 1 := TowerK.base.snoc (.log (LvlK.x 0) (LvlK.x_ne_zero 0))

/-- **S10a applies:** `dyn`'s parameters with `checkTowerS` are sound over `K₀`. -/
example : RunParamsK.Sound.{0} (PD K₀) checkTowerS := RunParamsK.dyn_sound

end Gen

/-! ## `QF 2 = ℚ(√2)` -/

section QF2
instance : Fact (¬ IsSquare (2 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
abbrev K := QF 2
abbrev s : K := QF.ω 2

theorem sX_ne : cc K s * X K ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).mpr (by decide)) (LvlK.x_ne_zero 0)
/-- `log x`, then `log(√2·x)`: `log(√2x) − log x = log √2` is a new constant. -/
abbrev TbadQF : TowerK K 2 := (Tlog K).snoc (.log (up K (cc K s * X K)) ((map_ne_zero _).mpr sX_ne))

#guard ans K (PD K) (B K) (cc K s / X K) == "integral"
#guard ans K (PD K) (B K) (1 / (X K ^ 2 - 2)) == "integral"
#guard ans K (PD K) (B K) (1 / (X K ^ 2 + 1)) == "integral"
#guard ans K (PD K) (Tlog K) (LvlK.cst 1 s / (up K (X K) * t K)) == "integral"
#guard ans K (PD K) (Tlog K) (1 / t K) == "notElementary"
#guard ans K (PD K) TbadQF (LvlK.t 1) == "invalidTower"
-- the perturbed implementation turns an integral answer into `notElementary`
#guard ans K (Ppert K) (Tlog K) (LvlK.cst 1 s / (up K (X K) * t K)) == "notElementary"
end QF2

/-! ## `BQ (−1) 2 = ℚ(i, √2)` -/

section BQ
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (⟨2, 0⟩ : QF (-1))) := checkBQ_fact_b (by decide +kernel)
abbrev KB := BQ (-1) 2
abbrev i : KB := BQ.ωa
abbrev r2 : KB := BQ.ωb

#guard ans KB (PD KB) (B KB) (cc KB i / X KB) == "integral"
#guard ans KB (PD KB) (B KB) (1 / (X KB ^ 2 + 1)) == "integral"
#guard ans KB (PD KB) (B KB) (cc KB r2 / (X KB ^ 2 - 2)) == "integral"
#guard ans KB (PD KB) (Tlog KB) (LvlK.cst 1 i / (up KB (X KB) * t KB)) == "integral"
#guard ans KB (PD KB) (Tlog KB) (1 / t KB) == "notElementary"
end BQ



end Risch.S2.T5
