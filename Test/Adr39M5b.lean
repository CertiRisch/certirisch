import Risch.Const.StageNoK
import Risch.Const.EvalQT
import Risch.Const.Biquadratic
import Risch.NumField.Field

/-!
# ADR 0039 M5: the run over `QF`, `BQ`, `NF` and `ℚ(c)` (examples, part b: `NF`, `ℚ(c)`)

`dyn`'s parameters (`PD`: `dyn`'s stages, `limitedIntegrateXK`) with `checkTowerS`, over
`QF 2 = ℚ(√2)`, `BQ (−1) 2 = ℚ(i, √2)`, `NF (z⁴ + 1) = ℚ(ζ₈)` and `QT 0 = ℚ(c)` (`QT 1` at the base
only: §17.3's costs). Since M5, `dyn`'s parameters are `Sound` (`RunParamsK.dyn_sound`), so S10a
makes **every** answer here, `notElementary` included, true in every realization over the field
(the `Sound` instances below type-check for each field). Every `integral` answer's certificate is
re-checked by `checkTowerIntegralK` (`ans` answers `BADCERT` otherwise). The negative control: a
perturbed implementation (`Ppert`: the log stage answers `no` everywhere) changes integral answers
to `notElementary`, so the guards can fail.
-/

namespace Risch.S2.T6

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



/-! ## `NF (z⁴ + 1) = ℚ(ζ₈)` -/

section NF8
open Risch.GC Risch.NumField CompPoly
def m8 : PQ := ofList [1, 0, 0, 0, 1]
abbrev P8 := nfParams m8 (by decide +kernel)
def c8 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
instance : Fact (Irreducible P8.poly) := fact_irreducible_of_checkIrrZ m8 _ c8 (by decide +kernel)
abbrev KN := NF P8
abbrev ζ : KN := NF.gen

#guard ans KN (PD KN) (B KN) (cc KN ζ / X KN) == "integral"
#guard ans KN (PD KN) (B KN) (1 / (X KN ^ 4 + 1)) == "integral"
#guard ans KN (PD KN) (Tlog KN) (LvlK.cst 1 ζ / (up KN (X KN) * t KN)) == "integral"
#guard ans KN (PD KN) (Tlog KN) (1 / t KN) == "notElementary"
-- the perturbed implementation turns an integral answer into `notElementary`
#guard ans KN (Ppert KN) (Tlog KN) (LvlK.cst 1 ζ / (up KN (X KN) * t KN)) == "notElementary"
end NF8

/-! ## `QT 0 = ℚ(c)` and `QT 1 = ℚ(c₁, c₂)` (base only, §17.3) -/

section QT
abbrev c : QT 0 := cvar 0 0

#guard ans (QT 0) (PD (QT 0)) (B (QT 0)) (cc (QT 0) c / X (QT 0)) == "integral"
#guard ans (QT 0) (PD (QT 0)) (Tlog (QT 0)) (LvlK.cst 1 c / (up (QT 0) (X (QT 0)) * t (QT 0))) ==
  "integral"
#guard ans (QT 0) (PD (QT 0)) (Tlog (QT 0)) (1 / t (QT 0)) == "notElementary"
#guard ans (QT 1) (PD (QT 1)) (B (QT 1)) (cc (QT 1) (cvar 1 0 * cvar 1 1) * X (QT 1)) == "integral"
end QT

end Risch.S2.T6
