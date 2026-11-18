import Risch.Const.StageK
import Risch.Run.Risch
import Risch.Tower.Realization
import Risch.Structure.Switch

/-!
# ADR 0039 D6e: realizations over `K₀`, the answer over `K₀`, its meaning, and `rischK₀`

D6e signed off by the lead (ADR 0039 Part 2, 2026-11-18; Appendix C), with today's tower check and
relation over `K₀ = ℚ` (v2, L-1) and the non-vacuity of realizations at `K₀ = ℚ`
(`realizationK_nonempty_ofQ`, item 10).
-/

namespace Risch.S2

open Risch Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

universe u

/-! ## D6e. Realizations over `K₀`, the answer, its meaning, and `rischK₀` -/

section Real
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6e. A realization of `T` over `K₀`** (`Realization` with the constant map extending an
embedding `κ : K₀ → C`): `ρ` sends `K₀`'s constants to `C` through `κ`. At `K₀ = ℚ` every
`Realization` is one (`κ := Rat.castHom C`; `Realization.toK`). -/
structure RealizationK {n : ℕ} (T : TowerK K₀ n) (C L : Type u) [Field C] [Field L]
    [Differential L] [Algebra C L] where
  ρ : LvlK K₀ n →+* L
  κ : K₀ →+* C
  cst : ∀ c : K₀, ρ (LvlK.cst n c) = algebraMap C L (κ c)
  deriv : ∀ a, ρ (T.D a) = (ρ a)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

/-- **(proved)** every realization of a `ℚ`-tower is a realization over `K₀ = ℚ`. -/
def _root_.Risch.Realization.toK {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (R : Realization T C L) : RealizationK T C L where
  ρ := R.ρ
  κ := Rat.castHom C
  cst c := by
    rw [cst_eq_cast, map_ratCast, Rat.coe_castHom, map_ratCast]
  deriv := R.deriv
  const := R.const
  constants := R.constants
  gen := R.gen

/-- **D6e. The answer over `K₀`** (`RischResult` with D6b's certificate and Tc1's relation). -/
inductive RischResultK {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) where
  | integral (c : TowerIntegralCertK T f) (h : checkTowerIntegralK T f c = true)
  | notElementary
  | unknown
  | invalidTower (w : TowerRelationK T)

/-- **D6e. What an answer means** in a realization over `K₀` (`RischResult.Holds`). -/
def RischResultK.Holds {n : ℕ} {T : TowerK K₀ n} {f : LvlK K₀ n} {C L : Type u} [Field C] [Field L]
    [Differential L] [Algebra C L] (ρ : RealizationK T C L) : RischResultK T f → Prop
  | .integral _ _ => HasElementaryIntegral L (ρ.ρ f)
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  | .invalidTower _ => ¬ IsRegularTowerK T
  | .unknown => True

/-- **D6e. `rischK₀`:** a tower check (`checkTowerK` over `ConstSpan`, M2b), then `runXK`, its
`int` certificate checked (`rischB` with `checkTowerIntegralK`). -/
def rischK₀ (P : RunParamsK K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) {n : ℕ}
    (T : TowerK K₀ n) (f : LvlK K₀ n) : RischResultK T f :=
  match check T with
  | .relation w => .invalidTower w
  | .failed => .unknown
  | .regular =>
    match runXK P T f with
    | .int v logs roots =>
      if h : checkTowerIntegralK T f ⟨v, logs, roots⟩ = true then .integral ⟨v, logs, roots⟩ h
      else .unknown
    | .no => .notElementary
    | _ => .unknown

end Real

/-! ## L-1 (v2): today's tower check and relation over `K₀ = ℚ` -/

/-- **(v2, L-1)** a `ℚ` relation is one over `K₀ = ℚ` (`cst_eq_cast`). -/
def _root_.Risch.TowerRelation.toK {n : ℕ} {T : Tower n} (w : TowerRelation T) :
    TowerRelationK T :=
  ⟨w.a, w.deriv_eq, fun c h => w.not_rat c (by rw [h, cst_eq_cast])⟩

/-- **(v2, L-1)** today's tower check's answer over `K₀ = ℚ`. -/
def _root_.Risch.TowerCheck.toK {n : ℕ} {T : Tower n} : TowerCheck T → TowerCheckK T
  | .regular => .regular
  | .relation w => .relation w.toK
  | .failed => .failed

/-- **(v2, L-1)** today's tower check as `rischK₀`'s check at `ℚ`. -/
def checkQ {n : ℕ} (T : Tower n) : TowerCheckK T := (checkTower T).toK

/-- **(proved; item 10, non-vacuity)** S10 quantifies over realizations over `K₀`: at `K₀ = ℚ` every
regular tower has one (`exists_realization` through `Realization.toK`). Over other `K₀`:
`exists_realizationK` (goal, M2). -/
theorem realizationK_nonempty_ofQ {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (C : Type)
    [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (RealizationK T C L) := by
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_realization T hT C
  exact ⟨L, inferInstance, inferInstance, inferInstance, ⟨R.toK⟩⟩

end Risch.S2
