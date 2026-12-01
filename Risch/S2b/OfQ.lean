import Risch.S2b.Run

/-!
# ADR 0051 (S2b), stage S2b-F: the concrete `ℚ` instance (B-D9)

Moved from the signed-off draft (Part B, B-D9). Its goals (`ofQ_agree`, B-S5a/b, B-S5) are proved
in `Risch/S2b/OfQSound.lean`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run
open scoped Differential

/-- Today's exp-stage answer as an `ExpResC` (the run recomputes the Laurent remainder). -/
def _root_.Risch.Exp.LogResE.toC {K : Type} [Field K] [DecidableEq K] :
    Risch.Exp.LogResE K → ExpResC ℚ K
  | .ok v₀ logs roots _ _ => .ok v₀ logs (roots.map RootSumC.ofQ)
  | .no => .no
  | .err => .err

/-- **B-D9 (v2, H-2). The `ℚ` instance, concrete:** today's bodies. ADR 0039's `ofQ` log
components; limited integration today's `(drvs combFam T).li` (which is `limitedIntegrateX` on log
towers: `AgreeOnLog ofQ RunParamsK.ofQ`), a cited question read as `fail`; the exp stage today's
`expLogStage` (fast path `fun R => [R]`, as `stepExpR`); the coefficient RDE today's
`rdeFromParam (drvs combFam T).param`, `undecided` read as `err`. -/
def RunParamsE.ofQ : RunParamsE ℚ := { RunParamsK.ofQ with
  LI := fun T lc w => match (Risch.P11b.drvs Risch.B1.combFam T).li lc w with
    | some (a, []) => a
    | _ => .fail,
  stageE := fun T b f => letI : Differential (Lvl _) := ⟨T.D⟩
    (Risch.Exp.expLogStage (T.D b) (fun R => [R]) f).toC,
  rdeE := fun T _ fc g => match Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param fc g with
    | .sol y => .sol y
    | .no => .no
    | _ => .err }

/-- Kinds of answers. -/
def kindK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral"
  | .notElementary => "notElementary"
  | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

def kindQ {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral .. => "integral"
  | .notElementary => "notElementary"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

end Risch.S2b
