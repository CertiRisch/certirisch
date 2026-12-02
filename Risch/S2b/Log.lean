import Risch.S2b.Run

/-!
# ADR 0051 (S2b), stage S2b-F: conservativity over ADR 0039 on log towers (B-S4, B-S4′)

On log towers `runXE` is `runXK`, for any `Q` whose log components agree (`AgreeOnLog`); so
`rischK₀E` is `rischK₀` there. Statements moved from the signed-off draft (Part B).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- B-S4's induction. -/
theorem runXE_log_aux (P : RunParamsE K₀) (Q : RunParamsK K₀) (hag : AgreeOnLog P Q) :
    ∀ {n : ℕ} (T : TowerK K₀ n) (_ : T.IsLogTower) (f : LvlK K₀ n), runXE P T f = runXK Q T f
  | 0, .base, _, f => by
    exact congrArg (fun s => baseRunK s (show Frac K₀ from f)) hag.1
  | n + 1, .snoc T (.log u hu), hT, f => by
    have hT' : T.IsLogTower := hT
    have ih := runXE_log_aux P Q hag T hT'
    obtain ⟨hs, hl⟩ := hag.2 T hT'
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    show stepRunK (LvlK.cst n) (P.stage T u f) (T.D u / u) f (fun lc => P.LI T lc (T.D u / u))
        (runXE P T) =
      stepRunK (LvlK.cst n) (Q.stage T u f) (T.D u / u) f (fun lc => Q.LI T lc (T.D u / u))
        (runXK Q T)
    rw [hs u f]
    have hli : (fun lc => P.LI T lc (T.D u / u)) = fun lc => Q.LI T lc (T.D u / u) :=
      funext fun lc => hl lc _
    have hrun : runXE P T = runXK Q T := funext ih
    rw [hli, hrun]
  | _, .snoc _ (.exp _), hT, _ => absurd hT (by simp [TowerK.IsLogTower])

/-- **B-S4 (v2, H-1; conservativity over ADR 0039).** On log towers `runXE` is `runXK`, for any `Q`
the log components agree with there. -/
theorem runXE_log (P : RunParamsE K₀) (Q : RunParamsK K₀) (hag : AgreeOnLog P Q) {n : ℕ}
    (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) : runXE P T f = runXK Q T f :=
  runXE_log_aux P Q hag T hT f

/-- **B-S4′ (proved from B-S4).** -/
theorem rischK₀E_log (P : RunParamsE K₀) (Q : RunParamsK K₀) (hag : AgreeOnLog P Q)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) :
    rischK₀E P check T f = rischK₀ Q check T f := by
  unfold rischK₀E rischK₀
  rw [runXE_log P Q hag T hT f]
  rfl

end Risch.S2b
