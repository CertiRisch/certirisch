import Risch.TB.Fuel

/-!
# ADR 0055, stage 2: L1 + L7 (the builder never answers `internal` on pass 1's descent-free certificate)

Exit `"genE: ledger"`: `spanQS` on a zero target returns the zero vector (`spanQS_zero`), so the
second try (`solveZ … 0`, pass 1 has no shifts) always succeeds (`solveZ_zero`).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.Linear

theorem solve_zero {K : Type*} [Field K] [DecidableEq K] :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K), solve m n A 0 = .inl 0
  | m, 0, A => by
    unfold solve
    have : findFin (fun i : Fin m => (0 : Fin m → K) i ≠ 0) = none := by
      cases h : findFin (fun i : Fin m => (0 : Fin m → K) i ≠ 0) with
      | none => rfl
      | some i => exact absurd (findFin_some h) (by simp)
    rw [this]
  | 0, n + 1, A => by unfold solve; rfl
  | m + 1, n + 1, A => by
    unfold solve
    split
    · have h0 := solve_zero (m + 1) n (fun i j => A i j.succ)
      erw [h0]; simp only [Sum.inl.injEq]; funext j; cases j using Fin.cases <;> rfl
    · rename_i p _
      simp only [Pi.zero_apply, mul_zero, sub_zero]
      have h0 := solve_zero m n
        (fun i j => A (p.succAbove i) j.succ - A (p.succAbove i) 0 / A p 0 * A p j.succ)
      erw [h0]
      simp only [Sum.inl.injEq, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_div]
      funext j; cases j using Fin.cases <;> rfl

section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **`spanQS` on a zero target returns the zero vector** (exit 3, the lead 2026-11-27). -/
theorem spanQS_zero {k m : ℕ} (g : Fin m → LvlK K k) : spanQS g 0 = some 0 := by
  set rows := flatQS k (Fin.snoc g 0 : Fin (m + 1) → LvlK K k) with hrows
  set A : Array (Array ℚ) :=
    (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray with hA
  set b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray with hb
  have hspan : spanQS g 0 = match Linear.solveArr rows.length m A b with
      | .inl x => some (Linear.Arr.toVec m x)
      | .inr _ => none := rfl
  have hbv : Linear.Arr.toVec rows.length b = fun i => (rows.get i) (Fin.last m) := by
    funext i
    simp [Linear.Arr.toVec, hb, Array.getD_eq_getD_getElem?, List.get_eq_getElem]
  have hlast : ∀ row ∈ rows, row (Fin.last m) = 0 := by
    have h4 := flatQS_spec k (Fin.snoc g 0 : Fin (m + 1) → LvlK K k) (Fin.snoc 0 1)
    rw [combQK_snocS] at h4
    have hz : combQK (0 : Fin m → ℚ) g + ((1 : ℚ) : LvlK K k) * 0 = 0 := by simp [combQK]
    intro row hrow
    have := (h4.mp hz) row hrow
    rw [Fin.sum_univ_castSucc] at this
    simpa using this
  have hb0 : Linear.Arr.toVec rows.length b = 0 := by
    rw [hbv]; funext i; exact hlast _ (List.get_mem _ _)
  have he := Linear.solveArr_eq rows.length m A b
  rw [hb0, solve_zero] at he
  rw [hspan]
  cases hs : Linear.solveArr rows.length m A b with
  | inl x => rw [hs] at he; simp only [Sum.map_inl, Sum.inl.injEq] at he; simp only [he]
  | inr y => rw [hs] at he; simp at he

/-- The ledger's integral solution for a zero target exists (exit `"genE: ledger"`'s second try). -/
theorem solveZ_zero (σ : List K) (L : List (LedgerE K)) :
    solveZ σ L 0 = some ((List.finRange (L.map (·.a σ)).length).map fun _ => 0) := by
  unfold solveZ
  dsimp only
  rw [show (LvlK.cst 0 (0 : K)) = 0 from map_zero _, spanQS_zero]
  simp
end

end Risch.TB
