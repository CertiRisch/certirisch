import Risch.Exp.Spec.BaseDecided

/-!
# The element-form oracle with its cheap candidates (P11a review M-1)

`expLogDerivX` is Lemma 7.3.1's heuristic (`expLogDerivCore`, whose answers are proved in
`OracleNo`/`BaseDecided`), and where that leaves the question `undecided`, the cheap checked
candidates `cheapYes` (`m = α/η` an integer with `z = 1`; `m = 0` with P9b's `z`). The candidates
only add checked `yes` answers, so the signed-off statements carry over unchanged:
`expLogDerivX_yes`, `expLogDerivX_no`, `expLogDerivX_correct`, `expLogDerivX_zero`,
`expLogDerivX_base_decided`.
-/

open Risch Risch.Exp Risch.Run
open scoped Differential

namespace Risch.Exp

theorem cheapYes_yes {n : ℕ} (T : Tower n) (η α z : Lvl n) (m : ℤ)
    (h : cheapYes T η α = .yes m z) : z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z := by
  unfold cheapYes at h
  simp only at h
  split at h
  · rename_i m' z' hf
    cases h
    have := List.find?_some hf
    simpa using this
  · cases h

theorem cheapYes_ne_no {n : ℕ} (T : Tower n) (η α : Lvl n) : cheapYes T η α ≠ .no := by
  unfold cheapYes
  simp only
  split <;> simp

theorem expLogDerivX_yes {n : ℕ} (T : Tower n) (η α z : Lvl n) (m : ℤ)
    (h : expLogDerivX T η α = .yes m z) : z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z := by
  unfold expLogDerivX at h
  split at h
  · exact cheapYes_yes T η α z m h
  · exact OracleSpec.expLogDerivCore_yes T η α z m h

theorem expLogDerivX_no {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (η α : Lvl n) (h : expLogDerivX T η α = .no) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  unfold expLogDerivX at h
  split at h
  · exact absurd h (cheapYes_ne_no T η α)
  · exact OracleSpec.expLogDerivCore_no T hT hreg η α h

/-- **The element-form oracle is correct** (signed off, P11 draft; with the cheap candidates). -/
theorem expLogDerivX_correct {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (η α : Lvl n)
    (hη : letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    match expLogDerivX T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True := by
  letI : Differential (Lvl n) := ⟨T.D⟩
  rcases h : expLogDerivX T η α with ⟨m, z⟩ | _ | _
  · exact expLogDerivX_yes T η α z m h
  · exact expLogDerivX_no T hT hreg η α h
  · trivial

theorem expLogDerivX_of_decided {n : ℕ} (T : Tower n) (η α : Lvl n)
    (h : expLogDerivCore T η α ≠ .undecided) : expLogDerivX T η α = expLogDerivCore T η α := by
  unfold expLogDerivX
  split
  · rename_i h'; exact absurd h' h
  · rfl

/-- Sanity: the oracle decides `α = 0` (signed off, P11 draft v4). -/
theorem expLogDerivX_zero {n : ℕ} (T : Tower n) (η : Lvl n) : expLogDerivX T η 0 ≠ .undecided := by
  rw [expLogDerivX_of_decided T η 0 (expLogDerivCore_zero T η)]
  exact expLogDerivCore_zero T η

/-- **The base decides** (signed off, revised with `hb`, P11a status 4). -/
theorem expLogDerivX_base_decided (η α : Lvl 0)
    (hη : letI : Differential (Lvl 0) := ⟨Tower.base.D⟩; ¬ IsLogDerivRadical η)
    (hb : ∃ b : Lvl 0, η = Tower.base.D b) :
    expLogDerivX Tower.base η α ≠ .undecided := by
  have h := expLogDerivCore_base_decided η α hη hb
  rw [expLogDerivX_of_decided _ η α h]
  exact h

end Risch.Exp
