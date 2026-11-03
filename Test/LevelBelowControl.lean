import Risch

/-!
# Row 7 control: passing `Check` does not imply spanning (ADR 0005, P10 design review H-1)

A permanent degenerate-witness test (CLAUDE.md checklist item 2; P10 review L-6), from the
reviewer's `Adv.lean`. Over `ℚ(x)`, the problem `Dy = c·1` with the **under-claiming** answer
`r = 0`, one constraint row `c₀ = 0`, `W = −1`:

* it **passes `ParamRdeAns.Check`** (`under_check`);
* it **does not span** (`under_not_spans`): `y = x`, `c = 1` solves `Dy = c·1`.

So "the executable level-below answer passes its checks, hence it spans" is false. Row 7 must be
proved about the run's own answers (P10b), not derived from the checks.
-/

namespace Risch.LevelBelowControl

open Risch Risch.Rde
open scoped Differential

/-- The under-claiming answer for `Dy = c·1` over `ℚ(x)`. -/
abbrev under : ParamRdeAns (Lvl 0) 1 := ⟨0, Fin.elim0, 1, fun _ _ => 1, fun _ => -1⟩

/-- It passes `Check`. -/
theorem under_check :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    under.Check 0 (fun _ => 1) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  refine ⟨fun _ _ => by simp, fun j => ?_⟩
  change Fin (1 + 0) at j
  refine Fin.addCases (fun i => ?_) (fun i => i.elim0) j
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  erw [Fin.addCases_left]
  simp

/-- It does not span: `y = x`, `c = 1` is a solution it excludes. -/
theorem under_not_spans :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ under.Spans 0 (fun _ => 1) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  intro h
  have hx : (Lvl.x 0)′ = 1 := Tower.D_base_x
  have hy : (Lvl.x 0)′ + 0 * Lvl.x 0 =
      ∑ i : Fin 1, (fun _ => (1 : Lvl 0)) i * (fun _ => (1 : Lvl 0)) i := by
    rw [hx, zero_mul, add_zero, Fin.sum_univ_one, mul_one]
  have hc : IsConstVec (fun _ : Fin 1 => (1 : Lvl 0)) := fun _ => by simp
  obtain ⟨d, -, hA, -⟩ := h _ _ hc hy
  have := hA ⟨0, Nat.one_pos⟩
  simp only [one_mul] at this
  rw [Fin.sum_univ_add, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Fin.append_left] at this
  exact one_ne_zero this

/-- **Control: `Check` is not vacuous.** The same answer with `W = +1` (which does not reproduce
`(−g; Dr) = (−1)`) fails `Check`. -/
theorem wrongW_fails :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ (⟨0, Fin.elim0, 1, fun _ _ => 1, fun _ => 1⟩ : ParamRdeAns (Lvl 0) 1).Check 0
      (fun _ => 1) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  rintro ⟨-, h⟩
  have := h (Fin.castAdd 0 0)
  erw [Fin.addCases_left] at this
  simp at this
  norm_num at this

end Risch.LevelBelowControl
