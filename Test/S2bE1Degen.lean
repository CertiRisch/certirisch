import Risch.S2b.B1System
import Risch.S2b.LiNonLog

/-!
# ADR 0051 (S2b), stage S2b-E1: degenerate settings of E1's seven statements (checklist item 2)

The lead's condition for E1's gate (2026-12-01). Machine-checked rows over `K = ℚ`, on the base
tower `ℚ(x)` and the irregular `ℚ(x)(log 1)`:

- **the zero multiplier `m = 0`:** in `b1_systemK_suff` (with empty logs, `z = 1`, `s = 0`, `n = 0`;
  the conclusion is `α = Dz/z`), and in `b1_systemK` (its hypotheses are satisfiable at
  `α = Dx/x`, `η = 1`; it yields `r`);
- **`η = 0` and the hypothesis `hηr`:** without it `m` is not unique (`m = 0` and `m' = 1` both solve
  (A) and (B)), and `η = 0` is a log-derivative radical, so `hηr` excludes it;
- **an irregular tower:** on `ℚ(x)(log 1)`, `w = (0)`, so `combQK ![1] w = 0` with `![1] ≠ 0`. The
  regularity hypothesis of `w_linIndep` and `b1_systemK_r_unique` is needed, and the tower is not
  regular;
- **degenerate bases:** a family `γ` containing `0` is not `ℚ`-independent (`hγ` excludes it);
- **repeated factors:** `sumLogsK_split` and `b1_systemK_suff` on a log list with a repeated entry.

Characteristic `p` is excluded by `[CharZero K]` in every statement. The zero derivation is not
representable: a `TowerK`'s derivation is `d/dx` on the base, extended by its steps.
-/

namespace Risch.S2b.TD
open Risch Risch.Run Risch.S2b
open scoped Differential

abbrev B : TowerK ℚ 0 := TowerK.base
abbrev X : LvlK ℚ 0 := LvlK.x 0

/-- `γ = (1)`, `s = 0`: every coefficient rational. -/
def γ1 : Fin 1 → ℚ := ![1]
def co1 : ℚ → Fin 1 → ℚ := fun c _ => c
theorem hco1 : ∀ c : ℚ, c = ∑ l, (co1 c l : ℚ) * γ1 l := by intro c; simp [co1, γ1]
/-- The restricted `hco` (S2b-E1b decision 1) on any log list. -/
theorem hco1' (ls : List (ℚ × LvlK ℚ 0)) : ∀ p ∈ ls, p.1 = ∑ l, (co1 p.1 l : ℚ) * γ1 l :=
  fun p _ => hco1 p.1
theorem hγ1 : LinearIndependent ℚ γ1 := LinearIndependent.of_subsingleton 0 (by simp [γ1])

theorem hX : X ≠ 0 := LvlK.x_ne_zero 0

/-! ## The zero multiplier `m = 0` -/

-- sufficiency: empty logs, `vη = vα = 0`, `z = 1`, `r = 0`: the conclusion `0 = 0·0 + D1/1`
example : (0 : LvlK ℚ 0) = ((0 : ℤ) : LvlK ℚ 0) * 0 + B.D 1 / 1 :=
  b1_systemK_suff B γ1 rfl co1 0 0 0 0 [] [] (hco1' _) (by simp [sumLogsK]) (by simp [sumLogsK]) 0 0 1
    (by simp [combQK]) (fun l hl => absurd (Fin.fin_one_eq_zero l) hl) (by simp [compLogs, combQK])

-- necessity: `α = Dx/x` (`Lα = [(1, x)]`), `η = 1 = Dx`, `m = 0`, `z = x`: the hypotheses hold and
-- the statement yields `r` (non-vacuity at the zero multiplier)
example : ∃ r : Fin 1 → Fin 0 → ℚ,
    B.D 0 - ((0 : ℤ) : LvlK ℚ 0) * B.D X = ∑ l, LvlK.cst 0 (γ1 l) * combQK (r l) B.w ∧
    (∀ l : Fin 1, l ≠ 0 →
      compLogs B co1 l [(1, X)] - ((0 : ℤ) : LvlK ℚ 0) * compLogs B co1 l [] + combQK (r l) B.w = 0) ∧
    compLogs B co1 0 [(1, X)] - ((0 : ℤ) : LvlK ℚ 0) * compLogs B co1 0 [] + combQK (r 0) B.w =
      B.D X / X :=
  b1_systemK B IsRegularTowerK.base γ1 hγ1 rfl co1 (B.D X) (B.D X / X) X 0 [] [(1, X)]
    (hco1' _) (by simp) (by simp [hX]) (by simp [sumLogsK]) (by simp [sumLogsK, LvlK.cst])
    0 X hX (by simp)

/-! ## `η = 0` and `hηr` -/

-- without `hηr`, `m` is not unique: at `η = vη = 0`, `vα = 0`, empty logs, `m = 0` and `m' = 1`
-- both solve (A), and (B) is empty
example : ∃ m m' : ℚ, m ≠ m' ∧
    B.D 0 - (m : LvlK ℚ 0) * B.D 0 = ∑ l, LvlK.cst 0 (γ1 l) * combQK ((0 : Fin 1 → Fin 0 → ℚ) l) B.w ∧
    B.D 0 - (m' : LvlK ℚ 0) * B.D 0 = ∑ l, LvlK.cst 0 (γ1 l) * combQK ((0 : Fin 1 → Fin 0 → ℚ) l) B.w :=
  ⟨0, 1, by norm_num, by simp [combQK], by simp [combQK]⟩

-- and `hηr` excludes `η = 0`: `1·0 = D1/1`
example : letI : Differential (LvlK ℚ 0) := ⟨B.D⟩; IsLogDerivRadical (0 : LvlK ℚ 0) :=
  ⟨1, 1, one_ne_zero, one_ne_zero, by simp [Differential.logDeriv]⟩

/-! ## An irregular tower: `ℚ(x)(log 1)` -/

abbrev T1 : TowerK ℚ 1 := TowerK.base.snoc (.log 1 one_ne_zero)

-- `w = (0)`: a nonzero rational combination vanishes
example : combQK ![(1 : ℚ)] T1.w = 0 := by
  simp [combQK, TowerK.w]
  rfl

example : ![(1 : ℚ)] ≠ 0 := by
  intro h; have := congrFun h 0; simp at this

-- so the regularity hypothesis is needed; and the tower is not regular (`D1/1 = D0`)
example : ¬ IsRegularTowerK T1 := fun h =>
  (IsRegularTowerK.snoc_log_iffK IsRegularTowerK.base one_ne_zero).mp h 0 (by simp)

/-! ## Degenerate bases -/

-- a family containing `0` is not `ℚ`-independent (`hγ` excludes it)
example : ¬ LinearIndependent ℚ ![(0 : ℚ)] := fun h => h.ne_zero 0 (by simp)

/-! ## Repeated factors -/

-- `sumLogsK_split` and sufficiency on `[(1, x), (1, x)]` (`α = 2·Dx/x`, `m = 0`, `z = x²`)
example : sumLogsK B [((1 : ℚ), X), (1, X)] =
    ∑ l, LvlK.cst 0 (γ1 l) * compLogs B co1 l [((1 : ℚ), X), (1, X)] :=
  sumLogsK_split B γ1 co1 _ (hco1' _)

example : B.D 0 + sumLogsK B [((1 : ℚ), X), (1, X)] =
    ((0 : ℤ) : LvlK ℚ 0) * 0 + B.D (X ^ 2) / X ^ 2 := by
  refine b1_systemK_suff B γ1 rfl co1 0 _ 0 0 [] [((1 : ℚ), X), (1, X)] (hco1' _) (by simp [sumLogsK])
    rfl 0 0 (X ^ 2) (by simp [combQK]) (fun l hl => absurd (Fin.fin_one_eq_zero l) hl) ?_
  simp only [compLogs, co1, combQK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hD : B.D (X ^ 2) / X ^ 2 = 2 * (B.D X / X) := by
    rw [show (X ^ 2 : LvlK ℚ 0) = X ^ (2 : ℤ) by norm_cast, D_zpow_div B.D X 2 hX]
    norm_num
  rw [hD]
  simp
  ring

end Risch.S2b.TD
