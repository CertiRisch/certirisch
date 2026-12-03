import Risch.S2b.K1.Target
import Risch.BuildK.Model

/-!
# E1b-S3: `b1TargetK`'s pin at `ℚ` (ADR 0051, S2b-E1b-i′; statement signed off by the lead, 2026-12-02)

`b1TargetK_ofQ`: on a regular `ℚ` tower, at an `η` that is not a log-derivative radical, with
root-sum-free certificates, `b1TargetK` (at `K₀ = ℚ`) and today's `b1Target` agree on `m` and answer
`none` together. At `ℚ` the basis `selBasisK cs` is `[1]` (`selBasisK_ofQ`), so `b1RowsK` has no (B)
rows; its solutions are those of (A), which regularity turns into `spanQ`'s value form
(`ofQ_rows_value`), and back (`ofQ_rows_of_span`); `b1_m_unique` makes the `m` the same.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open Risch.Linear
open scoped Differential

/-- At `ℚ`, `TowerK.theta` is ADR 0006's `Tower.theta`. -/
theorem theta_ofQ : ∀ {n : ℕ} (T : Tower n), TowerK.theta T = Tower.theta T
  | 0, .base => funext fun i => i.elim0
  | _, .snoc T (.log _ _) => by
    funext i
    simp only [TowerK.theta, Tower.theta, theta_ofQ T]
  | _, .snoc T (.exp _) => by
    funext i
    simp only [TowerK.theta, Tower.theta, theta_ofQ T]

/-- At `ℚ`, the basis of the coefficients' span is `[1]`. -/
theorem selBasisK_ofQ (cs : List ℚ) : selBasisK cs = [1] := by
  obtain ⟨rest, hB, -, hli, -⟩ := selBasisK_spec cs
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_self] at hle
  rw [hB] at hle ⊢
  cases rest with
  | nil => rfl
  | cons a t => simp at hle

/-- `D` of `m·v`, `m ∈ ℚ`. -/
theorem D_ratCast_mul {j : ℕ} (T : Tower j) (m : ℚ) (v : Lvl j) :
    T.D ((m : Lvl j) * v) = (m : Lvl j) * T.D v := by
  let _ : Differential (Lvl j) := ⟨T.D⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show T.D ((m : ℚ) : Lvl j) = 0 from Run.deriv_ratCast (L := Lvl j) _, MulZeroClass.mul_zero,
    add_zero]

/-- The sum over the basis `[1]`. -/
theorem sum_one_ofQ {j : ℕ} (f : Fin [(1 : ℚ)].length → Lvl j) :
    ∑ l, LvlK.cst j ([(1 : ℚ)].get l) * f l = f ⟨0, by simp⟩ := by
  rw [Finset.sum_eq_single (⟨0, by simp⟩ : Fin [(1 : ℚ)].length)
    (fun l _ hl => absurd (Fin.ext (by have h : (l : ℕ) < 1 := l.2; show (l : ℕ) = 0; omega)) hl) (by simp)]
  simp

/-- **`b1RowsK`'s solutions at `ℚ` give `spanQ`'s value form** (the basis is `[1]`, so only (A)
remains; regularity turns its derivative form into the value form). -/
theorem ofQ_rows_value {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (cs B : List ℚ)
    (hB : B = [1]) (vη vα : Lvl j) (Lη Lα : List (ℚ × Lvl j))
    (sol : Fin (1 + B.length * j) → ℚ)
    (hrows : ∀ row ∈ b1RowsK T cs B vη vα Lη Lα,
      ∑ k : Fin (1 + B.length * j), sol k * row k.castSucc = row (Fin.last _)) :
    ∃ (r : Fin j → ℚ) (q : ℚ),
      vα - ((sol ⟨0, by omega⟩ : ℚ) : Lvl j) * vη + combQ r T.theta = (q : Lvl j) := by
  subst hB
  obtain ⟨hA, -⟩ := b1RowsK_AB T cs [1] vη vα Lη Lα sol hrows
  set m : ℚ := sol ⟨0, by omega⟩
  set r := rOfSol sol ⟨0, by simp⟩
  have hA' : T.D vα - (m : Lvl j) * T.D vη = combQK r (TowerK.w T) := by
    rw [hA, sum_one_ofQ]
  have hD : T.D (vα - (m : Lvl j) * vη - combQK r (TowerK.theta T)) = 0 := by
    rw [map_sub, map_sub, D_ratCast_mul, D_combQK, hA']
    simp only [Risch.M2I.D_thetaK]
    exact sub_self _
  obtain ⟨q, hq⟩ := hreg _ hD
  refine ⟨-r, q, ?_⟩
  rw [← hq, combQ_neg, ← theta_ofQ]
  change _ = _ - _ - ∑ i, _
  unfold combQ
  ring

/-- **`spanQ`'s value form gives a solution of `b1RowsK` at `ℚ`**, with the same `m`. -/
theorem ofQ_rows_of_span {j : ℕ} (T : Tower j) (cs B : List ℚ) (hB : B = [1]) (vη vα : Lvl j)
    (Lη Lα : List (ℚ × Lvl j)) (c : Fin (j + 2) → ℚ)
    (hc : combQ c (Fin.cons vη (Fin.snoc T.theta 1) : Fin (j + 2) → Lvl j) = vα) :
    ∃ sol : Fin (1 + B.length * j) → ℚ, sol ⟨0, by omega⟩ = c 0 ∧
      ∀ row ∈ b1RowsK T cs B vη vα Lη Lα,
        ∑ k : Fin (1 + B.length * j), sol k * row k.castSucc = row (Fin.last _) := by
  subst hB
  have hlen : ∀ k : Fin (1 + [(1 : ℚ)].length * j), (k : ℕ) < j + 2 := fun k => by
    have := k.2; simp only [List.length_singleton, one_mul] at this; omega
  refine ⟨fun k => c ⟨k, hlen k⟩, rfl, b1RowsK_of_AB T cs [1] vη vα Lη Lα _ ?_ ?_⟩
  · rw [sum_one_ofQ]
    have hr : rOfSol (fun k : Fin (1 + [(1 : ℚ)].length * j) => c ⟨k, hlen k⟩) ⟨0, by simp⟩ =
        fun i : Fin j => c i.castSucc.succ := by
      funext i
      simp only [rOfSol]
      congr 1
      ext
      simp
      omega
    have hw : combQK (fun i : Fin j => c i.castSucc.succ) (TowerK.w T) =
        combQ (fun i : Fin j => c i.castSucc.succ) (fun i => T.D (T.theta i)) := by
      have : TowerK.w T = fun i => T.D (Tower.theta T i) :=
        funext fun i => by rw [← Risch.M2I.D_thetaK, theta_ofQ]
      rw [this]; rfl
    rw [hr, hw]
    show T.D vα - ((c 0 : ℚ) : Lvl j) * T.D vη = _
    rw [← hc, Risch.B1.combQ_cons_snoc, map_add, map_add, D_ratCast_mul, D_combQ,
      show T.D ((c (Fin.last _) : ℚ) : Lvl j) = 0 by
        let _ : Differential (Lvl j) := ⟨T.D⟩; exact Run.deriv_ratCast (L := Lvl j) _]
    ring
  · intro l hl
    exact absurd (Fin.ext (by simp) : l = 0) (fun h => hl (by rw [h]; rfl))

/-- A value form makes `spanQ` answer (`b1_no_of_spanQ_none`'s step). -/
theorem spanQ_ne_none_of_value {j : ℕ} (T : Tower j) (vη vα : Lvl j) (m : ℚ) (r : Fin j → ℚ) (q : ℚ)
    (hrq : vα - (m : Lvl j) * vη + combQ r T.theta = (q : Lvl j))
    (h : spanQ (Fin.cons vη (Fin.snoc T.theta 1) : Fin (j + 2) → Lvl j) vα = none) : False := by
  apply (spanQ_spec _ vα).2 h (Fin.cons m (Fin.snoc (-r) q))
  rw [Risch.B1.combQ_cons_snoc]
  have hl : (Fin.cons m (Fin.snoc (-r) q) : Fin (j + 2) → ℚ) (Fin.last (j + 1)) = q := by
    rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  have hr : combQ (fun i => (Fin.cons m (Fin.snoc (-r) q) : Fin (j + 2) → ℚ) i.castSucc.succ)
      T.theta = -combQ r T.theta := by
    simp only [Fin.cons_succ, Fin.snoc_castSucc]; exact combQ_neg r T.theta
  rw [hl, hr, Fin.cons_zero]
  linear_combination -hrq

/-- `spanQ`'s combination in value form (`b1_no_of_m_not_int`'s step). -/
theorem value_of_combQ {j : ℕ} (T : Tower j) (vη vα : Lvl j) (c : Fin (j + 2) → ℚ)
    (hc : combQ c (Fin.cons vη (Fin.snoc T.theta 1) : Fin (j + 2) → Lvl j) = vα) :
    vα - ((c 0 : ℚ) : Lvl j) * vη + combQ (fun i => -c i.castSucc.succ) T.theta =
      ((c (Fin.last _) : ℚ) : Lvl j) := by
  rw [← hc, Risch.B1.combQ_cons_snoc, show (fun i => -c i.castSucc.succ) =
    -(fun i : Fin j => c i.castSucc.succ) from rfl, combQ_neg]
  ring

attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **E1b-S3. `b1TargetK`'s pin at `ℚ`, under uniqueness:** on a regular `ℚ` tower, at an `η` that is
not a log-derivative radical, with root-sum-free certificates, `b1TargetK` and today's `b1Target`
agree on the exponent `m`, and both answer `none` together. -/
theorem b1TargetK_ofQ {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) :
    (b1TargetK (K₀ := ℚ) T cη.toK cα.toK).isNone = (Risch.B1.b1Target T cη cα).isNone ∧
      ((b1TargetK (K₀ := ℚ) T cη.toK cα.toK).map (·.1)) = ((Risch.B1.b1Target T cη cα).map (·.1)) := by
  obtain ⟨hLη, hη⟩ := Risch.B1.cert_eq hcη hrη
  unfold b1TargetK Risch.B1.b1Target
  simp only
  cases hs : spanQ (Fin.cons cη.v (Fin.snoc T.theta 1) : Fin (j + 2) → Lvl j) cα.v with
  | none =>
    split
    · simp
    · next x hx =>
      exfalso
      obtain ⟨r, q, hrq⟩ := ofQ_rows_value T hreg _ _ (selBasisK_ofQ _) _ _ _ _ _ (rows_sol _ x hx)
      exact spanQ_ne_none_of_value T _ _ _ r q hrq hs
  | some c =>
    have hc := (spanQ_spec _ _).1 c hs
    split
    · next y hy =>
      exfalso
      obtain ⟨sol, -, hsol⟩ := ofQ_rows_of_span T _ _ (selBasisK_ofQ _) _ _ cη.logs cα.logs c hc
      exact solveArr_inr' hy (rows_conv _ sol hsol)
    · next x hx =>
      obtain ⟨r, q, hrq⟩ := ofQ_rows_value T hreg _ _ (selBasisK_ofQ _) _ _ _ _ _ (rows_sol _ x hx)
      have hm := Risch.B1.b1_m_unique T η cη.v cη.logs hLη hη hηr cα.v _ (c 0) r _ q _ hrq
        (value_of_combQ T _ _ c hc)
      rw [hm]
      by_cases hd : (c 0).den = 1 <;> simp [hd]

end Risch.S2b.E1b
