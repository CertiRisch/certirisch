import Risch.S2b.K1.Basis
import Risch.B1.NoRoot
import Risch.Const.IntCheckK

/-!
# E1b-S2: `b1TargetK`'s target (ADR 0051, S2b-E1b; statement signed off by the lead, 2026-12-02)

`b1TargetK_some`: a solution `α = m'·η + Dz/z` gives `m' = m`, `0 < N`, `u ≠ 0` and `z^N = c·u` for a
constant `c ∈ K₀*`, where `b1TargetK = some (m, N, u)`. The port of `Risch/QLog/B1.lean`'s
`b1Target_some_spec` to the stacked system over `K₀`: the solution of the rows (`flatQS_spec`) solves
(A) and (B) (`b1RowsK_AB`); necessity (`b1_systemK`) and the uniqueness of `m` and `r` make it the
solution of `z`, so (C) holds; then `Du/u = N·Dz/z` and regularity give the constant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open Risch.Linear Matrix
open scoped Differential

/-! ## Sums over the blocks `1 + l·n + i` -/

theorem sum_range_blocks {G : Type*} [AddCommMonoid G] (n : ℕ) (f : ℕ → G) :
    ∀ L : ℕ, ∑ k ∈ Finset.range (L * n), f k =
      ∑ q ∈ Finset.range L, ∑ i ∈ Finset.range n, f (q * n + i)
  | 0 => by simp
  | L + 1 => by
    rw [Finset.sum_range_succ, ← sum_range_blocks n f L, Nat.succ_mul, Finset.sum_range_add]

theorem sum_fin_blocks {G : Type*} [AddCommMonoid G] (L n : ℕ) (f : ℕ → G) :
    ∑ k : Fin (1 + L * n), f k = f 0 + ∑ q : Fin L, ∑ i : Fin n, f (1 + q * n + i) := by
  rw [Fin.sum_univ_eq_sum_range f, add_comm 1, Finset.sum_range_succ',
    sum_range_blocks n (fun k => f (k + 1)) L, add_comm (f 0)]
  congr 1
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ring

theorem blk_div {n q i : ℕ} (hi : i < n) : (1 + q * n + i - 1) / n = q ∧ (1 + q * n + i - 1) % n = i := by
  have e : 1 + q * n + i - 1 = i + q * n := by omega
  rw [e]
  exact ⟨by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add],
    by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]⟩

theorem blk_lt {L n : ℕ} (l : Fin L) (i : Fin n) : 1 + (l : ℕ) * n + i < 1 + L * n := by
  have : (l : ℕ) * n + i < L * n :=
    calc (l : ℕ) * n + i < l * n + n := by have := i.2; omega
      _ = (l + 1) * n := by ring
      _ ≤ L * n := Nat.mul_le_mul_right _ l.2
  omega

/-- `r_{l,i}` of the stacked system's solution (index `1 + l·n + i`, as in `b1RowsK`). -/
def rOfSol {L n : ℕ} (sol : Fin (1 + L * n) → ℚ) (l : Fin L) (i : Fin n) : ℚ :=
  sol ⟨1 + l * n + i, blk_lt l i⟩

/-! ## `solveArr` on stacked rows -/

/-- An `inl` of `solveArr` on rows solves every row. -/
theorem rows_sol {M : ℕ} (rows : List (Fin (M + 1) → ℚ)) (x : Array ℚ)
    (h : solveArr rows.length M ((rows.map fun row => Array.ofFn fun k : Fin M => row k.castSucc).toArray)
      ((rows.map fun row => row (Fin.last M)).toArray) = .inl x) :
    ∀ row ∈ rows, ∑ k : Fin M, Arr.toVec M x k * row k.castSucc = row (Fin.last M) := by
  have hs := solveArr_inl' h
  intro row hrow
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
  have := congrFun hs i
  simp only [mulVec, dotProduct] at this
  rw [show Arr.toVec rows.length ((rows.map fun row => row (Fin.last M)).toArray) i =
      rows.get i (Fin.last M) by
    simp [Arr.toVec, Array.getD_eq_getD_getElem?, List.get_eq_getElem]] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  congr 1
  simp [Arr.toMatrix, Array.getD_eq_getD_getElem?, List.get_eq_getElem]

/-- Conversely, a vector solving every row solves `solveArr`'s system. -/
theorem rows_conv {M : ℕ} (rows : List (Fin (M + 1) → ℚ)) (sol : Fin M → ℚ)
    (h : ∀ row ∈ rows, ∑ k : Fin M, sol k * row k.castSucc = row (Fin.last M)) :
    ∃ x, Arr.toMatrix rows.length M
        ((rows.map fun row => Array.ofFn fun k : Fin M => row k.castSucc).toArray) *ᵥ x =
      Arr.toVec rows.length ((rows.map fun row => row (Fin.last M)).toArray) := by
  refine ⟨sol, funext fun i => ?_⟩
  have := h (rows.get i) (List.mem_iff_get.mpr ⟨i, rfl⟩)
  simp only [mulVec, dotProduct]
  rw [show Arr.toVec rows.length ((rows.map fun row => row (Fin.last M)).toArray) i =
      rows.get i (Fin.last M) by
    simp [Arr.toVec, Array.getD_eq_getD_getElem?, List.get_eq_getElem]]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  congr 1
  simp [Arr.toMatrix, Array.getD_eq_getD_getElem?, List.get_eq_getElem]

section Rows
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

/-- A solution of every row of `flatQS` of `snoc g f` combines `g` to `f`. -/
theorem comb_of_rows {n M : ℕ} (g : Fin M → LvlK K₀ n) (f : LvlK K₀ n) (sol : Fin M → ℚ)
    (h : ∀ row ∈ flatQS n (Fin.snoc g f : Fin (M + 1) → LvlK K₀ n),
      ∑ k : Fin M, sol k * row k.castSucc = row (Fin.last M)) :
    combQK sol g = f := by
  have h4 := (flatQS_spec n (Fin.snoc g f : Fin (M + 1) → LvlK K₀ n) (Fin.snoc sol (-1))).mpr
    (fun row hrow => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h row hrow]; ring)
  rw [combQK_snocS, Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h4
  exact h4

/-- `b1RowsK`'s family (A). -/
def famAK {n : ℕ} (T : TowerK K₀ n) (B : List K₀) (vη : LvlK K₀ n) :
    Fin (1 + B.length * n) → LvlK K₀ n := fun k =>
  if (k : ℕ) = 0 then T.D vη else
    let q := ((k : ℕ) - 1) / n
    let i := ((k : ℕ) - 1) % n
    if h : q < B.length ∧ i < n then LvlK.cst n (B.get ⟨q, h.1⟩) * T.w ⟨i, h.2⟩ else 0

/-- `b1RowsK`'s family (B) at `l`. -/
def famBK {n : ℕ} (T : TowerK K₀ n) (cs B : List K₀) (Lη : List (K₀ × LvlK K₀ n))
    (l : Fin B.length) : Fin (1 + B.length * n) → LvlK K₀ n := fun k =>
  if (k : ℕ) = 0 then compB T cs B l Lη else
    let q := ((k : ℕ) - 1) / n
    let i := ((k : ℕ) - 1) % n
    if h : q = (l : ℕ) ∧ i < n then -T.w ⟨i, h.2⟩ else 0

theorem b1RowsK_eq {n : ℕ} (T : TowerK K₀ n) (cs B : List K₀) (vη vα : LvlK K₀ n)
    (Lη Lα : List (K₀ × LvlK K₀ n)) :
    b1RowsK T cs B vη vα Lη Lα = flatQS n (Fin.snoc (famAK T B vη) (T.D vα)) ++
      ((List.finRange B.length).filter (fun l : Fin B.length => decide (l.val ≠ 0))).flatMap
        fun l => flatQS n (Fin.snoc (famBK T cs B Lη l) (compB T cs B l Lα)) := rfl

theorem famAK_blk {n : ℕ} (T : TowerK K₀ n) (B : List K₀) (vη : LvlK K₀ n) (q : Fin B.length)
    (i : Fin n) : famAK T B vη ⟨1 + q * n + i, blk_lt q i⟩ = LvlK.cst n (B.get q) * T.w i := by
  obtain ⟨h1, h2⟩ := blk_div (q := q) i.2
  unfold famAK
  rw [ite_eq_right (by simp)]
  simp only
  rw [dite_eq_left (by rw [h1, h2]; exact ⟨q.2, i.2⟩)]
  congr 3
  exact Fin.ext h1

theorem famBK_blk {n : ℕ} (T : TowerK K₀ n) (cs B : List K₀) (Lη : List (K₀ × LvlK K₀ n))
    (l q : Fin B.length) (i : Fin n) :
    famBK T cs B Lη l ⟨1 + q * n + i, blk_lt q i⟩ = if q = l then -T.w i else 0 := by
  obtain ⟨h1, h2⟩ := blk_div (q := q) i.2
  unfold famBK
  rw [ite_eq_right (by simp)]
  simp only
  by_cases hq : q = l
  · rw [ite_eq_left hq, dite_eq_left (by rw [h1, h2]; exact ⟨congrArg Fin.val hq, i.2⟩)]
    congr 2
    exact Fin.ext h2
  · rw [ite_eq_right hq, dite_eq_right (by rw [h1]; exact fun h => hq (Fin.ext h.1))]

/-- A `combQK` over `1 + L·n` unknowns, by blocks. -/
theorem combQK_blocks {n L : ℕ} (sol : Fin (1 + L * n) → ℚ) (g : Fin (1 + L * n) → LvlK K₀ n) :
    combQK sol g = (sol ⟨0, by omega⟩ : LvlK K₀ n) * g ⟨0, by omega⟩ +
      ∑ q : Fin L, ∑ i : Fin n, (rOfSol sol q i : LvlK K₀ n) * g ⟨1 + q * n + i, blk_lt q i⟩ := by
  let F : ℕ → LvlK K₀ n := fun k =>
    if h : k < 1 + L * n then (sol ⟨k, h⟩ : LvlK K₀ n) * g ⟨k, h⟩ else 0
  have e : combQK sol g = ∑ k : Fin (1 + L * n), F k := by
    unfold combQK
    exact Finset.sum_congr rfl fun k _ => by simp only [F, dite_eq_left k.2]
  rw [e, sum_fin_blocks]
  simp only [F, dite_eq_left (show 0 < 1 + L * n by omega)]
  congr 1
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left (blk_lt q i)]
  rfl

/-- **The rows of `b1RowsK` give (A) and (B)** with `m := sol 0` and `r_{l,i} := sol (1 + l·n + i)`. -/
theorem b1RowsK_AB {n : ℕ} (T : TowerK K₀ n) (cs B : List K₀) (vη vα : LvlK K₀ n)
    (Lη Lα : List (K₀ × LvlK K₀ n)) (sol : Fin (1 + B.length * n) → ℚ)
    (hrows : ∀ row ∈ b1RowsK T cs B vη vα Lη Lα,
      ∑ k : Fin (1 + B.length * n), sol k * row k.castSucc = row (Fin.last _)) :
    T.D vα - ((sol ⟨0, by omega⟩ : ℚ) : LvlK K₀ n) * T.D vη =
        ∑ l, LvlK.cst n (B.get l) * combQK (rOfSol sol l) T.w ∧
      ∀ l : Fin B.length, (l : ℕ) ≠ 0 →
        compB T cs B l Lα - ((sol ⟨0, by omega⟩ : ℚ) : LvlK K₀ n) * compB T cs B l Lη +
          combQK (rOfSol sol l) T.w = 0 := by
  rw [b1RowsK_eq] at hrows
  constructor
  · have hA := comb_of_rows _ _ sol fun row hrow => hrows row (List.mem_append_left _ hrow)
    rw [combQK_blocks] at hA
    have h0 : famAK T B vη ⟨0, by omega⟩ = T.D vη := by simp [famAK]
    rw [h0] at hA
    simp only [famAK_blk] at hA
    rw [← hA]
    have : ∑ q : Fin B.length, ∑ i : Fin n,
        ((rOfSol sol q i : ℚ) : LvlK K₀ n) * (LvlK.cst n (B.get q) * T.w i) =
        ∑ l, LvlK.cst n (B.get l) * combQK (rOfSol sol l) T.w := by
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold combQK
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  · intro l hl
    have hB := comb_of_rows _ _ sol fun row hrow => hrows row (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨l, by simp [hl], hrow⟩))
    rw [combQK_blocks] at hB
    have h0 : famBK T cs B Lη l ⟨0, by omega⟩ = compB T cs B l Lη := by simp [famBK]
    rw [h0] at hB
    simp only [famBK_blk] at hB
    have : ∑ q : Fin B.length, ∑ i : Fin n,
        ((rOfSol sol q i : ℚ) : LvlK K₀ n) * (if q = l then -T.w i else 0) =
        -combQK (rOfSol sol l) T.w := by
      rw [Finset.sum_eq_single l (fun q _ hq => by simp [hq]) (by simp)]
      unfold combQK
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp
    rw [this] at hB
    rw [← hB]; ring

/-- Conversely, a combination `combQK sol g = f` solves every row of `flatQS` of `snoc g f`. -/
theorem rows_of_comb {n M : ℕ} (g : Fin M → LvlK K₀ n) (f : LvlK K₀ n) (sol : Fin M → ℚ)
    (h : combQK sol g = f) :
    ∀ row ∈ flatQS n (Fin.snoc g f : Fin (M + 1) → LvlK K₀ n),
      ∑ k : Fin M, sol k * row k.castSucc = row (Fin.last M) := by
  intro row hrow
  have h4 := (flatQS_spec n (Fin.snoc g f : Fin (M + 1) → LvlK K₀ n) (Fin.snoc sol (-1))).mp
    (by rw [combQK_snocS, h, Rat.cast_neg, Rat.cast_one]; ring) row hrow
  rw [Fin.sum_univ_castSucc] at h4
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h4
  linarith

/-- **The converse of `b1RowsK_AB`:** (A) and (B) with `m := sol 0` and `r_{l,i} := sol (1 + l·n + i)`
give every row of `b1RowsK`. -/
theorem b1RowsK_of_AB {n : ℕ} (T : TowerK K₀ n) (cs B : List K₀) (vη vα : LvlK K₀ n)
    (Lη Lα : List (K₀ × LvlK K₀ n)) (sol : Fin (1 + B.length * n) → ℚ)
    (hA : T.D vα - ((sol ⟨0, by omega⟩ : ℚ) : LvlK K₀ n) * T.D vη =
        ∑ l, LvlK.cst n (B.get l) * combQK (rOfSol sol l) T.w)
    (hB : ∀ l : Fin B.length, (l : ℕ) ≠ 0 →
        compB T cs B l Lα - ((sol ⟨0, by omega⟩ : ℚ) : LvlK K₀ n) * compB T cs B l Lη +
          combQK (rOfSol sol l) T.w = 0) :
    ∀ row ∈ b1RowsK T cs B vη vα Lη Lα,
      ∑ k : Fin (1 + B.length * n), sol k * row k.castSucc = row (Fin.last _) := by
  rw [b1RowsK_eq]
  intro row hrow
  rcases List.mem_append.mp hrow with hrow | hrow
  · refine rows_of_comb _ _ sol ?_ row hrow
    rw [combQK_blocks]
    have h0 : famAK T B vη ⟨0, by omega⟩ = T.D vη := by simp [famAK]
    rw [h0]
    simp only [famAK_blk]
    have : ∑ q : Fin B.length, ∑ i : Fin n,
        ((rOfSol sol q i : ℚ) : LvlK K₀ n) * (LvlK.cst n (B.get q) * T.w i) =
        ∑ l, LvlK.cst n (B.get l) * combQK (rOfSol sol l) T.w := by
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold combQK
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← hA]; ring
  · obtain ⟨l, hl, hrow⟩ := List.mem_flatMap.mp hrow
    have hl0 : (l : ℕ) ≠ 0 := by simpa using hl
    refine rows_of_comb _ _ sol ?_ row hrow
    rw [combQK_blocks]
    have h0 : famBK T cs B Lη l ⟨0, by omega⟩ = compB T cs B l Lη := by simp [famBK]
    rw [h0]
    simp only [famBK_blk]
    have : ∑ q : Fin B.length, ∑ i : Fin n,
        ((rOfSol sol q i : ℚ) : LvlK K₀ n) * (if q = l then -T.w i else 0) =
        -combQK (rOfSol sol l) T.w := by
      rw [Finset.sum_eq_single l (fun q _ hq => by simp [hq]) (by simp)]
      unfold combQK
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp
    rw [this]
    linear_combination -(hB l hl0)

end Rows

/-! ## Products of powers over `K₀` (`logProd`, `sum_e` ported) -/

section Prod
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `∏ hᵢ^{eᵢ}` (`logProd` over `K`). -/
def logProdK {n : ℕ} (ls : List (ℤ × LvlK K n)) : LvlK K n := (ls.map fun p => p.2 ^ p.1).prod

theorem logProdK_spec {n : ℕ} (T : TowerK K n) : ∀ ls : List (ℤ × LvlK K n), (∀ p ∈ ls, p.2 ≠ 0) →
    logProdK ls ≠ 0 ∧
      T.D (logProdK ls) / logProdK ls = (ls.map fun p => (p.1 : LvlK K n) * (T.D p.2 / p.2)).sum
  | [], _ => by
    refine ⟨by simp [logProdK], ?_⟩
    simp [logProdK, show T.D (1 : LvlK K n) = 0 from T.D.map_one_eq_zero]
  | p :: ls, h => by
    let _ : Differential (LvlK K n) := ⟨T.D⟩
    obtain ⟨h0, h1⟩ := logProdK_spec T ls fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : p.2 ≠ 0 := h p List.mem_cons_self
    have hpk : p.2 ^ p.1 ≠ 0 := zpow_ne_zero _ hp
    have he : logProdK (p :: ls) = p.2 ^ p.1 * logProdK ls := by
      simp [logProdK]
    rw [he]
    refine ⟨mul_ne_zero hpk h0, ?_⟩
    have hmul : T.D (p.2 ^ p.1 * logProdK ls) / (p.2 ^ p.1 * logProdK ls) =
        T.D (p.2 ^ p.1) / p.2 ^ p.1 + T.D (logProdK ls) / logProdK ls :=
      Differential.logDeriv_mul _ _ hpk h0
    rw [hmul, h1, D_zpow_div T.D _ _ hp]
    simp

theorem sum_eK {n : ℕ} (T : TowerK K n) (N : ℕ) : ∀ (ls : List (ℚ × LvlK K n)),
    (∀ p ∈ ls, p.1.den ∣ N) →
    ((ls.map fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)).map
      fun p => (p.1 : LvlK K n) * (T.D p.2 / p.2)).sum = (N : LvlK K n) * ratLogsK T ls
  | [], _ => by simp [ratLogsK]
  | p :: ls, h => by
    have ih := sum_eK T N ls fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hc : (((((N : ℚ) * p.1).num : ℤ)) : LvlK K n) = (((N : ℚ) * p.1 : ℚ) : LvlK K n) := by
      rw [show ((((N : ℚ) * p.1).num : ℤ) : LvlK K n) = (((((N : ℚ) * p.1).num : ℤ) : ℚ) : LvlK K n)
        from (Rat.cast_intCast _).symm, Risch.B1.R2P.e_cast (h p List.mem_cons_self)]
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hc]
    simp only [ratLogsK, List.map_cons, List.sum_cons]
    push_cast; ring

end Prod

/-! ## E1b-S2 -/

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- E1b-S2's argument for a basis `B = 1 :: rest` given as a variable, from a solution `sol` of the
rows of `b1RowsK` and `b1TargetK`'s `m`, `N` and `u` written over `B` and `sol`. -/
theorem b1TargetK_core {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (vη vα : LvlK K₀ j) (Lη Lα : List (K₀ × LvlK K₀ j))
    (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (cs B rest : List K₀) (hB : B = 1 :: rest) (hcs : (Lη ++ Lα).map (fun x => x.1) = cs)
    (hli : LinearIndependent ℚ B.get)
    (hco0 : ∀ c ∈ 1 :: cs, ∑ l, (coordsK cs B c l : K₀) * B.get l = c)
    (sol : Fin (1 + B.length * j) → ℚ)
    (hrows : ∀ row ∈ b1RowsK T cs B vη vα Lη Lα,
      ∑ k : Fin (1 + B.length * j), sol k * row k.castSucc = row (Fin.last _))
    (m : ℤ) (N : ℕ) (u : LvlK K₀ j) (hm : (sol ⟨0, by omega⟩).num = m)
    (hN : Risch.B1.denList ((List.ofFn fun i : Fin j =>
        if h : 1 + (i : ℕ) < 1 + B.length * j then sol ⟨1 + i, h⟩ else 0) ++
      Lα.map (fun p => if h : 0 < B.length then coordsK cs B p.1 ⟨0, h⟩ else 0) ++
      Lη.map (fun p => sol ⟨0, by omega⟩ *
        if h : 0 < B.length then coordsK cs B p.1 ⟨0, h⟩ else 0)) = N)
    (hu : (((List.ofFn fun i : Fin j => ((((N : ℚ) *
          (if h : 1 + (i : ℕ) < 1 + B.length * j then sol ⟨1 + i, h⟩ else 0)).num), T.rad i)) ++
        Lα.map (fun p => ((((N : ℚ) *
          (if h : 0 < B.length then coordsK cs B p.1 ⟨0, h⟩ else 0)).num), p.2)) ++
        Lη.map (fun p => ((((N : ℚ) * -(sol ⟨0, by omega⟩ *
          (if h : 0 < B.length then coordsK cs B p.1 ⟨0, h⟩ else 0))).num), p.2))).map
          fun p : ℤ × LvlK K₀ j => p.2 ^ p.1).prod = u)
    (m' : ℤ) (z : LvlK K₀ j) (hz : z ≠ 0) (hsol : α = (m' : LvlK K₀ j) * η + T.D z / z) :
    m' = m ∧ 0 < N ∧ u ≠ 0 ∧ ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst j c * u := by
  subst hB
  let γ : Fin (rest.length + 1) → K₀ := (1 :: rest).get
  let co : K₀ → Fin (rest.length + 1) → ℚ := coordsK cs (1 :: rest)
  have hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K₀) * γ l := fun p hp =>
    (hco0 p.1 (List.mem_cons_of_mem _ (hcs ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))).symm
  -- necessity
  obtain ⟨r', hA', hB', hC'⟩ := b1_systemK T hreg γ hli rfl co η α vη vα Lη Lα hco
    hLη hLα hη hα m' z hz hsol
  -- the solution of the rows
  obtain ⟨hA, hBr⟩ := b1RowsK_AB T cs (1 :: rest) vη vα Lη Lα sol hrows
  -- (5) uniqueness: `m = m'`, `r = r'`
  have hA'q : T.D vα - (((m' : ℚ)) : LvlK K₀ j) * T.D vη =
      ∑ l, LvlK.cst j (γ l) * combQK (r' l) T.w := by
    rw [Rat.cast_intCast]; exact hA'
  have hB'q : ∀ l : Fin (rest.length + 1), l ≠ 0 → compLogs T co l Lα -
      (((m' : ℚ)) : LvlK K₀ j) * compLogs T co l Lη + combQK (r' l) T.w = 0 := by
    intro l hl; rw [Rat.cast_intCast]; exact hB' l hl
  have hBq : ∀ l : Fin (rest.length + 1), l ≠ 0 → compLogs T co l Lα -
      ((sol ⟨0, by omega⟩ : ℚ) : LvlK K₀ j) * compLogs T co l Lη +
        combQK (rOfSol sol l) T.w = 0 :=
    fun l hl => hBr l (fun h => hl (Fin.ext h))
  have hm0 : sol ⟨0, by omega⟩ = (m' : ℚ) :=
    b1_systemK_m_unique T γ rfl co η vη vα Lη Lα hco hLη hη hηr _ _ (rOfSol sol) r'
      hA hA'q hBq hB'q
  rw [hm0] at hA hBq
  have hr : rOfSol sol = r' :=
    b1_systemK_r_unique T hreg γ hli co vη vα Lη Lα (m' : ℚ) (rOfSol sol) r'
      hA hA'q hBq hB'q
  -- (6) `N`, `u` and `Du/u = N·Dz/z`
  rw [hm0] at hm hN hu
  rw [Rat.num_intCast] at hm
  have hr0 : ∀ i : Fin j, (if h : 1 + (i : ℕ) < 1 + (1 :: rest).length * j then sol ⟨1 + i, h⟩
      else 0) = r' 0 i := by
    intro i
    rw [dite_eq_left (by have := i.2; simp; nlinarith), ← hr]
    simp only [rOfSol]
    congr 2
    simp
  have hc0 : ∀ c : K₀, (if h : 0 < (1 :: rest).length then coordsK cs (1 :: rest) c ⟨0, h⟩
      else 0) = co c 0 := fun c => dite_eq_left (by simp)
  simp only [hr0, hc0] at hN hu
  let LL : List (ℚ × LvlK K₀ j) := List.ofFn (fun i => (r' 0 i, T.rad i)) ++
    Lα.map (fun p => (co p.1 0, p.2)) ++ Lη.map (fun p => (-((m' : ℚ) * co p.1 0), p.2))
  have hdiv : ∀ p ∈ LL, p.1.den ∣ N := by
    intro p hp
    rw [← hN]
    simp only [LL, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact Risch.B1.R2P.den_dvd_denList _ _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact Risch.B1.R2P.den_dvd_denList _ _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      show (-((m' : ℚ) * _)).den ∣ _
      rw [Rat.neg_den]
      exact Risch.B1.R2P.den_dvd_denList _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have hLL : ∀ p ∈ LL, p.2 ≠ 0 := by
    intro p hp
    simp only [LL, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact (TowerK.rad_spec T i).1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hLα q hq
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hLη q hq
  have hulist : logProdK (LL.map fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)) = u := by
    rw [← hu]
    simp only [LL, logProdK, List.map_append, List.map_ofFn, List.map_map]
    rfl
  obtain ⟨hu0, hDu⟩ := logProdK_spec T (LL.map fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)) (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hLL q hq)
  rw [hulist, sum_eK T N LL hdiv] at hDu
  rw [hulist] at hu0
  have hkey : ratLogsK T LL = T.D z / z := by
    have e3 : Lη.map (fun p => (-((m' : ℚ) * co p.1 0), p.2)) =
        Lη.map (fun p => (-(m' : ℚ) * co p.1 0, p.2)) := by simp [neg_mul]
    simp only [LL, ratLogsK_append, ratLogsK_rad, e3, ratLogsK_map_comp]
    rw [show ratLogsK T (Lα.map fun p => (co p.1 0, p.2)) = compLogs T co 0 Lα from
      (compLogs_eq T co 0 Lα).symm, ← hC']
    push_cast; ring
  rw [hkey] at hDu
  -- (7) `D(z^N/u) = 0`: a constant
  have hN0 : 0 < N := hN ▸ Risch.B1.R2P.denList_pos _
  let _ : Differential (LvlK K₀ j) := ⟨T.D⟩
  have hzN : z ^ N ≠ 0 := pow_ne_zero _ hz
  have hyu : z ^ N / u * u = z ^ N := div_mul_cancel₀ _ hu0
  have hDzN : T.D (z ^ N) = (N : LvlK K₀ j) * (T.D z / z) * z ^ N := by
    have h1 := Differential.logDeriv_pow N z
    unfold Differential.logDeriv at h1
    change T.D (z ^ N) / z ^ N = (N : LvlK K₀ j) * (T.D z / z) at h1
    rw [← h1, div_mul_cancel₀ _ hzN]
  have hDu' : T.D u = (N : LvlK K₀ j) * (T.D z / z) * u := by rw [← hDu, div_mul_cancel₀ _ hu0]
  have hDy : T.D (z ^ N / u) = 0 := by
    have h1 := congrArg T.D hyu
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDzN, hDu'] at h1
    have h2 : u * T.D (z ^ N / u) = 0 := by
      linear_combination h1 - ((N : LvlK K₀ j) * (T.D z / z)) * hyu
    exact (mul_eq_zero.mp h2).resolve_left hu0
  obtain ⟨c, hc⟩ := hreg _ hDy
  refine ⟨hm, hN0, hu0, c, fun hc0 => ?_, ?_⟩
  · rw [hc0, map_zero] at hc
    exact div_ne_zero hzN hu0 hc
  · rw [← hc, hyu]


/-- **E1b-S2. `b1TargetK`'s target:** a solution `α = m·η + Dz/z` gives `z'` with `z'^N = c·u`
for a constant `c ∈ K₀*`, where `b1TargetK = some (m, N, u)` (so `nthRootCK`'s `none` is a no,
with E1b-S4). -/
theorem b1TargetK_some {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : LvlK K₀ j)
    (h : b1TargetK T cη cα = some (m, N, u)) (m' : ℤ) (z : LvlK K₀ j) (hz : z ≠ 0)
    (hsol : α = (m' : LvlK K₀ j) * η + T.D z / z) :
    m' = m ∧ 0 < N ∧ u ≠ 0 ∧ ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst j c * u := by
  -- the certificates, root-sum-free
  obtain ⟨hlη, -, hη⟩ := (checkTowerIntegralK_iff T η cη).mp hcη
  obtain ⟨hlα, -, hα⟩ := (checkTowerIntegralK_iff T α cα).mp hcα
  rw [hrη, List.map_nil, List.sum_nil, add_zero] at hη
  rw [hrα, List.map_nil, List.sum_nil, add_zero] at hα
  -- the basis and the solution of the rows
  obtain ⟨rest, hB, -, hli, -⟩ := selBasisK_spec ((cη.logs ++ cα.logs).map (·.1))
  unfold b1TargetK at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  rename_i x hx
  split at h
  · exact absurd h (by simp)
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hm, hN, hu⟩ := h
  rw [hN] at hu
  exact b1TargetK_core T hreg η α hηr cη.v cα.v cη.logs cα.logs (fun p hp => (hlη p hp).2)
    (fun p hp => (hlα p hp).2) hη hα _ _ rest hB rfl hli (coordsK_spec _) _ (rows_sol _ x hx)
    m N u hm hN hu m' z hz hsol

/-- E1b-S1's argument for a basis `B = 1 :: rest` given as a variable: a solution
`α = m·η + Dz/z` gives a solution of the rows of `b1RowsK` with `sol 0 = m`, and every solution of
the rows has `sol 0 = m`. -/
theorem b1TargetK_none_core {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (vη vα : LvlK K₀ j) (Lη Lα : List (K₀ × LvlK K₀ j))
    (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (cs B rest : List K₀) (hB : B = 1 :: rest) (hcs : (Lη ++ Lα).map (fun x => x.1) = cs)
    (hli : LinearIndependent ℚ B.get)
    (hco0 : ∀ c ∈ 1 :: cs, ∑ l, (coordsK cs B c l : K₀) * B.get l = c)
    (m : ℤ) (z : LvlK K₀ j) (hz : z ≠ 0) (hsol : α = (m : LvlK K₀ j) * η + T.D z / z) :
    (∃ sol : Fin (1 + B.length * j) → ℚ, ∀ row ∈ b1RowsK T cs B vη vα Lη Lα,
      ∑ k : Fin (1 + B.length * j), sol k * row k.castSucc = row (Fin.last _)) ∧
    ∀ sol : Fin (1 + B.length * j) → ℚ, (∀ row ∈ b1RowsK T cs B vη vα Lη Lα,
      ∑ k : Fin (1 + B.length * j), sol k * row k.castSucc = row (Fin.last _)) →
      sol ⟨0, by omega⟩ = (m : ℚ) := by
  subst hB
  let γ : Fin (rest.length + 1) → K₀ := (1 :: rest).get
  let co : K₀ → Fin (rest.length + 1) → ℚ := coordsK cs (1 :: rest)
  have hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K₀) * γ l := fun p hp =>
    (hco0 p.1 (List.mem_cons_of_mem _ (hcs ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))).symm
  -- necessity
  obtain ⟨r', hA', hB', -⟩ := b1_systemK T hreg γ hli rfl co η α vη vα Lη Lα hco
    hLη hLα hη hα m z hz hsol
  have hA'q : T.D vα - (((m : ℚ)) : LvlK K₀ j) * T.D vη =
      ∑ l, LvlK.cst j (γ l) * combQK (r' l) T.w := by
    rw [Rat.cast_intCast]; exact hA'
  have hB'q : ∀ l : Fin (rest.length + 1), l ≠ 0 → compLogs T co l Lα -
      (((m : ℚ)) : LvlK K₀ j) * compLogs T co l Lη + combQK (r' l) T.w = 0 := by
    intro l hl; rw [Rat.cast_intCast]; exact hB' l hl
  refine ⟨?_, fun sol hrows => ?_⟩
  · -- the solution `(m, r')` of the rows
    let L := (1 :: rest).length
    let sol : Fin (1 + L * j) → ℚ := fun k =>
      if (k : ℕ) = 0 then (m : ℚ) else
        if h : ((k : ℕ) - 1) / j < L ∧ ((k : ℕ) - 1) % j < j then
          r' ⟨((k : ℕ) - 1) / j, h.1⟩ ⟨((k : ℕ) - 1) % j, h.2⟩ else 0
    have hs0 : sol ⟨0, by omega⟩ = (m : ℚ) := by simp [sol]
    have hsr : rOfSol sol = r' := by
      funext l i
      obtain ⟨h1, h2⟩ := blk_div (q := l) i.2
      simp only [rOfSol, sol]
      rw [ite_eq_right (by omega), dite_eq_left (by rw [h1, h2]; exact ⟨l.2, i.2⟩)]
      congr 1
      · exact Fin.ext h1
      · exact Fin.ext h2
    refine ⟨sol, b1RowsK_of_AB T cs (1 :: rest) vη vα Lη Lα sol ?_ ?_⟩
    · rw [hs0, hsr]; exact hA'q
    · intro l hl
      rw [hs0, hsr]
      exact hB'q l (fun h => hl (congrArg Fin.val h))
  · -- uniqueness of `m`
    obtain ⟨hA, hBr⟩ := b1RowsK_AB T cs (1 :: rest) vη vα Lη Lα sol hrows
    have hBq : ∀ l : Fin (rest.length + 1), l ≠ 0 → compLogs T co l Lα -
        ((sol ⟨0, by omega⟩ : ℚ) : LvlK K₀ j) * compLogs T co l Lη +
          combQK (rOfSol sol l) T.w = 0 :=
      fun l hl => hBr l (fun h => hl (Fin.ext h))
    exact b1_systemK_m_unique T γ rfl co η vη vα Lη Lα hco hLη hη hηr _ _ (rOfSol sol) r'
      hA hA'q hBq hB'q

/-- **E1b-S1. `b1TargetK`'s `none` is a correct no**, on root-sum-free checked certificates, on a
regular tower, at an `η` that is not a log-derivative radical. -/
theorem b1TargetK_none {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1TargetK T cη cα = none) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  let _ : Differential (LvlK K₀ j) := ⟨T.D⟩
  rintro ⟨m, z, hz, hsol⟩
  -- the certificates, root-sum-free
  obtain ⟨hlη, -, hη⟩ := (checkTowerIntegralK_iff T η cη).mp hcη
  obtain ⟨hlα, -, hα⟩ := (checkTowerIntegralK_iff T α cα).mp hcα
  rw [hrη, List.map_nil, List.sum_nil, add_zero] at hη
  rw [hrα, List.map_nil, List.sum_nil, add_zero] at hα
  obtain ⟨rest, hB, -, hli, -⟩ := selBasisK_spec ((cη.logs ++ cα.logs).map (·.1))
  obtain ⟨⟨sol, hrows⟩, huniq⟩ := b1TargetK_none_core T hreg η α hηr cη.v cα.v cη.logs cα.logs
    (fun p hp => (hlη p hp).2) (fun p hp => (hlα p hp).2) hη hα _ _ rest hB rfl hli
    (coordsK_spec _) m z hz hsol
  unfold b1TargetK at h
  dsimp only at h
  split at h
  · rename_i y hy
    exact solveArr_inr' hy (rows_conv _ sol hrows)
  rename_i x hx
  have hx0 := huniq _ (rows_sol _ x hx)
  split at h
  · rename_i hden
    exact hden (by rw [hx0]; rfl)
  · exact absurd h (by simp)

end Risch.S2b.E1b
