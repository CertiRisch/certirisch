import Risch.Sqrt.Defs

/-!
# ADR 0016 S1: the source check (Q2)

In a realization, `valMQ R u = Σ_n ev(uₙ)·y_n` is a ring map on the multiquadratic algebra
(`y_a·y_b = ev(R_{a∧b})·y_{a⊕b}`, from `yᵢ² = ev Pᵢ`), so `toMQ`'s value is the source's value by
induction; the inverse case uses `mqInv?`'s checked `u·v = 1`. Hence **Q2**: with `checkSrcQ`, the
source is `Σ_S ev(c_S)·y_S`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

lemma list_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma list_prod_range {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

lemma mqGet_map_range (N : ℕ) (f : ℕ → Lvl 0) (n : ℕ) :
    mqGet ((List.range N).map f) n = if n < N then f n else 0 := by
  unfold mqGet
  by_cases h : n < N <;> simp [h, List.getD_eq_getElem?_getD]

variable {inp : SqInput} (R : SqRealization inp C L)

/-- The value of an element of the multiquadratic algebra in a realization. -/
noncomputable def SqRealization.valMQ (u : List (Lvl 0)) : L :=
  ((List.range (2 ^ inp.P.length)).map fun n => R.ev (mqGet u n) * R.yS n).sum

lemma SqRealization.yS_zero : R.yS 0 = 1 := by
  unfold SqRealization.yS
  simp

lemma SqRealization.yS_two_pow {i : ℕ} (hi : i < inp.P.length) : R.yS (2 ^ i) = R.y i := by
  unfold SqRealization.yS
  have : ∀ j ∈ List.range inp.P.length,
      (if (2 ^ i).testBit j then R.y j else 1) = if j = i then R.y i else 1 := by
    intro j _
    rw [Nat.testBit_two_pow]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [List.map_congr_left this, list_prod_range, Finset.prod_ite_eq']
  simp [hi]

/-- `y_a·y_b = ev(R_{a∧b})·y_{a⊕b}`. -/
lemma SqRealization.yS_mul (a b : ℕ) :
    R.yS a * R.yS b = R.ev (radProd inp.P (a &&& b)) * R.yS (a ^^^ b) := by
  unfold SqRealization.yS radProd
  rw [← List.prod_map_mul, map_list_prod, List.map_map, ← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i < inp.P.length := List.mem_range.mp hi
  simp only [Function.comp_apply, Nat.testBit_and, Nat.testBit_xor]
  have hr : R.y i * R.y i = R.ev (inp.P[i]?.getD 1) := by
    rw [← sq, R.rad i hi']; simp [List.getD_eq_getElem?_getD]
  cases a.testBit i <;> cases b.testBit i <;> simp [hr]

lemma SqRealization.valMQ_mul (u v : List (Lvl 0)) :
    R.valMQ (mqMul inp.P u v) = R.valMQ u * R.valMQ v := by
  unfold SqRealization.valMQ mqMul
  simp only [list_sum_range]
  rw [Finset.sum_mul_sum]
  set N := 2 ^ inp.P.length
  rw [Finset.sum_congr rfl fun n hn => by
    rw [mqGet_map_range, ite_eq_left (Finset.mem_range.mp hn)]]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have haN : a < N := Finset.mem_range.mp ha
  refine Finset.sum_nbij' (fun n => a ^^^ n) (fun b => a ^^^ b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_range.mpr (Nat.xor_lt_two_pow haN (Finset.mem_range.mp hn))
  · intro b hb
    exact Finset.mem_range.mpr (Nat.xor_lt_two_pow haN (Finset.mem_range.mp hb))
  · intro n _; simp [← Nat.xor_assoc]
  · intro b _; simp [← Nat.xor_assoc]
  · intro n _
    have h := R.yS_mul a (a ^^^ n)
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h
    simp only [map_mul]
    linear_combination (R.ev (mqGet u a) * R.ev (mqGet v (a ^^^ n))) * h.symm

lemma SqRealization.valMQ_const (c : Lvl 0) : R.valMQ (mqConst inp.P c) = R.ev c := by
  unfold SqRealization.valMQ mqConst
  rw [list_sum_range, Finset.sum_eq_single 0]
  · rw [mqGet_map_range, ite_eq_left (Nat.two_pow_pos _), ite_eq_left rfl, R.yS_zero,
      mul_one]
  · intro n hn h0
    rw [mqGet_map_range, ite_eq_left (Finset.mem_range.mp hn), ite_eq_right h0, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.two_pow_pos _)) h

lemma SqRealization.valMQ_Y {i : ℕ} (hi : i < inp.P.length) : R.valMQ (mqY inp.P i) = R.y i := by
  unfold SqRealization.valMQ mqY
  have hiN : 2 ^ i < 2 ^ inp.P.length := Nat.pow_lt_pow_right (by norm_num) hi
  rw [list_sum_range, Finset.sum_eq_single (2 ^ i)]
  · rw [mqGet_map_range, ite_eq_left hiN, ite_eq_left rfl, map_one, one_mul, R.yS_two_pow hi]
  · intro n hn h0
    rw [mqGet_map_range, ite_eq_left (Finset.mem_range.mp hn), ite_eq_right h0, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hiN) h

lemma SqRealization.valMQ_add (u v : List (Lvl 0)) :
    R.valMQ ((List.range (2 ^ inp.P.length)).map fun n => mqGet u n + mqGet v n) =
      R.valMQ u + R.valMQ v := by
  unfold SqRealization.valMQ
  simp only [list_sum_range, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mqGet_map_range, ite_eq_left (Finset.mem_range.mp hn), map_add, add_mul]

lemma mqGet_neg (u : List (Lvl 0)) (n : ℕ) : mqGet (u.map (- ·)) n = - mqGet u n := by
  unfold mqGet
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases u[n]? <;> simp

lemma SqRealization.valMQ_neg (u : List (Lvl 0)) : R.valMQ (u.map (- ·)) = - R.valMQ u := by
  unfold SqRealization.valMQ
  simp only [list_sum_range, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [mqGet_neg, map_neg, neg_mul]

lemma SqRealization.valMQ_inv {u v : List (Lvl 0)} (h : mqInv? inp.P u = some v) :
    R.valMQ v = (R.valMQ u)⁻¹ := by
  unfold mqInv? at h
  simp only at h
  split_ifs at h with h0 h1
  cases h
  have := congrArg R.valMQ h1
  rw [R.valMQ_mul, R.valMQ_const, map_one] at this
  exact (eq_inv_of_mul_eq_one_right this)

lemma SqRealization.valMQ_pow (u : List (Lvl 0)) (k : ℕ) :
    R.valMQ ((List.range k).foldl (fun acc _ => mqMul inp.P acc u) (mqConst inp.P 1)) =
      R.valMQ u ^ k := by
  induction k with
  | zero => simp [R.valMQ_const]
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      R.valMQ_mul, ih, pow_succ]

/-- `toMQ`'s value is the source's value. -/
lemma SqRealization.toMQ_sound {e : XYkExpr} {u : List (Lvl 0)} (h : toMQ inp.P e = some u) :
    e.eval (R.ev (Lvl.x 0)) R.y = R.valMQ u := by
  induction e generalizing u with
  | x => cases h; rw [XYkExpr.eval, R.valMQ_const]
  | y i =>
    unfold toMQ at h
    split_ifs at h with hi
    cases h; rw [XYkExpr.eval, R.valMQ_Y hi]
  | rat q => cases h; rw [XYkExpr.eval, R.valMQ_const, map_ratCast]
  | add a b iha ihb =>
    simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ua, ha, ub, hb, rfl⟩ := h
    rw [XYkExpr.eval, iha ha, ihb hb, R.valMQ_add]
  | neg a iha =>
    simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ua, ha, rfl⟩ := h
    rw [XYkExpr.eval, iha ha, R.valMQ_neg]
  | mul a b iha ihb =>
    simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ua, ha, ub, hb, rfl⟩ := h
    rw [XYkExpr.eval, iha ha, ihb hb, R.valMQ_mul]
  | inv a iha =>
    simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ua, ha, hv⟩ := h
    rw [XYkExpr.eval, iha ha, R.valMQ_inv hv]
  | pow a k iha =>
    simp only [toMQ, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ua, ha, rfl⟩ := h
    rw [XYkExpr.eval, iha ha, R.valMQ_pow]

/-- **Q2 (the source check)** (ADR 0016, signed off). With `checkSrcQ`, the source is
`Σ_S ev(c_S)·y_S` in every realization. -/
theorem SqRealization.srcVal_eq {inp : SqInput} (R : SqRealization inp C L)
    (hs : checkSrcQ inp = true) :
    R.srcVal = ((List.range (2 ^ inp.P.length)).map fun n => R.ev (mqGet inp.comps n) * R.yS n).sum := by
  unfold checkSrcQ at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨-, hs⟩ := hs
  split at hs
  · next u hu =>
    simp only [decide_eq_true_eq] at hs
    subst hs
    exact R.toMQ_sound hu
  · cases hs

end Risch.Sqrt
