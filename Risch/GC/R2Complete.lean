import Risch.GC.R2Decide
import Risch.GC.R2Total
import Mathlib.RingTheory.LaurentSeries

/-!
# C1 completeness of the decision (ADR 0065 §11.4 T8, T9), partial

* Step 0 never refuses an input with a nonzero discriminant, and Steps 1–2 (the two Round-2 runs) always return,
  with certificates that check (`round2_total`, `round2_total_at`).
-/

namespace Risch.GC.R2

open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

set_option linter.unusedSectionVars false

lemma discPow_eq (C : Curve K) : discPow C = discOf C (powBasis C.n) := rfl

lemma finite_eq (C : Curve K) : finite C = round2 C (sqfree (discPow C)) ((discPow C).natDegree / 2 + 2)
    (powBasis C.n) := rfl

lemma atInfinity_eq (C : Curve K) : atInfinity C = round2 C.atInf pXK ((discPow C.atInf).natDegree / 2 + 2)
    (powBasis C.atInf.n) := rfl

lemma acceptStep_ne (C : Curve K) (p : Poly K) (fuel fueli : ℕ) (W : List (Elt K)) (δ : List ℤ) :
    acceptStep C p fuel fueli W δ ≠ .notSquarefree := by
  dsimp only [acceptStep]
  split
  · simp
  · split
    · simp
    · split <;> simp

lemma constantsStep_ne (C : Curve K) (W : List (Elt K)) (δ : List ℤ) :
    constantsStep C W δ ≠ .notSquarefree := by
  dsimp only [constantsStep]
  split <;> simp

lemma decideFrom_ne (C : Curve K) (p : Poly K) (fuel fueli tfuel : ℕ) (B Bi : OrderBasis K) :
    decideFrom C p fuel fueli tfuel B Bi ≠ .notSquarefree := by
  dsimp only [decideFrom]
  split
  · simp
  · split
    · exact acceptStep_ne _ _ _ _ _ _
    · exact constantsStep_ne _ _ _

/-- **Step 0 never refuses** a curve with a nonzero discriminant. -/
theorem absIrrDecide_ne_notSquarefree {C : Curve K} (hd : discOf C (powBasis C.n) ≠ 0) :
    absIrrDecide C ≠ .notSquarefree := by
  dsimp only [absIrrDecide]
  rw [if_neg (by rwa [discPow_eq])]
  split
  · simp
  · split
    · simp
    · exact decideFrom_ne _ _ _ _ _ _ _

/-- `absIrrDecide`, past Steps 0–2, on a curve whose two Round-2 runs return. -/
theorem absIrrDecide_eq_decideFrom {C : Curve K} (hd : discOf C (powBasis C.n) ≠ 0)
    {B Bi : OrderBasis K} {mc mci : MaxCert K}
    (h1 : round2 C (sqfree (discPow C)) ((discPow C).natDegree / 2 + 2) (powBasis C.n) = some (B, mc))
    (h2 : round2 C.atInf pXK ((discPow C.atInf).natDegree / 2 + 2) (powBasis C.n) = some (Bi, mci)) :
    absIrrDecide C = decideFrom C (sqfree (discPow C)) ((discPow C).natDegree / 2 + 2)
      ((discPow C.atInf).natDegree / 2 + 2)
      (4 * C.n * ((discPow C).natDegree + (discPow C.atInf).natDegree + 4)) B Bi := by
  dsimp only [absIrrDecide]
  rw [if_neg (by rwa [discPow_eq])]
  simp only [h1, h2]

/-- **Steps 1–2 return** (T9's first part): on a valid curve whose discriminants are nonzero, the two Round-2 runs
inside `absIrrDecide` return bases with certificates that check. -/
theorem absIrrDecide_rounds [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hd : discOf C (powBasis C.n) ≠ 0) (hdi : discOf C.atInf (powBasis C.n) ≠ 0) :
    ∃ B mc Bi mci, round2 C (sqfree (discPow C)) ((discPow C).natDegree / 2 + 2) (powBasis C.n) = some (B, mc) ∧
      checkMax C B mc = true ∧
      round2 C.atInf pXK ((discPow C.atInf).natDegree / 2 + 2) (powBasis C.n) = some (Bi, mci) ∧
      checkMaxAt C.atInf Bi mci = true := by
  obtain ⟨B, mc, h1, h2⟩ := round2_total hn hl hd
  obtain ⟨Bi, mci, h3, h4⟩ := round2_total_at hn hl hdi
  exact ⟨B, mc, Bi, mci, h1, h2, h3, h4⟩

/-! ## Trager's linear algebra: `leftKernel` is exact -/

section LeftKernel

/-- `leftKernel` returns `none` only on a nonsingular matrix. -/
theorem leftKernel_none {N : List (List K)} {n : ℕ} (h : leftKernel N n = none) : (kMat N n).det ≠ 0 := by
  dsimp only [leftKernel] at h
  set s := Risch.Diag.diag eucField (kMat N n) with hs
  obtain ⟨h1, h2, h3⟩ := Risch.Diag.diag_spec eucField (kMat N n)
  obtain ⟨Ui, hUi⟩ := Risch.Diag.diag_U_inv eucField (kMat N n)
  rw [← hs] at h1 h2 h3 hUi
  have hA : ∀ i : Fin n, s.A i i ≠ 0 := by
    intro i hi
    split at h
    · rename_i hf
      have := List.find?_eq_none.1 hf i (List.mem_finRange i)
      simp [hi] at this
    · cases h
  have hdiag : s.A = Matrix.diagonal fun i => s.A i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]; exact h3 i j (fun e => hij (Fin.ext e))
  have hdetA : s.A.det ≠ 0 := by
    rw [hdiag, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hA i
  intro hM
  apply hdetA
  rw [← h1, Matrix.det_mul, Matrix.det_mul, hM, mul_zero, zero_mul]

/-- A vector `leftKernel` returns is a nonzero left-kernel vector of length `n`. -/
theorem leftKernel_some {N : List (List K)} {n : ℕ} {c : List K} (h : leftKernel N n = some c) :
    c.length = n ∧ (∃ j < n, c.getD j 0 ≠ 0) ∧
      ∀ j : Fin n, ∑ i : Fin n, c.getD i 0 * kMat N n i j = 0 := by
  dsimp only [leftKernel] at h
  set s := Risch.Diag.diag eucField (kMat N n) with hs
  obtain ⟨h1, h2, h3⟩ := Risch.Diag.diag_spec eucField (kMat N n)
  obtain ⟨Ui, hUi⟩ := Risch.Diag.diag_U_inv eucField (kMat N n)
  rw [← hs] at h1 h2 h3 hUi
  split at h
  · cases h
  rename_i i hf
  have hi : s.A i i = 0 := by simpa using List.find?_some hf
  cases h
  have hget : ∀ j : Fin n, (List.ofFn fun j => s.U i j).getD j 0 = s.U i j := by
    intro j; simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  refine ⟨by simp, ?_, ?_⟩
  · by_contra hz
    push_neg at hz
    have hrow : ∀ j : Fin n, s.U i j = 0 := fun j => by rw [← hget j]; exact hz j j.2
    have hdet : s.U.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hrow
    have := congrArg Matrix.det hUi
    rw [Matrix.det_mul, hdet, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro j
    have hVVi : s.V * s.Vi = 1 := mul_eq_one_comm.1 h2
    -- row i of U·N = row i of (U·N·V)·Vi = row i of A·Vi = A i i · Vi i · = 0
    have hrowA : ∀ k : Fin n, s.A i k = 0 := fun k => by
      by_cases hk : i = k
      · subst hk; exact hi
      · exact h3 i k (fun e => hk (Fin.ext e))
    have hUN : s.U * kMat N n = s.A * s.Vi := by
      rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc, hVVi, Matrix.mul_one]
    have := congrFun (congrFun hUN i) j
    simp only [Matrix.mul_apply, hrowA, zero_mul, Finset.sum_const_zero] at this
    simpa only [hget] using this

end LeftKernel

/-! ## Trager's step (T8's core), over Laurent series

Rows `r i` are the coordinates (in the local basis at infinity, in `t = 1/x`) of the finite basis elements `wᵢ`;
`k i` is a lower bound for the `t`-orders of row `i`, and the leading-coefficient matrix is `N i j = coeff (k i)` of
`r i j`. If `c ≠ 0` is a left-kernel vector of `N` and `i₀` has the least `k` among the support of `c`, the new row
`Σᵢ (cᵢ/c_{i₀})·t^{k(i₀) − k(i)}·rᵢ` (which is `Σᵢ (cᵢ/c_{i₀})·x^{k(i) − k(i₀)}·wᵢ`, a polynomial combination since
`k(i) ≥ k(i₀)`) has every coefficient at orders `≤ k(i₀)` zero: replacing `w_{i₀}` by it raises `k(i₀)`. -/

section TragerStep

open HahnSeries

theorem trager_step {n : ℕ} (r : Fin n → Fin n → LaurentSeries K) (k : Fin n → ℤ)
    (hk : ∀ i j m, m < k i → (r i j).coeff m = 0)
    (c : Fin n → K) (hc : ∀ j, ∑ i, c i * (r i j).coeff (k i) = 0)
    (i0 : Fin n) (hi0 : c i0 ≠ 0) (hmin : ∀ i, c i ≠ 0 → k i0 ≤ k i) :
    ∀ j m, m ≤ k i0 → (∑ i, single (k i0 - k i) (c i / c i0) * r i j).coeff m = 0 := by
  intro j m hm
  rw [coeff_sum]
  simp only [coeff_single_mul]
  rcases lt_or_eq_of_le hm with hlt | heq
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hci : c i = 0
    · simp [hci]
    · rw [hk i j _ (by have := hmin i hci; omega), mul_zero]
  · subst heq
    have : ∀ i, c i / c i0 * (r i j).coeff (k i0 - (k i0 - k i)) = (c i0)⁻¹ * (c i * (r i j).coeff (k i)) := by
      intro i; rw [sub_sub_cancel]; field_simp
    simp only [this, ← Finset.mul_sum, hc j, mul_zero]

/-- The leading coefficient of the new row at `i₀` (`c_{i₀}/c_{i₀} = 1`): the change of basis is unimodular. -/
lemma trager_step_coef (c : Fin n → K) (i0 : Fin n) (hi0 : c i0 ≠ 0) : c i0 / c i0 = 1 := div_self hi0

/-- `x` has no coefficients below order `a` (`x = 0` or `a ≤ ord x`). -/
def LB (a : ℤ) (x : LaurentSeries K) : Prop := ∀ m < a, x.coeff m = 0

lemma LB_iff {a : ℤ} {x : LaurentSeries K} : LB a x ↔ x = 0 ∨ a ≤ x.order := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (not_lt.1 fun hlt => ?_)
      exact hx (coeff_order_eq_zero.1 (h _ hlt))
  · rintro (rfl | h) m hm
    · rfl
    · exact coeff_eq_zero_of_lt_order (lt_of_lt_of_le hm h)

lemma LB_zero (a : ℤ) : LB a (0 : LaurentSeries K) := fun _ _ => rfl

lemma LB_add {a : ℤ} {x y : LaurentSeries K} (hx : LB a x) (hy : LB a y) : LB a (x + y) := fun m hm => by
  rw [coeff_add, hx m hm, hy m hm, add_zero]

lemma LB_mul {a b : ℤ} {x y : LaurentSeries K} (hx : LB a x) (hy : LB b y) : LB (a + b) (x * y) := by
  rcases LB_iff.1 hx with rfl | hx'
  · rw [zero_mul]; exact LB_zero _
  rcases LB_iff.1 hy with rfl | hy'
  · rw [mul_zero]; exact LB_zero _
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact LB_zero _
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact LB_zero _
  exact LB_iff.2 (Or.inr (by rw [order_mul hx0 hy0]; exact add_le_add hx' hy'))

lemma LB_mono {a b : ℤ} {x : LaurentSeries K} (hab : b ≤ a) (hx : LB a x) : LB b x := fun m hm => hx m (by omega)

lemma LB_sum {ι : Type*} (s : Finset ι) {a : ℤ} (f : ι → LaurentSeries K) (h : ∀ i ∈ s, LB a (f i)) :
    LB a (∑ i ∈ s, f i) := fun m hm => by
  rw [coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi m hm

lemma LB_zsmul {a : ℤ} (u : ℤˣ) {x : LaurentSeries K} (hx : LB a x) : LB a (u • x) := fun m hm => by
  rw [Units.smul_def, coeff_smul, hx m hm, smul_zero]

lemma LB_prod {ι : Type*} (s : Finset ι) (k : ι → ℤ) (f : ι → LaurentSeries K) (h : ∀ i ∈ s, LB (k i) (f i)) :
    LB (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp only [Finset.sum_empty] at hm; simp [coeff_one, show m ≠ 0 by omega]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact LB_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The bound behind T8's termination:** if row `i` of `M` has no coefficients below `k i`, neither has `det M`
below `Σ k i`. With `det M ≠ 0` this bounds `Σ k i ≤ ord det M`; a Trager step adds multiples of other rows to row
`i₀` (`det` unchanged) and raises `k i₀`, so the steps are at most `ord det M − Σ k i`. -/
theorem LB_det {n : ℕ} (M : Matrix (Fin n) (Fin n) (LaurentSeries K)) (k : Fin n → ℤ)
    (h : ∀ i j, LB (k i) (M i j)) : LB (∑ i, k i) M.det := by
  rw [Matrix.det_apply]
  refine LB_sum _ _ fun σ _ => LB_zsmul _ ?_
  have := LB_prod Finset.univ (fun i => k (σ i)) (fun i => M (σ i) i) (fun i _ => h (σ i) i)
  rwa [Equiv.sum_comp σ k] at this

end TragerStep

end Risch.GC.R2
