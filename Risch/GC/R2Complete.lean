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
lemma trager_step_coef {n : ℕ} (c : Fin n → K) (i0 : Fin n) (hi0 : c i0 ≠ 0) : c i0 / c i0 = 1 := div_self hi0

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

/-! ## The producer's `TF = P/Q·tˢ` as Laurent series: `TF.val` is the order, `TF.lead` the leading coefficient -/

section TFSem

open HahnSeries

lemma order_lead_of_LB {x : LaurentSeries K} {a : ℤ} (h1 : LB a x) (h2 : x.coeff a ≠ 0) :
    x.order = a ∧ x.leadingCoeff = x.coeff a := by
  have hx : x ≠ 0 := ne_zero_of_coeff_ne_zero h2
  have hle : x.order ≤ a := order_le_of_coeff_ne_zero h2
  have hge : a ≤ x.order := (LB_iff.1 h1).resolve_left hx
  have ho : x.order = a := le_antisymm hle hge
  exact ⟨ho, by rw [leadingCoeff_eq, ho]⟩

/-- A polynomial in `t` as a Laurent series. -/
noncomputable def lsP (P : Polynomial K) : LaurentSeries K := ofPowerSeries ℤ K (P : PowerSeries K)

lemma lsP_coeff (P : Polynomial K) (i : ℤ) : (lsP P).coeff i = if i < 0 then 0 else P.coeff i.natAbs := by
  rw [lsP, PowerSeries.coeff_coe, Polynomial.coeff_coe]

lemma lsP_order {P : Polynomial K} (hP : P ≠ 0) :
    (lsP P).order = P.natTrailingDegree ∧ (lsP P).leadingCoeff = P.trailingCoeff := by
  have h1 : LB (P.natTrailingDegree : ℤ) (lsP P) := fun m hm => by
    rw [lsP_coeff]; split_ifs with h
    · rfl
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  have hc : (lsP P).coeff (P.natTrailingDegree : ℤ) = P.trailingCoeff := by
    rw [lsP_coeff, if_neg (by omega)]; simp [Polynomial.trailingCoeff]
  have h2 : (lsP P).coeff (P.natTrailingDegree : ℤ) ≠ 0 := by
    rw [hc]; exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hP
  obtain ⟨ho, hl⟩ := order_lead_of_LB h1 h2
  exact ⟨ho, by rw [hl, hc]⟩

lemma lsP_ne_zero {P : Polynomial K} (hP : P ≠ 0) : lsP P ≠ 0 := by
  intro h; have := (lsP_order hP).2; rw [h, leadingCoeff_zero] at this
  exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hP this.symm

/-- `lowIdx` is the trailing degree, and its coefficient the trailing coefficient. -/
lemma lowIdx_eq {a : Poly K} (ha : a ≠ 0) :
    lowIdx a = a.toPoly.natTrailingDegree ∧ a.coeff (lowIdx a) = a.toPoly.trailingCoeff := by
  have hA : a.toPoly ≠ 0 := fun h => ha ((CPolynomial.toPoly_eq_zero_iff a).1 h)
  have hcoeff : ∀ i, a.coeff i = a.toPoly.coeff i := fun i => by rw [CPolynomial.coeff_toPoly]
  set t := a.toPoly.natTrailingDegree
  have ht : a.coeff t ≠ 0 := by
    rw [hcoeff]; exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hA
  have htle : t ≤ a.natDegree := by
    have := Polynomial.natTrailingDegree_le_natDegree (p := a.toPoly)
    simpa [CPolynomial.natDegree_toPoly] using this
  have hfind : (List.range (a.natDegree + 1)).find? (fun i => a.coeff i != 0) = some t := by
    rw [List.find?_range_eq_some]
    refine ⟨by simpa using ht, List.mem_range.2 (by omega), fun j hj => ?_⟩
    simp [hcoeff, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj]
  have hl : lowIdx a = t := by rw [lowIdx, hfind]; rfl
  refine ⟨hl, ?_⟩
  rw [hl, hcoeff]; rfl

/-- The Laurent series of `P/Q·tˢ`. -/
noncomputable def TF.ls (f : TF K) : LaurentSeries K :=
  lsP f.P.toPoly * (lsP f.Q.toPoly)⁻¹ * single f.s 1

/-- **`TF.val` is the order and `TF.lead` the leading coefficient** (for `P, Q ≠ 0`). -/
theorem TF.ls_order {f : TF K} (hP : f.P ≠ 0) (hQ : f.Q ≠ 0) :
    (TF.ls f).order = f.val ∧ (TF.ls f).leadingCoeff = f.lead := by
  have hP' : f.P.toPoly ≠ 0 := fun h => hP ((CPolynomial.toPoly_eq_zero_iff _).1 h)
  have hQ' : f.Q.toPoly ≠ 0 := fun h => hQ ((CPolynomial.toPoly_eq_zero_iff _).1 h)
  obtain ⟨hoP, hlP⟩ := lsP_order hP'
  obtain ⟨hoQ, hlQ⟩ := lsP_order hQ'
  have hP0 := lsP_ne_zero hP'
  have hQ0 := lsP_ne_zero hQ'
  have hQi0 : (lsP f.Q.toPoly)⁻¹ ≠ 0 := inv_ne_zero hQ0
  have hS0 : (single f.s (1 : K)) ≠ 0 := single_ne_zero one_ne_zero
  have hoQi : ((lsP f.Q.toPoly)⁻¹).order = -(f.Q.toPoly.natTrailingDegree : ℤ) := by
    have := order_mul hQ0 hQi0
    rw [mul_inv_cancel₀ hQ0, order_one, hoQ] at this; omega
  have hlQi : ((lsP f.Q.toPoly)⁻¹).leadingCoeff = (f.Q.toPoly.trailingCoeff)⁻¹ := by
    have := leadingCoeff_mul (lsP f.Q.toPoly) (lsP f.Q.toPoly)⁻¹
    rw [mul_inv_cancel₀ hQ0, leadingCoeff_one, hlQ] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)
  obtain ⟨hlP1, hcP⟩ := lowIdx_eq hP
  obtain ⟨hlQ1, hcQ⟩ := lowIdx_eq hQ
  constructor
  · rw [TF.ls, order_mul (mul_ne_zero hP0 hQi0) hS0, order_mul hP0 hQi0, hoP, hoQi, order_single one_ne_zero,
      TF.val, hlP1, hlQ1]; ring
  · rw [TF.ls, leadingCoeff_mul, leadingCoeff_mul, hlP, hlQi, leadingCoeff_of_single, mul_one, TF.lead, hcP, hcQ,
      div_eq_mul_inv]

lemma TF.ls_P_zero {f : TF K} (hP : f.P = 0) : TF.ls f = 0 := by
  simp [TF.ls, hP, lsP]

/-- **`kRow` matches `trager_step`'s hypotheses:** for a row of `TF`s with nonzero denominators, `kRow`'s `k` bounds
every entry's order from below and its row is the coefficients at order `k`. -/
theorem kRow_spec (cs : List (TF K)) (hQ : ∀ f ∈ cs, f.Q ≠ 0) :
    (∀ f ∈ cs, LB (kRow cs).1 (TF.ls f)) ∧
      ∀ j < cs.length, (TF.ls (cs.getD j ⟨0, 1, 0⟩)).coeff (kRow cs).1 = ((kRow cs).2).getD j 0 := by
  set nz := cs.filter fun f => f.P != 0 with hnz
  have hk : ∀ f ∈ nz, (kRow cs).1 ≤ f.val := by
    intro f hf
    simp only [kRow]
    rw [← hnz]
    have : ∀ (l : List ℤ) (a : ℤ), ∀ x ∈ l, l.foldl min a ≤ x := by
      intro l; induction l with
      | nil => intro a x hx; cases hx
      | cons b l ih =>
        intro a x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp only [List.foldl_cons]
          have : ∀ (l : List ℤ) (c : ℤ), l.foldl min c ≤ c := by
            intro l; induction l with
            | nil => intro c; exact le_rfl
            | cons d l ih2 => intro c; simp only [List.foldl_cons]; exact (ih2 _).trans (min_le_left _ _)
          exact (this l _).trans (min_le_right _ _)
        · exact ih _ x hx
    exact this _ _ _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  constructor
  · intro f hf
    by_cases hP : f.P = 0
    · rw [TF.ls_P_zero hP]; exact LB_zero _
    · have hfnz : f ∈ nz := List.mem_filter.2 ⟨hf, by simpa using hP⟩
      obtain ⟨ho, -⟩ := TF.ls_order hP (hQ f hf)
      exact LB_iff.2 (Or.inr (by rw [ho]; exact hk f hfnz))
  · intro j hj
    have hmem : cs.getD j ⟨0, 1, 0⟩ ∈ cs := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    set f := cs.getD j ⟨0, 1, 0⟩ with hf
    have hrow : ((kRow cs).2).getD j 0 = if f.P != 0 ∧ f.val == (kRow cs).1 then f.lead else 0 := by
      simp only [kRow, List.getD_eq_getElem?_getD, List.getElem?_map, hf, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    rw [hrow]
    by_cases hP : f.P = 0
    · simp [hP, TF.ls_P_zero hP]
    · obtain ⟨ho, hl⟩ := TF.ls_order hP (hQ f hmem)
      have hfnz : f ∈ nz := List.mem_filter.2 ⟨hmem, by simpa using hP⟩
      by_cases hv : f.val = (kRow cs).1
      · simp only [hP, hv, bne_iff_ne, ne_eq, not_false_eq_true, beq_self_eq_true, and_self, if_true]
        rw [← hl, leadingCoeff_eq, ho, hv]
      · have hlt : (kRow cs).1 < (TF.ls f).order := by rw [ho]; exact lt_of_le_of_ne (hk f hfnz) (Ne.symm hv)
        rw [coeff_eq_zero_of_lt_order hlt]
        simp [hv]

end TFSem

/-! ## `h = 1` from the constants (T9's last mathematical step, abstract form)

`H⁰` (the functions without poles) is a finite-dimensional `K`-subalgebra of `FF C`. Every element of a
finite-dimensional `K`-subalgebra is integral over `K`; if (as for an absolutely irreducible `F`) every element of
`FF C` integral over `K` is a constant, the subalgebra is `K` and has dimension `1`. With Lemma C2′ item 1
(`dim_K H⁰ = Σ_{δᵢ≤0}(1 − δᵢ)` for a basis normal at infinity) this is `h = 1`. -/

section HOne

theorem finrank_eq_one_of_const (C : Curve K) [Nontrivial (FF C)] (A : Subalgebra K (FF C))
    [FiniteDimensional K A]
    (hconst : ∀ b : FF C, IsIntegral K b → b ∈ (⊥ : Subalgebra K (FF C))) : Module.finrank K A = 1 := by
  have hle : A ≤ ⊥ := by
    intro a ha
    have : IsIntegral K (⟨a, ha⟩ : A) := Algebra.IsIntegral.isIntegral (R := K) (A := A) _
    exact hconst a (this.map A.val)
  have hA : A = ⊥ := le_antisymm hle bot_le
  exact (Subalgebra.finrank_eq_one_iff).2 hA

end HOne

end Risch.GC.R2
