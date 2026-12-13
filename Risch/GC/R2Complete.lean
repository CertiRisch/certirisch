import Risch.GC.R2Decide
import Risch.GC.R2Total

/-!
# C1 completeness of the decision (ADR 0065 §11.4 T8, T9), partial

* Step 0 never refuses an input with a nonzero discriminant, and Steps 1–2 (the two Round-2 runs) always return,
  with certificates that check (`round2_total`, `round2_total_at`).
-/

namespace Risch.GC.R2

open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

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

end Risch.GC.R2
