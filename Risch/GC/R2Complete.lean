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

end Risch.GC.R2
