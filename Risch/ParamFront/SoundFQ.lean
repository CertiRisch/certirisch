import Risch.ParamFront.Sound
import Risch.FF.Span

/-!
# ADR 0044 amendment A: the parametric front end over the flat field `FQ k` (ADR 0047)

`integrateP` is generic in its `ConstSpan` field, so it runs over `FQ k` unchanged; P-S5 to P-S8
hold at `K := FQ k`. Only P-S9 named `QT k`: P-S9A is its statement over `FQ k`, through ADR 0047's
F-S5 (`evalFQ_exists`) in place of ADR 0039's S7. P-S9 (over `QT k`) is kept unchanged.
-/

namespace Risch.PF

open Risch.M2I Risch.S2 Risch.FF
open Risch.Build (ExpLog)
open scoped Differential

/-- **P-S9A (amendment A).** P-S9 over ADR 0047's `FQ k`: for algebraically independent `γ`, the
reading `cᵢ ↦ γᵢ` exists (`evalFQ_exists`), and the answer holds for it in every structure meeting
P-S5's hypotheses. -/
theorem integrateP_sound_indepFQ (k : ℕ) (prod : ExprK (FQ k) → Option RepCertK) (e : ExprK (FQ k))
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k i) = γ i) ∧
      ∀ (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
        (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L),
        X′ = 1 →
        IntermediateField.adjoin C
          (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
        e.Defined ((algebraMap C L).comp κ) S X → (integrateP prod e).Holds κ S X := by
  obtain ⟨κ, hκ⟩ := evalFQ_exists k γ hγ
  exact ⟨κ, hκ, fun hconst hC S X hX hgen hdef =>
    integrateP_sound prod e κ hconst hC S X hX hgen hdef⟩

end Risch.PF
