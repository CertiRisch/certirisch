import Risch.AlgC.M2.RB.PrinKSpec
import Risch.AlgC.M3.K1Texts3
import Risch.AlgC.M3.ResRoot3
import Risch.AlgC.M3.NonWeier3

/-!
# ADR 0060 stage S5a: the context for `prinOfK3`'s completeness (`PowCtx3`, without `gcd`)

Milestone 2's `PowCtx` (the power basis's facts over `K` and `f`'s shape) carries `gcd(n, deg f) = 1`. `PowCtx3`
drops it; on the base change of a `kumSqf` curve its fields come from `checkC01` (`checkC01_mcPow3`) and
squarefreeness (`cb_powB_span_of`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Polynomial Risch.AlgC.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **`PowCtx` without `gcd`.** -/
structure PowCtx3 (C : Curve K) [Fact (Irreducible C.toPolyK)] : Prop where
  hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowK C)
  hspan : (powBK C.n).span C = (integralClosure (Polynomial K) (FF C)).toSubmodule
  ex : ∃ f : Poly K, Risch.GC.K.superF C = some f ∧ 2 ≤ f.natDegree ∧
    f.natDegree ≤ C.n * C.infExp ∧ ∃ gw : Risch.GC.K.GoodWK K, gw.s * f + gw.t * CPolynomial.derivative f = 1

/-- On the base change of a `kumSqf` curve. -/
lemma PowCtx3.of_bc (C₀ : Curve) [Fact (Irreducible C₀.toPolyK)]
    [Fact (Irreducible (C₀.baseChange K).toPolyK)] (hS : kumSqf C₀ = true) : PowCtx3 (C₀.baseChange K) := by
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hS
  obtain ⟨hn2, -, hd2⟩ := kumSqf_shape hS hT
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  have hdk : T.natDegree ≤ C₀.n * C₀.infExp := by
    obtain ⟨-, -, hT0⟩ := Risch.AlgC.M1.superF_valid hT
    have := Risch.GC.natDegree_le_infExp C₀ 0 (by omega)
    have hl : C₀.low.getD 0 0 = -T := by rw [hT0, neg_neg]
    rw [hl, CPolynomial.toPoly_neg, Polynomial.natDegree_neg, ← CPolynomial.natDegree_toPoly,
      Nat.sub_zero] at this
    exact this
  refine ⟨?_, ?_, ⟨mapP T, cb_superF_bc K C₀ hT, by rw [natDegree_mapP]; exact hd2,
    by rw [natDegree_mapP, infExp_bc]; exact hdk, gwK, hgwK⟩⟩
  · rw [mcPowK_bc C₀ hT, show (C₀.baseChange K).n = C₀.n from rfl, ← powBK_bc]
    exact cb_basisFacts_powB_of K C₀ (Risch.AlgC.M1.checkC01_mcPow3 C₀ hS)
  · rw [show (C₀.baseChange K).n = C₀.n from rfl, ← powBK_bc]
    exact cb_powB_span_of K C₀ hT hsq

end Risch.AlgC.M3
