import Risch.AlgC.M4.P8.ResResInfPK

/-!
# ADR 0062 P8-S1 `resDivPK_spec`

The scale is positive; the support is `SuppFacts` over `Kᵢ`; there is one coordinate per degree of `Rᵢ`, each passing
`checkMults`; and at every `DPlace` over a `Kᵢ`-place `Q` (via `τ`, index `e`), the average of the residue over
`ℚ(τ ρ)` is `τ a` with `m·crd_k(a) = e·wdivFun_k(Q)` (§2.29.2 step 3; no degree conjunct, decision 5).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.NumField

/-- **P8-S1 `resDivPK_spec`.** -/
theorem resDivPK_spec (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (hd : inp.den ≠ 0) (N i : ℕ)
    [Fact (Irreducible (resFieldP inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resFieldP inp i))).toPolyK)] :
    ∃ (B : OrderBasis (NF (resFieldP inp i))) (mc : MaxCert (NF (resFieldP inp i)))
      (Bi : OrderBasis (NF (resFieldP inp i))) (mci : MaxCert (NF (resFieldP inp i))),
    1 ≤ (resDivPK F S₀ inp i N).1 ∧
    Risch.GC.K.SuppFacts (F (resFieldP inp i)).toIrrCert (inp.C.baseChange (NF (resFieldP inp i))) B mc Bi mci
      (resDivPK F S₀ inp i N).2.1 ∧
    (resDivPK F S₀ inp i N).2.2.length = ((resFactorsP inp).getD i 0).natDegree ∧
    ∀ k < ((resFactorsP inp).getD i 0).natDegree,
      Risch.GC.K.checkMults (resDivPK F S₀ inp i N).2.1 ((resDivPK F S₀ inp i N).2.2.getD k default) = true ∧
      ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
        [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (resFieldP inp i) →+* Ck)
        (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resFieldP inp i)))) (e : ℕ),
        DOverK (NF (resFieldP inp i)) R τ p Q e →
        ∃ a : NF (resFieldP inp i), τ a = avgOver (τ NF.gen) (p.res R.gVal) ∧
          ((resDivPK F S₀ inp i N).1 : ℚ) * crdK (resFieldP inp i) a k =
            (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i))) (resDivPK F S₀ inp i N).2.1
              ((resDivPK F S₀ inp i N).2.2.getD k default) Q : ℚ) := by
  refine ⟨_, _, _, _, M1.denLcmL_pos _, suppFacts_supportPK F (resFieldP inp i) S₀ inp hC N,
    resDivPK_length F S₀ inp i N, fun k hk => ⟨resDivPK_checkMults F S₀ inp i N k hk,
      fun Ck L _ _ _ _ _ _ _ R τ p Q e hpQ => ?_⟩⟩
  cases Q with
  | inl v => exact res_resDivPK_fin F S₀ i N hC hd k hk R τ p v e hpQ
  | inr w => exact res_resDivPK_inf F S₀ i N hC hd k hk R τ p w e hpQ

end Risch.AlgC.M4.P8
