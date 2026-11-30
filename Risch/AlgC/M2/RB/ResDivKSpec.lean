import Risch.AlgC.M2.RB.ResDivKSupp
import Risch.AlgC.M2.RB.Avg

/-!
# ADR 0058 part B, B3: M2-S19K `resDivNF_spec`

Assembled from `resDivNF_unit` (the computable core), `suppFacts_resDivNFU` (`SuppFacts` on the closed-form
bases, base-changed), `degWK_resDivNFU` (degree `0`: the residues over each ℚ-fibre sum to `0`) and
`res_resDivNFU` (the residue relation at a `DPlace` over a `Kᵢ`-place).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]

theorem suppFacts_resDivNFU (hS : S2 inp) (S : IrrCertSystem (NF (resField inp i)) Unit) :
    Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField inp i))) (OrderBasis.bc (powB inp.C.n))
      (MaxCert.bc (mcPow inp.C)) (OrderBasis.bc (biInf inp.C)) (MaxCert.bc (mcInf inp.C))
      (resDivNFU F inp i).2.1 := by
  sorry

theorem degWK_resDivNFU (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree) :
    degWK (resDivNFU F inp i).2.1 ((resDivNFU F inp i).2.2.getD k default) = 0 := by
  sorry

theorem res_resDivNFU (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (resField inp i) →+* Ck)
    (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField inp i)))) (e : ℕ)
    (hpQ : DOverK (NF (resField inp i)) R τ p Q e) :
    ∃ a : NF (resField inp i), τ a = avgOver (τ NF.gen) (p.res (R.gVal - g0Val R)) ∧
      ((resDivNFU F inp i).1 : ℚ) *
          (if hk : k < (resField inp i).d then a.coord ⟨k, hk⟩ else 0) =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i)))
          (resDivNFU F inp i).2.1 ((resDivNFU F inp i).2.2.getD k default) Q : ℚ) := by
  sorry

omit [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)] in
/-- **M2-S19K (new; H-2, `resDiv_spec` (M1-S19) over `Kᵢ`).** `resDivNF`'s support satisfies `SuppFacts` (as
amended by part A's A2), each coordinate's multiplicities check and have degree `0`, and at every
`DPlace` over a `Kᵢ`-place `Q` via an embedding `τ` (index `e`), `m·coord_k(π_{τ z}(res)) =
e·Δ_{i,k}(Q)` (`coord_k` read as `0` past `(resField inp i).d`, which `k < deg Rᵢ` never reaches:
review 2's L-4). Hypotheses as the call site has them: `S2`, `hlen`, the factor nonlinear (M2-S7c,
M2-S12c). -/
theorem resDivNF_spec (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length)
    (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    [Fact (Irreducible (resField inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]
    (S : IrrCertSystem (NF (resField inp i)) Unit) :
    ∃ (B : Risch.GC.OrderBasis (NF (resField inp i))) (mc : Risch.GC.MaxCert (NF (resField inp i)))
      (Bi : Risch.GC.OrderBasis (NF (resField inp i))) (mci : Risch.GC.MaxCert (NF (resField inp i))),
    1 ≤ (resDivNF F Unit inp i).1 ∧
    Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField inp i))) B mc Bi mci
      (resDivNF F Unit inp i).2.1 ∧
    (resDivNF F Unit inp i).2.2.length = ((resFactors inp).getD i 0).natDegree ∧
    ∀ k < ((resFactors inp).getD i 0).natDegree,
      Risch.GC.K.checkMults (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) = true ∧
      degWK (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) = 0 ∧
      ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
        [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (resField inp i) →+* Ck)
        (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField inp i)))) (e : ℕ),
        DOverK (NF (resField inp i)) R τ p Q e →
        ∃ a : NF (resField inp i), τ a = avgOver (τ NF.gen) (p.res (R.gVal - g0Val R)) ∧
          ((resDivNF F Unit inp i).1 : ℚ) *
              (if hk : k < (resField inp i).d then a.coord ⟨k, hk⟩ else 0) =
            (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i)))
              (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) Q : ℚ) := by
  rw [resDivNF_unit]
  refine ⟨_, _, _, _, resDivNFU_m F inp i, suppFacts_resDivNFU F inp i hS S, resDivNFU_length F inp i,
    fun k hk => ⟨resDivNFU_checkMults F inp i k hk, degWK_resDivNFU F inp i hS hlen k hk,
      fun Ck L _ _ _ _ _ _ _ R τ p Q e hpQ => res_resDivNFU F inp i hS hlen k hk Ck L R τ p Q e hpQ⟩⟩

end Risch.AlgC.M2
