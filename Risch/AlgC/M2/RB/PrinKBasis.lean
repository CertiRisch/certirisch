import Risch.AlgC.M2.RB.PrinKDefs
import Risch.AlgC.M2.Bases
import Risch.AlgC.M2.ExpBC

/-!
# ADR 0058 part B, B3: `prinOfK`'s basis on a base-changed curve

On `C = C₀.baseChange K` (`superM1 C₀`), `prinOfK`'s coordinates (`powBK`, `mcPowK`) are part A's
base-changed `powB`, `mcPow` (`powBK_bc`, `mcPowK_bc`), so they satisfy `BasisFacts` and span the
integral closure (`prinK_basisFacts`, `prinK_span`; part A's `cb_basisFacts_powB`, `cb_powB_span`).
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2

namespace Risch.AlgC.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma powBK_bc (n : ℕ) : OrderBasis.bc (K := K) (powB n) = powBK n := by
  simp only [OrderBasis.bc, powB, powBK, List.map_map, List.map_replicate, map_one]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp

lemma mapP_pshift (U : PQ) (e : ℕ) : mapP (K := K) (M1.pshift U e) = pshiftK (mapP U) e := by
  have hdeg : (mapP (K := K) U).natDegree = U.natDegree := by
    rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, ebc_toPoly_mapP,
      Polynomial.natDegree_map]
  simp only [M1.pshift, pshiftK, map_list_sum, List.map_map, hdeg]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, map_mul, map_pow]
  have hc : (mapP (K := K) U).coeff (i + e) = ((U.coeff (i + e) : ℚ) : K) := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, ebc_toPoly_mapP, Polynomial.coeff_map]; rfl
  rw [hc, show mapP (K := K) pX = pXK by simp [pX, pXK],
    show mapP (K := K) (pC (U.coeff (i + e))) = pCK ((U.coeff (i + e) : ℚ) : K) by
      simp only [pC, pCK, CPolynomial.mapRingHom_C]; rfl]

lemma mapP_uvec (n k : ℕ) (c : PQ) : (M1.uvec n k c).map (mapP (K := K)) = uvecK n k (mapP c) := by
  simp only [M1.uvec, uvecK, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp

lemma mcPowK_bc (C₀ : Curve) {f : PQ} (hf : G5.superF C₀ = some f) :
    mcPowK (C₀.baseChange K) = MaxCert.bc (M1.mcPow C₀) := by
  have hfK := cb_superF_bc K C₀ hf
  have hn : (Curve.baseChange K C₀).n = C₀.n := rfl
  simp only [mcPowK, hfK, M1.mcPow, hf, mcDiagK, M1.mcDiag, MaxCert.bc, hn]
  congr 1
  · simp
  · simp only [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    split_ifs
    · rw [mapP_uvec, map_pow, show mapP (K := K) pX = pXK by simp [pX, pXK]]
    · rw [mapP_uvec, mapP_pshift]

theorem prinK_basisFacts (C₀ : Curve) [Fact (Irreducible C₀.toPolyK)]
    [Fact (Irreducible (C₀.baseChange K).toPolyK)] (hS : M1.superM1 C₀ = true) :
    Risch.GC.K.BasisFacts (C₀.baseChange K) (powBK (C₀.baseChange K).n) (mcPowK (C₀.baseChange K)) := by
  obtain ⟨f, hf, -⟩ := M1.squarefree_of_superM1 hS
  rw [mcPowK_bc C₀ hf, show (C₀.baseChange K).n = C₀.n from rfl, ← powBK_bc]
  exact cb_basisFacts_powB K C₀ hS

theorem prinK_span (C₀ : Curve) [Fact (Irreducible C₀.toPolyK)]
    [Fact (Irreducible (C₀.baseChange K).toPolyK)] (hS : M1.superM1 C₀ = true) :
    (powBK (K := K) (C₀.baseChange K).n).span (C₀.baseChange K) =
      (integralClosure (Polynomial K) (FF (C₀.baseChange K))).toSubmodule := by
  rw [show (C₀.baseChange K).n = C₀.n from rfl, ← powBK_bc]
  exact cb_powB_span K C₀ hS

end Risch.AlgC.M2
