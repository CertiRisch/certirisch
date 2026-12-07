import Risch.AlgC.M3.ResDivDefs3
import Risch.AlgC.M3.Fibre3
import Risch.AlgC.M3.FibreInf3Proof
import Risch.AlgC.M3.K1Texts3
import Risch.AlgC.M1.ResDivSpec

/-!
# ADR 0060 stage S3: the residue divisor's support on K1 (`resDivOf3`, M3-D14)

`resDivOf3`'s support passes `checkSuppP3` (M3-D11) on a K1 curve (`checkFibre_fibreOf3` at the
finite fibres, M3-S10 at infinity, `checkC01_mcPow3`/`checkC01_mcInf3` for the bases), its
multiplicities have the support's shape, and a support passing `checkSuppP3` has milestone 1's
`SuppFacts` (`checkSuppP3_facts`, with `powB_span3`). Cyclic-specific only through `kumSqf`.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Polynomial

local notation "tp" => CPolynomial.toPoly

lemma resDivOf3_m (F : FactorDeliverable) (inp : AlgInput) : 1 ≤ (resDivOf3 F inp).1 := denLcmL_pos _

lemma resDivOf3_s (F : FactorDeliverable) (inp : AlgInput) : (resDivOf3 F inp).2.1 =
    ⟨(factorQ (hermOf inp.C (gOf inp)).r.d).map fun pe => fibreOf F inp.C pe.1, fibreInfOf3 inp.C⟩ := rfl

end Risch.AlgC.M3

section
namespace Risch.AlgC.M1
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain Polynomial
open scoped Differential
open Risch.AlgC.M3
/-- **M3-K1-powB_span (`powB_span`; source: M1-S4 [P2, finite places]).** Generated K1 text (ADR 0060 part 2). -/
theorem powB_span3 (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true) :
    (powB C.n).span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by
  obtain ⟨f, hf, hsq⟩ := squarefree_of_kumSqf h
  exact powB_span_of C hf hsq
end Risch.AlgC.M1
end

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Polynomial

local notation "tp" => CPolynomial.toPoly

/-- A support passing `checkSuppP3` has milestone 1's `SuppFacts` (as `checkSuppP_facts`). -/
lemma checkSuppP3_facts {C : Curve} [Fact (Irreducible C.toPolyK)] {s : WSupp}
    (hs : checkSuppP3 C s = true) :
    SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) s := by
  simp only [checkSuppP3, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hsup, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  refine ⟨checkC01_basis h1, powB_span3 C hsup, checkC01_basis h2, h3, h4, h5,
    fun i j hi hj hij => ?_⟩
  have := h6 i (by simpa using hi) j (by simpa using hj)
  simp only [hij, false_or] at this
  simpa [lget, List.getD_eq_getElem?_getD, List.getElem?_map] using this

theorem checkSuppP3_resDivOf3 (F : FactorDeliverable) {inp : AlgInput} (hS : kumSqf inp.C = true)
    (hd : inp.den ≠ 0) : checkSuppP3 inp.C (resDivOf3 F inp).2.1 = true := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  have hh := checkHerm_hermOf3 inp.C hS (gOf inp) hd
  obtain ⟨hR0, -⟩ := herm_facts hh
  obtain ⟨-, hnd, hfac⟩ := factorQ_spec _ hR0
  rw [resDivOf3_s]
  unfold checkSuppP3
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.mem_range, List.length_map]
  refine ⟨⟨⟨⟨⟨⟨hS, checkC01_mcPow3 _ hS⟩, checkC01_mcInf3 _ hS⟩, ?_⟩, checkFibre_fibreInfOf3 _ hS⟩, rfl⟩, ?_⟩
  · intro fw hfw
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hfw
    exact checkFibre_fibreOf3 F _ hS _ (hfac pe hpe).1 (hfac pe hpe).2.1
  · intro i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have hπ : ∀ k (hk : k < (factorQ (hermOf inp.C (gOf inp)).r.d).length),
          lget (((factorQ (hermOf inp.C (gOf inp)).r.d).map fun pe => fibreOf F inp.C pe.1).map (·.π)) k =
            ((factorQ (hermOf inp.C (gOf inp)).r.d).map (·.1))[k]'(by simpa using hk) := by
        intro k hk
        simp [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, fibreOf_π]
      rw [hπ i hi, hπ j hj]
      intro heq
      exact hij ((hnd.getElem_inj_iff).1 heq)

theorem checkMults_resDivOf3 (F : FactorDeliverable) (inp : AlgInput) :
    checkMults (resDivOf3 F inp).2.1 (resDivOf3 F inp).2.2 = true := by
  simp only [resDivOf3, fibreInfOf3, checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.length_map, and_true, true_and]
  intro fm hfm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  simp [List.getElem_zip]

end Risch.AlgC.M3
