import Risch.AlgC.M3.JoinDefs3
import Risch.AlgC.M2.RB.ResFactors

/-! # ADR 0060 stage S3: M3-K1 `resFactors_spec3` (M2-S7c over the joined list, M3-D33) -/

section
namespace Risch.AlgC.M2
open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-resFactors_spec (`resFactors_spec`; source: M2-S7c [new; the call-site facts for every 'Rᵢ', sweep]).** Generated K1 text (ADR 0060 part 2). -/
theorem resFactors_spec3 (inp : AlgInput) (h : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hR : isMonoZ (Risch.AlgC.M3.resPoly3 inp) = false) :
    (Risch.AlgC.M3.resFactors3 inp).Nodup ∧ ∀ Ri ∈ Risch.AlgC.M3.resFactors3 inp, (CPolynomial.toPoly Ri).Monic ∧
      Irreducible (CPolynomial.toPoly Ri) ∧ 1 ≤ Ri.natDegree ∧
      ∀ {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (ρ : Ck),
        cval ρ Ri = 0 → cval ρ (Risch.AlgC.M3.resPoly3 inp) = 0 := by
  set g := Risch.AlgC.M3.resPoly3 inp
  have heq : Risch.AlgC.M3.resFactors3 inp = (factorQ g).map (·.1) := by
    by_cases h0 : g = 0
    · simp [Risch.AlgC.M3.resFactors3, g, h0, factorQ]
    refine List.map_congr_left fun fe hfe => ?_
    rw [((factorQ_spec _ h0).2.2 fe hfe).1, inv_one]
    exact CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
  rw [heq]
  by_cases h0 : g = 0
  · rw [show factorQ g = [] by unfold factorQ; simp [h0]]; simp
  obtain ⟨-, hnd, hfac⟩ := factorQ_spec g h0
  refine ⟨hnd, fun Ri hRi => ?_⟩
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hRi
  obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
  have hmon : (CPolynomial.toPoly fe.1).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  refine ⟨hmon, hirr, ?_, fun {Ck} _ _ _ ρ hρ => ?_⟩
  · rw [CPolynomial.natDegree_toPoly]; exact hirr.natDegree_pos
  · have hmem : ρ ∈ rootsZ Ck fe.1 := (mem_rootsZ (ne_zero_of_lc hlc) ρ).2 hρ
    exact (mem_rootsZ h0 ρ).1 ((mem_rootsZ_iff_factorQ h0 ρ).2 ⟨fe, hfe, hmem⟩)
end Risch.AlgC.M2
end
