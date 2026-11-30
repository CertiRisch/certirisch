import Risch.AlgC.M2.RB.RatPart

/-!
# ADR 0058 part B, stage B2: the residue factors

Signed off with part B v3 (2026-11-30): Appendix A, B.4's M2-D7 `resFactors` (verbatim) and M2-S7c
`resFactors_spec` (the call-site facts for every `Rᵢ`: distinct, monic, irreducible, nonconstant, roots
of the residue polynomial), here proved from `factorQ_spec`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.AlgC.M2

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1

local notation "tp" => CPolynomial.toPoly

/-- **M2-D7 (v1 text; M-6: guarded in Appendix B).** The residue polynomial's irreducible factors
over ℚ, monic. -/
def resFactors (inp : AlgInput) : List PQ :=
  (factorQ (resPoly (upper (red inp)))).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1

/-- `factorQ`'s factors are already monic: the normalization is the identity. -/
lemma resFactors_eq (inp : AlgInput) :
    resFactors inp = (factorQ (resPoly (upper (red inp)))).map (·.1) := by
  by_cases h0 : resPoly (upper (red inp)) = 0
  · simp [resFactors, h0, factorQ]
  refine List.map_congr_left fun fe hfe => ?_
  rw [((factorQ_spec _ h0).2.2 fe hfe).1, inv_one]
  exact CPolynomial.toPoly_injective (by
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])

/-- **M2-S7c (new; the call-site facts for every `Rᵢ`, sweep).** On G5's curves with a residue,
the factors are monic, irreducible, pairwise distinct, nonconstant, and their roots are the roots
of the residue polynomial (`factorQ_spec`). -/
theorem resFactors_spec (inp : AlgInput) (h : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hR : isMonoZ (resPoly (upper (red inp))) = false) :
    (resFactors inp).Nodup ∧ ∀ Ri ∈ resFactors inp, (CPolynomial.toPoly Ri).Monic ∧
      Irreducible (CPolynomial.toPoly Ri) ∧ 1 ≤ Ri.natDegree ∧
      ∀ {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (ρ : Ck),
        cval ρ Ri = 0 → cval ρ (resPoly (upper (red inp))) = 0 := by
  set g := resPoly (upper (red inp))
  rw [resFactors_eq]
  by_cases h0 : g = 0
  · rw [show factorQ g = [] by unfold factorQ; simp [h0]]; simp
  obtain ⟨-, hnd, hfac⟩ := factorQ_spec g h0
  refine ⟨hnd, fun Ri hRi => ?_⟩
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hRi
  obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
  have hmon : (tp fe.1).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  refine ⟨hmon, hirr, ?_, fun {Ck} _ _ _ ρ hρ => ?_⟩
  · rw [CPolynomial.natDegree_toPoly]; exact hirr.natDegree_pos
  · have hmem : ρ ∈ rootsZ Ck fe.1 := (mem_rootsZ (ne_zero_of_lc hlc) ρ).2 hρ
    exact (mem_rootsZ h0 ρ).1 ((mem_rootsZ_iff_factorQ h0 ρ).2 ⟨fe, hfe, hmem⟩)

end Risch.AlgC.M2
