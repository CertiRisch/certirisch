import Risch.AlgC.M1.PrinOf

/-!
# ADR 0054 stage M1e: M1-S11 `prinOf_spec` (amendment D)

The first conjunct is `prinOf`'s self-check (`prinOf_sound`). The second (completeness under
`precP`) is assembled from the semantic linearity of the order conditions, the coordinates of
`a·δ`, `L(0) = ℚ`, the inverse, and the exact readings.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear

/-- **M1-S11, first conjunct:** `prinOf` answers only certificates that pass `checkPrinP`. -/
theorem prinOf_sound (C : Curve) (s : WSupp) (mD : Mults) (pc : PCert) (h : prinOf C s mD = some pc) :
    checkPrinP C s mD (Mults.zeroOn s) pc = true := by
  unfold prinOf at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split_ifs at h with hc
      · rw [Option.some_inj] at h; rw [← h]; exact hc

/-- Every integral element has coordinates in the power basis (M1-S4). -/
lemma exists_coords_powB (C : Curve) [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (z : FF C)
    (hz : z ∈ integralClosure (Polynomial ℚ) (FF C)) :
    ∃ u : List PQ, u.length = C.n ∧ vecL (powB C.n) C u = z := by
  have hspan := powB_span C hS
  have hz' : z ∈ (powB C.n).span C := by rw [hspan]; exact hz
  rw [OrderBasis.span, Submodule.mem_span_range_iff_exists_fun] at hz'
  obtain ⟨β, hβ⟩ := hz'
  have hmax := checkC01_basis (checkC01_mcPow C hS)
  refine ⟨(List.range C.n).map fun i => if h : i < C.n then
      CPolynomial.ringEquiv.symm (β ⟨i, h⟩) else 0, by simp, ?_⟩
  rw [← hβ, ← bv_eq_elem hmax, vecL]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have e : ∀ p : Polynomial ℚ, CPolynomial.toPoly (CPolynomial.ringEquiv.symm p) = p := fun p => by
    have := CPolynomial.ringEquiv_apply (R := ℚ) (CPolynomial.ringEquiv.symm p)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  simp [lget, List.getD_eq_getElem?_getD, i.2, e]

end Risch.AlgC.M1
