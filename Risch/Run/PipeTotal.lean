import Risch.Run.NdWitSpec

/-!
# The pipeline's checks pass on honest data (ADR 0005 P10c, row 1; toward `paramAns_isSome`)

* `pipeData_linCons`: the LinearConstraints check passes on `pipeData`'s own data (exact division
  by the common denominator).
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K]

/-- The remainder `p − d·(p / d)` has degree below `deg d` (or is zero). -/
theorem sub_mul_divR_natDegree (p d : Poly K) (hd : d ≠ 0) :
    p - d * CompPoly.CPolynomial.divR p d = 0 ∨
      (p - d * CompPoly.CPolynomial.divR p d).natDegree < d.natDegree := by
  have hd' : d.toPoly ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff d).not.mpr hd
  have hP : (p - d * CompPoly.CPolynomial.divR p d).toPoly = p.toPoly % d.toPoly := by
    rw [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul, toPoly_divR,
      EuclideanDomain.mod_eq_sub_mul_div]
  by_cases h0 : p - d * CompPoly.CPolynomial.divR p d = 0
  · exact Or.inl h0
  · right
    have h0' : (p - d * CompPoly.CPolynomial.divR p d).toPoly ≠ 0 :=
      (CompPoly.CPolynomial.toPoly_eq_zero_iff _).not.mpr h0
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly d]
    rw [hP] at h0' ⊢
    exact natDegree_lt_natDegree h0' (Polynomial.degree_mod_lt _ hd')

/-- **LinearConstraints passes on `pipeData`'s own data.** -/
theorem pipeData_linCons [Differential K] (η₀ : K) {m : ℕ} (gr : Fin m → RatFn K) :
    linConsCheckX (pipeData η₀ gr).d ((pipeData η₀ gr).nx η₀ gr).2.2 (pipeData η₀ gr).qd
      (pipeData η₀ gr).q (pipeData η₀ gr).r = true := by
  set g₁ := ((pipeData η₀ gr).nx η₀ gr).2.2
  obtain ⟨hd, hdvd⟩ := foldr_lcmX_spec g₁ (List.finRange m)
  simp only [linConsCheckX, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, Bool.or_eq_true, true_implies]
  refine ⟨hd, fun i => ⟨⟨eq_mul_divR_of_dvd (hdvd i (List.mem_finRange i)), ?_⟩, ?_⟩⟩
  · exact (add_sub_cancel _ _).symm
  · exact (sub_mul_divR_natDegree _ _ hd).imp id decide_eq_true

end Risch.Run
