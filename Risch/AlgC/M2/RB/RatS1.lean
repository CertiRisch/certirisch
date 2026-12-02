import Risch.AlgC.M2.RB.Run2Eq
import Risch.AlgC.M1.ResRational
import Risch.Rational.Complete

/-!
# ADR 0058 part B, B5 (for M2-S1): the rational-residue path where `ratCert` answers is part A's

`S1_of_ratCert`: if `ratCert (red inp)` answers (the rational part's log resultant splits over ℚ,
`logResultant_splits_of_integral`) and every factor of the upper part's residue polynomial is linear,
`inp` is in `S1`; so M2-S13 makes the run part A's.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial

set_option linter.unusedSectionVars false

/-- **`ratCert` answers and the upper residues are rational: `S1`.** -/
theorem S1_of_ratCert (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    {c : IntegralCert ℚ} (hrc : ratCert (red inp) = some c)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true) :
    S1 inp := by
  refine ⟨hS, hd, (resRational_iff inp hS hd).1 ?_⟩
  simp only [resRational, Bool.and_eq_true]
  refine ⟨?_, hU⟩
  have hd' : (red inp).den ≠ 0 := hd
  have hres : integrateRational (g0Fn (red inp) hd') = .integral c := by
    unfold ratCert at hrc; rw [dif_neg hd'] at hrc
    split at hrc
    · rename_i c' hc'; cases hrc; exact hc'
    · cases hrc
  have hspl := logResultant_splits_of_integral hres
  rw [logResultant_decompose] at hspl
  by_cases h0 : (Risch.decompose (g0Fn (red inp) hd')).2.2.2.natDegree = 0
  · have : resPolyQ (red inp) = 1 := by simp only [resPolyQ, dif_neg hd', if_pos h0]
    rw [this]
    refine (factorQ_linear_iff (Ck := AlgebraicClosure ℚ) _ one_ne_zero).2 fun z hz => ?_
    simp [CPolynomial.toPoly_one] at hz
  · have hdeg := (Risch.decompose_spec (g0Fn (red inp) hd')).2.2.2.2 h0
    have hP : resPolyQ (red inp) =
        Risch.Poly.rtResultant (Risch.decompose (g0Fn (red inp) hd')).2.2.1
          (Risch.decompose (g0Fn (red inp) hd')).2.2.2 := by
      simp only [resPolyQ, dif_neg hd', if_neg h0]
    have hP0 : resPolyQ (red inp) ≠ 0 := by
      rw [hP]; intro h; exact Risch.rtResultant_toPoly_ne_zero _ h0 (by rw [h]; rfl)
    have hspl' : (CPolynomial.toPoly (resPolyQ (red inp))).Splits := by
      rw [hP, Risch.Poly.toPoly_rtResultant _ _ hdeg]; exact hspl
    have htp0 : CPolynomial.toPoly (resPolyQ (red inp)) ≠ 0 := fun h =>
      hP0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
    refine (factorQ_linear_iff (Ck := AlgebraicClosure ℚ) _ hP0).2 fun z hz => ?_
    have hzr : ((CPolynomial.toPoly (resPolyQ (red inp))).map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot z :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero htp0)).1 hz
    obtain ⟨r, hr⟩ := hspl'.mem_range_of_isRoot htp0 hzr
    exact ⟨r, hr⟩

end Risch.AlgC.M2

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1

lemma solveRest_mu {inp J : AlgInput} {extra : List (PQ × AElt)} {a : AlgAntider}
    (h : solveRest inp J extra = .integral a) : a.μ = pX := by
  unfold solveRest at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

lemma resBranch_mu {inp J : AlgInput} {hS : superM1 J.C = true} {a : AlgAntider}
    (h : resBranch inp J hS = .integral a) : a.μ = pX := by
  unfold resBranch at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact solveRest_mu h
  · cases h

lemma resBranchRA_mu {inp J : AlgInput} {hS : superM1 J.C = true} {a : AlgAntider}
    (h : resBranchRA inp J hS = .integral a) : a.μ = pX := by
  unfold resBranchRA at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact solveRest_mu h
  · cases h

/-- **Part A's `integral` answers have `μ = z`.** -/
lemma integrateA_mu {inp : AlgInput} {a : AlgAntider} (h : integrateA inp = .integral a) :
    a.μ = pX := by
  unfold integrateA at h
  split_ifs at h with hS hd hrat hmono
  · exact solveRest_mu h
  · unfold resBranchA at h
    split at h
    · exact resBranch_mu h
    · exact resBranchRA_mu h

end Risch.AlgC.M2
