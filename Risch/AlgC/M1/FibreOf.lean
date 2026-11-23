import Risch.AlgC.M1.FibreNF
import Risch.AlgC.M1.ResFree

/-!
# ADR 0054 stage M1c: the fibre producer is complete (M1-S5, M1-S5c)

`fibreOf F C π` passes `checkFibre` on the power basis for every monic irreducible `π`
(`checkFibre_fibreOf`, M1-S5): the closed-form totally ramified place over `π ∣ T`
(`checkFibre_ram`), the rational fibre over `deg π = 1` (`checkFibre_fibreQ`), and the fibre from
F2's factorization over `deg π ≥ 2` (`checkFibre_fibreNF`). With amendment B's pin `fibreOf_π`
and the basis facts (M1-S4c), every place over `π` is listed with its `e` and `f`
(`fibreOf_places`, M1-S5c, by `fibre_complete_of_basis`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

/-- **M1-S5 (P3 complete, finite; against the power basis).** -/
theorem checkFibre_fibreOf (F : FactorDeliverable) (C : Curve) (h : superM1 C = true) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :
    checkFibre C (powB C.n) (fibreOf F C π) = true := by
  obtain ⟨T, s, t, hT, hbez, -, -⟩ := superM1_data h
  unfold fibreOf
  rw [hT]
  simp only []
  split_ifs with h1 h2
  · -- `π ∣ T`: the totally ramified place
    have hdvd : T % π = 0 := beq_iff_eq.1 h1
    have : Fact (Irreducible (tp π)) := ⟨hirr⟩
    have hπT : ev π T = 0 := by
      rw [ev_apply, AdjoinRoot.mk_eq_zero]
      have := congrArg CPolynomial.toPoly hdvd
      rw [CPolynomial.toPoly_zero, toPoly_mod_monic (monic_of_lc hπ)] at this
      exact EuclideanDomain.mod_eq_zero.1 this
    have hT' : ev π (CPolynomial.derivative T) ≠ 0 := by
      intro h0
      have := congrArg (ev π) hbez
      rw [map_add, map_mul, map_mul, hπT, h0, mul_zero, mul_zero, add_zero, map_one] at this
      exact zero_ne_one this
    exact checkFibre_ram hT π hπ hirr hπT hT'
  · exact checkFibre_fibreQ hT π hπ hirr h2 (by simpa using h1)
  · exact checkFibre_fibreNF F hT π hπ hirr (by omega) (by simpa using h1)

/-- **M1-S5c (amendment B; the spike's corollary).** All places over `π` are listed, each with its
expansion and valuation, ramification index and inertia degree. -/
theorem fibreOf_places (F : FactorDeliverable) (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) (π : PQ) (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :
    ∃ P : Fin (fibreOf F C π).places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly ((fibreOf F C π).places.get i).μ)),
        IsExpansion C ((fibreOf F C π).places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = ((fibreOf F C π).places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = ((fibreOf F C π).places.get i).μ.natDegree / π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃ i, Q = P i := by
  have hc := fibre_complete_of_basis (powB C.n) (mcPow C) (checkC01_basis (checkC01_mcPow C h))
    (fibreOf F C π) (checkFibre_fibreOf F C h π hπ hirr)
  rw [fibreOf_π] at hc
  exact hc

end Risch.AlgC.M1
