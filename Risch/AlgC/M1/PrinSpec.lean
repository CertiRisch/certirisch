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

/-- **`L(0) = ℚ`** (amendment D, review L-2 (b)): a function with no poles is a rational constant.
It is integral, so it has power-basis coordinates (`powB_span`); a nonzero coordinate `uₖ` with
`k ≥ 1` or `deg uₖ ≥ 1` would give a pole at infinity (`ord_phi_vec`). -/
lemma eq_const_of_noPoles (C : Curve) [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (z : FF C)
    (hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (OC C), v.valuation (FF C) z ≤ 1)
    (hinf : ∀ w : InfPlace C, Place.val C (.inr w) z ≤ 1) :
    ∃ q : ℚ, z = algebraMap (Polynomial ℚ) (FF C) (Polynomial.C q) := by
  classical
  obtain ⟨T, hT, hn2, hd2, hgcd, -, hdat⟩ := infData_facts hS
  have hT0 : CPolynomial.toPoly T ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
  have hzint : z ∈ integralClosure (Polynomial ℚ) (FF C) := by
    obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) z hfin
    rw [← hy]; exact y.2
  obtain ⟨u, -, hu⟩ := exists_coords_powB C hS z hzint
  by_cases hpos : ∃ k < C.n, CPolynomial.toPoly (lget u k) ≠ 0 ∧ (1 ≤ k ∨ 1 ≤ (lget u k).natDegree)
  · exfalso
    obtain ⟨k, hk, hk0, hcond⟩ := hpos
    have hk0' : lget u k ≠ 0 := fun h => hk0 (by rw [h, CPolynomial.toPoly_zero])
    have sf := checkSuppP_facts (checkSuppP_fibreInfOf C hS)
    have hmem : (0 : ℕ) < (fibreInfOf C).places.length := by simp [fibreInfOf]
    have pc : PlaceCheck C.atInf (biInf C) pX (infWOf (infData C)) :=
      placeCheck_of ((checkFibre_spec sf.fibInf).1 _ (by simp [fibreInfOf]))
    have : Fact (Irreducible (CPolynomial.toPoly (infWOf (infData C)).μ)) :=
      ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
    have : Fact (Irreducible (CPolynomial.toPoly ((fibreInfOf C).places.get ⟨0, hmem⟩).μ)) :=
      ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
    obtain ⟨w, ε, hε, -, -, hbr⟩ := val_bridge_inf_of C (biInf C) (mcInf C) sf.inf (fibreInfOf C) rfl sf.fibInf
      ⟨0, hmem⟩
    have hWe : (infWOf (infData C)).e = C.n := by simp only [hdat]
    obtain ⟨k₀, hk₀, hk₀0, hmax0, hordv⟩ := ord_phi_vec hε pc hT hT0 hgcd hWe (by omega) u ⟨k, hk, hk0'⟩
    have h0 := (hbr z 0).1 (by simpa using hinf w)
    rw [← hu, vecL_powB] at h0
    erw [hordv] at h0
    simp only [neg_zero, Nat.cast_add, Nat.cast_mul] at h0
    have h1 := hmax0 k hk hk0'
    have hle : ((C.n * (lget u k₀).natDegree + T.natDegree * k₀ : ℕ) : ℤ) ≤ 0 := by
      have := WithTop.coe_le_coe.1 h0; push_cast at this ⊢; linarith
    rcases hcond with hk1 | hd1
    · have : 2 * 1 ≤ T.natDegree * k := Nat.mul_le_mul hd2 hk1
      omega
    · have : 2 * 1 ≤ C.n * (lget u k).natDegree := Nat.mul_le_mul hn2 hd1
      omega
  · push_neg at hpos
    refine ⟨(CPolynomial.toPoly (lget u 0)).coeff 0, ?_⟩
    rw [← hu, vecL_powB, Finset.sum_eq_single 0]
    · rw [pow_zero, mul_one]
      congr 1
      by_cases h0 : CPolynomial.toPoly (lget u 0) = 0
      · rw [h0]; simp
      · have hd := hpos 0 (by omega) h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero (p := CPolynomial.toPoly (lget u 0))
          (by rw [← CPolynomial.natDegree_toPoly]; omega)]
        simp
    · intro k hk hk0
      by_cases h0 : CPolynomial.toPoly (lget u k) = 0
      · rw [h0, map_zero, zero_mul]
      · exact absurd (hpos k (Finset.mem_range.1 hk) h0) (by omega)
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end Risch.AlgC.M1
