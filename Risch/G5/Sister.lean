import Risch.G5.Unram

/-!
# ADR 0038 P4, part 7: the place through a point of `A`'s fibre

For the fibre `fw` over `x − x_A` (checked) and a point `(x_A, η)` of the curve over `ℚ_p` with
`η ≠ 0`, the kernel of evaluation at the point is a prime above `x − x_A`, hence one of `fw`'s places
`w` (`fibre_complete`); the residue map of `w` factors the evaluation (`RingHom.liftOfSurjective`), so
`w` has a root `z₀ ∈ ℚ_p` of `μ` with `α(z₀) = x_A`, `ys₀(z₀) = η`; and `e_w = 1` (`e_eq_one`).
These are P3b's hypotheses at the point (`exists_place_of_point`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

variable {p : ℕ} [Fact p.Prime]

/-- **The place through a point of the fibre over `x − x_A`.** -/
theorem exists_place_of_point_of (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (B : OrderBasis) (mc : MaxCert)
    (hB : BasisFacts C B mc) (fw : FibreW) (hfw : checkFibre C B fw = true) (xA : ℚ)
    (hπ : CPolynomial.toPoly fw.π = X - Polynomial.C xA) (η : ℚ_[p]) (hη0 : η ≠ 0)
    (hη : η ^ C.n = aeval ((xA : ℚ) : ℚ_[p]) (CPolynomial.toPoly f)) :
    ∃ (i : Fin fw.places.length) (v : HeightOneSpectrum (OC C)) (z₀ : ℚ_[p]),
      PlaceIs C (fw.places.get i) v.asIdeal ∧ (fw.places.get i).e = 1 ∧
      (qpPoly p (fw.places.get i).μ).eval z₀ = 0 ∧
      (qpPoly p (fw.places.get i).α).eval z₀ = ((xA : ℚ) : ℚ_[p]) ∧
      (qpPoly p (lget (fw.places.get i).ys 0)).eval z₀ = η ∧
      RingHom.ker (evPt C f hf gw hgw ((xA : ℚ) : ℚ_[p]) η hη) = v.asIdeal := by
  classical
  have hmax := hB
  set evp := evPt C f hf gw hgw ((xA : ℚ) : ℚ_[p]) η hη
  set Q := RingHom.ker evp
  have hQp : Q.IsPrime := RingHom.ker_isPrime evp
  -- `Q` lies over `(x − x_A)`
  have hxA : algebraMap ℚ[X] (OC C) (X - Polynomial.C xA) ∈ Q := by
    rw [RingHom.mem_ker, evPt_algebraMap]
    simp [eq_ratCast]
  have hlo : Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) := by
    rw [Ideal.liesOver_iff, hπ]
    have hmx := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C xA)
    refine hmx.eq_of_le (Ideal.IsPrime.under ℚ[X] Q).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact hxA
  obtain ⟨P, -, hP, hfacts, hcomp⟩ := fibre_complete_of_basis B mc hB fw hfw
  obtain ⟨i, hQi⟩ := hcomp Q hQp hlo
  obtain ⟨ε, hε, hv⟩ := hP i
  have pc : PlaceCheck C B fw.π (fw.places.get i) :=
    placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ i))
  have : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hys : 0 < (fw.places.get i).ys.length := by have := pc.unif.1; omega
  -- the residue map factors the evaluation
  have hPW : P i = placeW hε := eq_placeW hmax pc hε hv
  have hker : RingHom.ker (resW hε) ≤ RingHom.ker evp := by
    rw [ker_resW, ← hPW, ← hQi]
  set σ := (RingHom.liftOfSurjective (resW hε) (resW_surjective hε hmax pc)) ⟨evp, hker⟩
  have hσres : ∀ z, σ (resW hε z) = evp z := fun z =>
    RingHom.liftOfSurjective_comp_apply _ _ ⟨evp, hker⟩ z
  have he1 : 1 ≤ (fw.places.get i).e := pc.e_pos
  have hσα : σ (ev (fw.places.get i).μ (fw.places.get i).α) = ((xA : ℚ) : ℚ_[p]) := by
    have := hσres (algebraMap ℚ[X] (OC C) X)
    rw [resW_algebraMap hε he1, evPt_algebraMap, aeval_X] at this
    rwa [ev2, eval₂_X] at this
  have hσy : σ (ev (fw.places.get i).μ (lget (fw.places.get i).ys 0)) = η := by
    have := hσres (yOC C)
    rwa [resW_yOC hε hys, evPt_yOC] at this
  -- `σ` is evaluation at `z₀ = σ(θ)`
  set z₀ := σ (AdjoinRoot.root _)
  have hσev : ∀ a : PQ, σ (ev (fw.places.get i).μ a) = (qpPoly p a).eval z₀ := by
    intro a
    rw [ev_apply, ← AdjoinRoot.aeval_eq, aeval_def, Polynomial.hom_eval₂, qpPoly, eval_map]
    congr 1
    exact RingHom.ext_rat _ _
  refine ⟨i, ⟨P i, hfacts i |>.1.isPrime, ?_⟩, z₀, ⟨ε, hε, hv⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := hxA
    rw [hQi, h, Ideal.mem_bot] at h1
    have : (X - Polynomial.C xA : ℚ[X]) = 0 :=
      (FaithfulSMul.algebraMap_injective ℚ[X] (OC C)) (by rw [h1, map_zero])
    exact X_sub_C_ne_zero xA this
  · exact e_eq_one hε f hf gw hgw hmax pc hys σ (by rw [hσy]; exact hη0)
  · rw [← hσev, ev_apply, AdjoinRoot.mk_self, map_zero]
  · rw [← hσev]; exact hσα
  · rw [← hσev]; exact hσy
  · exact hQi

theorem exists_place_of_point (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (fw : FibreW) (hfw : checkFibre C B fw = true) (xA : ℚ)
    (hπ : CPolynomial.toPoly fw.π = X - Polynomial.C xA) (η : ℚ_[p]) (hη0 : η ≠ 0)
    (hη : η ^ C.n = aeval ((xA : ℚ) : ℚ_[p]) (CPolynomial.toPoly f)) :
    ∃ (i : Fin fw.places.length) (v : HeightOneSpectrum (OC C)) (z₀ : ℚ_[p]),
      PlaceIs C (fw.places.get i) v.asIdeal ∧ (fw.places.get i).e = 1 ∧
      (qpPoly p (fw.places.get i).μ).eval z₀ = 0 ∧
      (qpPoly p (fw.places.get i).α).eval z₀ = ((xA : ℚ) : ℚ_[p]) ∧
      (qpPoly p (lget (fw.places.get i).ys 0)).eval z₀ = η ∧
      RingHom.ker (evPt C f hf gw hgw ((xA : ℚ) : ℚ_[p]) η hη) = v.asIdeal := by
  classical
  exact exists_place_of_point_of (p := p) (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (f := f) (hf := hf) (gw := gw) (hgw := hgw) (B := B) (mc := mc) (fw := fw) (hfw := hfw) (xA := xA) (hπ := hπ) (η := η) (hη0 := hη0) (hη := hη)

end Risch.G5
