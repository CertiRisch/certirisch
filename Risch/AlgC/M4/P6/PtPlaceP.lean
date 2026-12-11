import Risch.AlgC.M4.P6.PointsP

/-!
# ADR 0062 P6 (C, the reduction): every point over a fibre lies over a listed place

On a curve smooth over `K̄` (`𝒪 = K[x, y]`), a `T`-point `(ξ, η)` of `F^τ = 0` with `π^τ(ξ) = 0` lies over one of
the places listed in `π`'s checked fibre (`exists_listed_of_ptP`): the kernel of evaluation at the point is a prime of
`𝒪` over `(π)`, and a checked fibre lists every such prime (`fibre_complete_of_basis`).
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4

namespace Risch.AlgC.M4.P6

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : Risch.AlgC.IrrCertSystem K W}
variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {T : Type} [Field T] (τ : K →+* T)

/-- **A point over a fibre lies over a listed place.** -/
theorem exists_listed_of_ptP
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis K) (mc : MaxCert K) (hmax : BasisFacts C B mc) (fw : FibreWK K W)
    (hfw : checkFibreK S C B fw = true) (hπirr : Irreducible (CompPoly.CPolynomial.toPoly fw.π)) (ξ η : T)
    (h0 : evalAt (C.toPoly.map (mapRingHom τ)) ξ η = 0)
    (hπ : (CompPoly.CPolynomial.toPoly fw.π).eval₂ τ ξ = 0) :
    ∃ (i : Fin fw.places.length) (v : HeightOneSpectrum (OC C)),
      PlaceIs C (fw.places.get i) v.asIdeal ∧ OverPlσP τ C (.inl v) (.inl (ξ, η)) := by
  set π := CompPoly.CPolynomial.toPoly fw.π
  have h0' : eval₂ (eval₂RingHom τ ξ) η C.toPoly = 0 := by rw [← evalAt_map_eqτ]; exact h0
  set ev : AdjoinRoot C.toPoly →+* T := AdjoinRoot.lift (eval₂RingHom τ ξ) η h0'
  set e := RingEquiv.ofBijective (psiD C) ⟨psiD_injective C, psiD_surjective C hsm⟩
  have he : ∀ b, e.symm (psiD C b) = b := fun b => e.symm_apply_apply b
  set g : OC C →+* T := ev.comp e.symm.toRingHom
  have hg : ∀ Q : K[X][X], g (psiD C (AdjoinRoot.mk C.toPoly Q)) = eval₂ (eval₂RingHom τ ξ) η Q := fun Q => by
    change ev (e.symm (psiD C _)) = _
    rw [he, AdjoinRoot.lift_mk]
  have hC : ∀ q : K[X], algebraMap K[X] (OC C) q = psiD C (AdjoinRoot.mk C.toPoly (Polynomial.C q)) := fun q => by
    rw [psiD, AdjoinRoot.lift_mk, eval₂_C]
  have hπQ : algebraMap K[X] (OC C) π ∈ RingHom.ker g := by
    rw [RingHom.mem_ker, hC, hg, eval₂_C, coe_eval₂RingHom]; exact hπ
  have hQp : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  have hmaxπ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπirr
  have hcomap : Ideal.span {π} = (RingHom.ker g).comap (algebraMap K[X] (OC C)) := by
    refine hmaxπ.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hπQ
  obtain ⟨P, -, hP, hfacts, hcomp⟩ := fibre_complete_of_basis B mc hmax fw hfw
  obtain ⟨i, hi⟩ := hcomp (RingHom.ker g) hQp ⟨hcomap⟩
  have hne : P i ≠ ⊥ := by
    intro hb
    rw [hi, hb, Ideal.mem_bot] at hπQ
    exact hπirr.ne_zero (FaithfulSMul.algebraMap_injective K[X] (OC C) (by rw [map_zero]; exact hπQ))
  set v : HeightOneSpectrum (OC C) := ⟨P i, (hfacts i).1.isPrime, hne⟩
  refine ⟨i, v, hP i, h0, fun z b hz hlt => ?_⟩
  set zO := psiD C (AdjoinRoot.mk C.toPoly (bivOfVec b))
  have hzO : algebraMap (OC C) (FF C) zO = z := by rw [psiD_spec, toFFK_bivOfVec C z b hz]
  have hmem : zO ∈ RingHom.ker g := by
    rw [hi]; change zO ∈ v.asIdeal
    rw [← hzO] at hlt; exact (v.valuation_lt_one_iff_mem _).1 hlt
  rw [RingHom.mem_ker, hg, ← evalAt_map_eqτ, evalAt_bivOfVecτ] at hmem
  exact hmem

end Risch.AlgC.M4.P6
