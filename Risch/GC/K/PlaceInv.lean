import Risch.GC.K.SepRead
import Risch.GC.K.Fibre

/-!
# ADR 0038 amendment G (W3): `e` and `deg μ` are invariants of the place

* `placeW_natDegree_mu`: a checked witness's `deg μ` is `deg π · f(P)` (the proof of ADR 0029's
  `placeW_inertiaDeg`, with its tower identity exported instead of the quotient).
* `placeIs_e_deg`: two checked witnesses over `π` naming the same prime have the same `e` and the same
  `deg μ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly

section Facts

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {π : (Poly K)}
  {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
  (hmax : BasisFacts C B mc) (h : checkPlaceK S C B π w = true)
variable (pc : PlaceCheck S C B π w)

include pc hmax in
lemma placeW_natDegree_mu [(placeW hε).IsMaximal] [(placeW hε).LiesOver (Ideal.span {CPolynomial.toPoly π})] :
    w.μ.natDegree = π.natDegree * (placeW hε).inertiaDeg K[X] := by
  have hirr := S.sound _ _ pc.πIrr
  haveI hπmax : (Ideal.span {CPolynomial.toPoly π}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {CPolynomial.toPoly π}) (placeW hε)]
  letI : Field (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) := Ideal.Quotient.field _
  have hπ0 : resW hε (algebraMap K[X] (OC C) (CPolynomial.toPoly π)) = 0 := by
    rw [RingHom.comp_apply, sigma_algebraMap, constantCoeff_rhoW pc.e_pos,
      ev2_pi (monic_of_lc pc.μlc) pc.α_root]
  let ρb : (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) →+* Kμ w.μ :=
    Ideal.Quotient.lift _ ((resW hε).comp (algebraMap K[X] (OC C))) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, map_mul, map_mul, hπ0, mul_zero])
  letI : Algebra (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) (Kμ w.μ) := ρb.toAlgebra
  let eL : (OC C ⧸ placeW hε) ≃+* Kμ w.μ :=
    (Ideal.quotEquivOfEq (ker_resW hε).symm).trans
      (RingHom.quotientKerEquivOfSurjective (resW_surjective hε hmax pc))
  let eA : (OC C ⧸ placeW hε) ≃ₐ[K[X] ⧸ Ideal.span {CPolynomial.toPoly π}] Kμ w.μ :=
    AlgEquiv.ofRingEquiv (f := eL) (fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
      rfl)
  rw [eA.toLinearEquiv.finrank_eq]
  haveI : IsScalarTower K (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) (Kμ w.μ) :=
    -- ADR 0057 (PlaceInv): the tower from `resW_C`, as `Ideal.lean`'s `placeW_inertiaDeg` (amendment B),
    -- not from `Subsingleton (ℚ →+* Kμ w.μ)`
    IsScalarTower.of_algebraMap_eq fun x => (resW_C hε pc x).symm
  have htower := Module.finrank_mul_finrank K (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) (Kμ w.μ)
  have hF : Module.finrank K (K[X] ⧸ Ideal.span {CPolynomial.toPoly π}) = π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]
    have := (AdjoinRoot.powerBasis hirr.ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim] at this
    exact this
  have hK : Module.finrank K (Kμ w.μ) = w.μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]
    have := (AdjoinRoot.powerBasis (S.sound _ _ pc.μIrr).ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim] at this
    convert this
  rw [hF, hK] at htower
  exact htower.symm

end Facts

section Inv

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}

/-- The ideal a checked witness names, with its `e` and `deg μ`. -/
lemma placeIs_facts (hmax : BasisFacts C B mc) {π : (Poly K)} {w : (PlaceWK K W)}
    (h : checkPlaceK S C B π w = true) {Q : Ideal (OC C)} (hQ : PlaceIs C w Q) :
    Q.IsMaximal ∧ Q.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧ Q.ramificationIdx K[X] = w.e ∧
      w.μ.natDegree = π.natDegree * Q.inertiaDeg K[X] := by
  have pc := placeCheck_of h
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hQ
  haveI := placeW_isMaximal hε pc
  haveI := placeW_liesOver hε pc
  obtain ⟨hu1, hu2⟩ := unif_facts hε hmax pc
  have hP : Q = placeW hε :=
    isPlaceValuation_unique hv (isPlaceValuation_of_uniformizer _ _ _ (zOC hmax w.unif) hu1 hu2)
  subst hP
  exact ⟨inferInstance, inferInstance, placeW_ramificationIdx hε hmax pc,
    placeW_natDegree_mu hε hmax pc⟩

/-- **`e` and `deg μ` are place invariants.** -/
lemma placeIs_e_deg (hmax : BasisFacts C B mc) {π : (Poly K)} {w w' : (PlaceWK K W)}
    (h : checkPlaceK S C B π w = true) (h' : checkPlaceK S C B π w' = true) {Q : Ideal (OC C)}
    (hQ : PlaceIs C w Q) (hQ' : PlaceIs C w' Q) : w.e = w'.e ∧ w.μ.natDegree = w'.μ.natDegree := by
  obtain ⟨-, -, he, hd⟩ := placeIs_facts hmax h hQ
  obtain ⟨-, -, he', hd'⟩ := placeIs_facts hmax h' hQ'
  exact ⟨he.symm.trans he', hd.trans hd'.symm⟩

end Inv

end Risch.GC.K
