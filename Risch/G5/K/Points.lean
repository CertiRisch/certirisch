import Risch.G5.K.OCEquiv

/-!
# K0-3: ADR 0038 P4, part 5 (step 3) over `K`: points and places

For a checked place `w` (expansion `ε`, residue map `res : OC → K(θ)`) and a map
`σ : K(θ) → L`, `σ ∘ res` is the evaluation of `OC` at the point `(σ α, σ ys₀)`, coefficients through
`σ.comp (algebraMap K K(θ))` (`lift_res_eq_evPtK`; class B, D-4: `evPtσ` takes the coefficient map,
instantiated as `σ.comp (algebraMap K _)`, no hypothesis): both are ring homs agreeing on `K`, `x` and
`y`. When `σ` is injective, the kernel of that evaluation is `w`'s prime (`ker_evPtK`). Also
`deg π ≤ deg μ` (`natDegree_pi_leK`: `α` has minimal polynomial `π` over `K`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial IsDedekindDomain CompPoly

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
  {π : Poly K} {w : PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)}
  (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)

/-- **`deg π ≤ deg μ`**: `α ∈ K(θ)` is a root of the irreducible monic `π`. -/
lemma natDegree_pi_leK (pc : Risch.GC.K.PlaceCheck (S := S) C B π w) :
    (CPolynomial.toPoly π).natDegree ≤ (CPolynomial.toPoly w.μ).natDegree := by
  have hμm : (CPolynomial.toPoly w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  have hπirr := S.sound _ _ pc.πIrr
  have hπm : (CPolynomial.toPoly π).Monic := Risch.GC.K.monic_of_lc pc.πlc
  have hroot : aeval (Risch.GC.K.ev w.μ w.α) (CPolynomial.toPoly π) = 0 := by
    have := Risch.GC.K.ev2_pi hμm pc.α_root
    rwa [Risch.GC.K.ev2, ← aeval_def] at this
  have hmin : minpoly K (Risch.GC.K.ev w.μ w.α) = CPolynomial.toPoly π :=
    (minpoly.eq_of_irreducible_of_monic hπirr hroot hπm).symm
  have hne := (Fact.out : Irreducible (CPolynomial.toPoly w.μ)).ne_zero
  have : Module.Finite K (Risch.GC.K.Kμ w.μ) := (AdjoinRoot.powerBasis hne).finite
  rw [← hmin]
  calc (minpoly K (Risch.GC.K.ev w.μ w.α)).natDegree ≤ Module.finrank K (Risch.GC.K.Kμ w.μ) :=
        minpoly.natDegree_le _
    _ = (CPolynomial.toPoly w.μ).natDegree := by
        rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim]

include hε in
lemma ys_pow_liftK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (he : 1 ≤ w.e)
    (hys : 0 < w.ys.length) {L : Type*} [Field L] [CharZero L] (σ : Risch.GC.K.Kμ w.μ →+* L) :
    σ (Risch.GC.K.ev w.μ (lget w.ys 0)) ^ C.n =
      (CPolynomial.toPoly f).eval₂ (σ.comp (algebraMap K (Risch.GC.K.Kμ w.μ)))
        (σ (Risch.GC.K.ev w.μ w.α)) := by
  have := congrArg σ (ev_ys_powK hε f hf he hys)
  rwa [map_pow, lift_ev2K] at this

include hε in
/-- **`σ ∘ res` is evaluation at the point `(σ α, σ ys₀)`**, coefficients through
`σ.comp (algebraMap K _)`. -/
theorem lift_res_eq_evPtK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (he : 1 ≤ w.e) (hys : 0 < w.ys.length)
    {L : Type*} [Field L] [CharZero L] (σ : Risch.GC.K.Kμ w.μ →+* L) :
    σ.comp (Risch.GC.K.resW hε) = evPtσ C f hf gw hgw (σ.comp (algebraMap K (Risch.GC.K.Kμ w.μ)))
      (σ (Risch.GC.K.ev w.μ w.α)) (σ (Risch.GC.K.ev w.μ (lget w.ys 0)))
      (ys_pow_liftK hε f hf he hys σ) := by
  set e := ocEquivK C f hf gw hgw
  have key : (σ.comp (Risch.GC.K.resW hε)).comp e.toRingHom =
      (evPtσ C f hf gw hgw _ _ _ (ys_pow_liftK hε f hf he hys σ)).comp e.toRingHom := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · refine Polynomial.ringHom_ext (fun q => ?_) ?_
      · have h1 : e (AdjoinRoot.of _ (Polynomial.C q)) =
            algebraMap K[X] (Risch.GC.K.OC C) (Polynomial.C q) := ocHom_ofK C _
        show σ (Risch.GC.K.resW hε (e (AdjoinRoot.of _ (Polynomial.C q)))) =
          evPtσ C f hf gw hgw _ _ _ (ys_pow_liftK hε f hf he hys σ)
            (e (AdjoinRoot.of _ (Polynomial.C q)))
        rw [h1, evPtσ_algebraMap, resW_algebraMapK hε he, lift_ev2K]
      · have h1 : e (AdjoinRoot.of _ X) = algebraMap K[X] (Risch.GC.K.OC C) X := ocHom_ofK C _
        show σ (Risch.GC.K.resW hε (e (AdjoinRoot.of _ X))) =
          evPtσ C f hf gw hgw _ _ _ (ys_pow_liftK hε f hf he hys σ) (e (AdjoinRoot.of _ X))
        rw [h1, evPtσ_algebraMap, resW_algebraMapK hε he, lift_ev2K]
    · have h1 : e (AdjoinRoot.root _) = Risch.GC.K.yOC C := ocHom_rootK C
      show σ (Risch.GC.K.resW hε (e (AdjoinRoot.root _))) =
        evPtσ C f hf gw hgw _ _ _ (ys_pow_liftK hε f hf he hys σ) (e (AdjoinRoot.root _))
      rw [h1, evPtσ_yOC, resW_yOCK hε hys]
  ext z
  obtain ⟨a, rfl⟩ := e.surjective z
  exact RingHom.congr_fun key a

include hε in
/-- **A point lies on one place:** for injective `σ`, the kernel of evaluation at `(σ α, σ ys₀)` is
`w`'s prime. -/
theorem ker_evPtK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (he : 1 ≤ w.e) (hys : 0 < w.ys.length)
    {L : Type*} [Field L] [CharZero L] (σ : Risch.GC.K.Kμ w.μ →+* L) :
    RingHom.ker (evPtσ C f hf gw hgw (σ.comp (algebraMap K (Risch.GC.K.Kμ w.μ)))
      (σ (Risch.GC.K.ev w.μ w.α)) (σ (Risch.GC.K.ev w.μ (lget w.ys 0)))
      (ys_pow_liftK hε f hf he hys σ)) = Risch.GC.K.placeW hε := by
  rw [← lift_res_eq_evPtK hε f hf gw hgw he hys σ, ← Risch.GC.K.ker_resW hε]
  ext z
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  exact ⟨fun h => σ.injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

end Risch.G5.K
