import Risch.G5.OCEquiv

/-!
# ADR 0038 P4, part 5: points and places

For a checked place `w` (expansion `ε`, residue map `res : OC → ℚ(θ)`) and an embedding
`σ : ℚ(θ) → L`, `σ ∘ res` is the evaluation of `OC` at the point `(σ α, σ ys₀)` (`lift_res_eq_evPt`):
both are ring homs agreeing on `x` and `y`. When `σ` is injective (`μ` is irreducible), the kernel of
that evaluation is `w`'s prime (`ker_evPt`): a point lies on one place. Also `deg π ≤ deg μ`
(`natDegree_pi_le`: `α` has minimal polynomial `π`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {π : PQ}
  {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

/-- **`deg π ≤ deg μ`**: `α ∈ ℚ(θ)` is a root of the irreducible monic `π`. -/
lemma natDegree_pi_le (pc : PlaceCheck C B π w) :
    (CPolynomial.toPoly π).natDegree ≤ (CPolynomial.toPoly w.μ).natDegree := by
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hπirr := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
  have hπm := monic_of_checkIrrQZ pc.πIrr
  have hroot : aeval (ev w.μ w.α) (CPolynomial.toPoly π) = 0 := by
    have := ev2_pi hμm pc.α_root
    rwa [ev2, ← aeval_def] at this
  have hmin : minpoly ℚ (ev w.μ w.α) = CPolynomial.toPoly π :=
    (minpoly.eq_of_irreducible_of_monic hπirr hroot hπm).symm
  have hne := (Fact.out : Irreducible (CPolynomial.toPoly w.μ)).ne_zero
  have : Module.Finite ℚ (Kμ w.μ) := (AdjoinRoot.powerBasis hne).finite
  rw [← hmin]
  calc (minpoly ℚ (ev w.μ w.α)).natDegree ≤ Module.finrank ℚ (Kμ w.μ) :=
        minpoly.natDegree_le _
    _ = (CPolynomial.toPoly w.μ).natDegree := by
        rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim]

include hε in
lemma ys_pow_lift (f : PQ) (hf : superF C = some f) (he : 1 ≤ w.e) (hys : 0 < w.ys.length)
    {L : Type*} [Field L] [CharZero L] (σ : Kμ w.μ →+* L) :
    σ (ev w.μ (lget w.ys 0)) ^ C.n = aeval (σ (ev w.μ w.α)) (CPolynomial.toPoly f) := by
  have := congrArg σ (ev_ys_pow hε f hf he hys)
  rwa [map_pow, lift_ev2] at this

include hε in
/-- **`σ ∘ res` is evaluation at the point `(σ α, σ ys₀)`.** -/
theorem lift_res_eq_evPt (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (he : 1 ≤ w.e) (hys : 0 < w.ys.length)
    {L : Type*} [Field L] [CharZero L] (σ : Kμ w.μ →+* L) :
    σ.comp (resW hε) = evPt C f hf gw hgw (σ (ev w.μ w.α)) (σ (ev w.μ (lget w.ys 0)))
      (ys_pow_lift hε f hf he hys σ) := by
  set e := ocEquiv C f hf gw hgw
  have key : (σ.comp (resW hε)).comp e.toRingHom =
      (evPt C f hf gw hgw _ _ (ys_pow_lift hε f hf he hys σ)).comp e.toRingHom := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · refine Polynomial.ringHom_ext (fun q => ?_) ?_
      · have h1 : e (AdjoinRoot.of _ (Polynomial.C q)) = algebraMap ℚ[X] (OC C) (Polynomial.C q) :=
          ocHom_of C _
        show σ (resW hε (e (AdjoinRoot.of _ (Polynomial.C q)))) =
          evPt C f hf gw hgw _ _ (ys_pow_lift hε f hf he hys σ) (e (AdjoinRoot.of _ (Polynomial.C q)))
        rw [h1, evPt_algebraMap, resW_algebraMap hε he, lift_ev2]
      · have h1 : e (AdjoinRoot.of _ X) = algebraMap ℚ[X] (OC C) X := ocHom_of C _
        show σ (resW hε (e (AdjoinRoot.of _ X))) = evPt C f hf gw hgw _ _ (ys_pow_lift hε f hf he hys σ) (e (AdjoinRoot.of _ X))
        rw [h1, evPt_algebraMap, resW_algebraMap hε he, lift_ev2]
    · have h1 : e (AdjoinRoot.root _) = yOC C := ocHom_root C
      show σ (resW hε (e (AdjoinRoot.root _))) = evPt C f hf gw hgw _ _ (ys_pow_lift hε f hf he hys σ) (e (AdjoinRoot.root _))
      rw [h1, evPt_yOC, resW_yOC hε hys]
  ext z
  obtain ⟨a, rfl⟩ := e.surjective z
  exact RingHom.congr_fun key a

include hε in
/-- **A point lies on one place:** for injective `σ`, the kernel of evaluation at `(σ α, σ ys₀)` is
`w`'s prime. -/
theorem ker_evPt (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (he : 1 ≤ w.e) (hys : 0 < w.ys.length)
    {L : Type*} [Field L] [CharZero L] (σ : Kμ w.μ →+* L) :
    RingHom.ker (evPt C f hf gw hgw (σ (ev w.μ w.α)) (σ (ev w.μ (lget w.ys 0)))
      (ys_pow_lift hε f hf he hys σ)) = placeW hε := by
  rw [← lift_res_eq_evPt hε f hf gw hgw he hys σ, ← ker_resW hε]
  ext z
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  exact ⟨fun h => σ.injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

end Risch.G5
