import Risch.G5.K.RedCard

/-!
# ADR 0058 part A, S3: the points over a witnessed place, from the witness alone (for B2, B3)

`overPl_iff_root_ofσ'` is S2's `overPl_iff_root_ofσ` (`Risch/G5/K/RedCard.lean`) with its support
hypotheses (`SuppFacts`, `fw ∈ s.fins`, `w ∈ fw.places`) replaced by the two facts its proof reads from
them: the basis facts and the witness's place check. B2 builds the support from these witnesses, so it
cannot assume the support first. Proof verbatim.
-/

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

set_option synthInstance.maxHeartbeats 200000 in
theorem overPl_iff_root_ofσ' (σ : K →+* 𝕂) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (hmax : Risch.GC.K.BasisFacts C B mc) (π : Poly K)
    (w : PlaceWK K W) (pc : Risch.GC.K.PlaceCheck S C B π w) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hv : PlaceIs C w v.asIdeal)
    (P : G5.PtK 𝕂) :
    OverPlσ σ C f (.inl v) P ↔ ∃ θ : 𝕂, (CPolynomial.toPoly w.μ).eval₂ σ θ = 0 ∧
      P = some ((CPolynomial.toPoly w.α).eval₂ σ θ, (CPolynomial.toPoly (lget w.ys 0)).eval₂ σ θ) := by
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have he := pc.e_pos
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  obtain ⟨ε, hε, hval⟩ := hv
  have hvP : v.asIdeal = Risch.GC.K.placeW hε := by
    ext z
    have h1 := hval z 1
    rw [pow_one] at h1
    rw [h1, ← Risch.GC.K.mem_comap_pow_iff ε (Risch.GC.K.rhoW w) (Risch.GC.K.eps_algebraMap hε) z 1,
      pow_one]; rfl
  constructor
  · intro hP
    rcases P with _ | ⟨ξ, η⟩
    · exact (show False from hP).elim
    obtain ⟨hon, hvan⟩ := (overPl_inl_iffσ C σ v ξ η).1 hP
    have hab : η ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ := by rw [hon, toKKσ, eval_map]
    set E := evPtσ C f hf gw hgw σ ξ η hab
    have hker : RingHom.ker (Risch.GC.K.resW hε) ≤ RingHom.ker E := by
      intro z hz
      rw [RingHom.mem_ker] at hz ⊢
      have hzv : z ∈ v.asIdeal := by rw [hvP, ← Risch.GC.K.ker_resW hε]; exact hz
      rw [evPt_inRσ C f hf gw hgw σ ξ η hab z _ (coOC_specK C hf gw hgw z)]
      refine hvan (z : FF C) _ (coOC_specK C hf gw hgw z) ?_
      show v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) z) < 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hzv
    set σ' := (RingHom.liftOfSurjective (Risch.GC.K.resW hε) (Risch.GC.K.resW_surjective hε hmax pc))
      ⟨E, hker⟩
    have hσ' : ∀ g, σ' (Risch.GC.K.resW hε g) = E g := fun g =>
      RingHom.liftOfSurjective_comp_apply _ _ ⟨E, hker⟩ g
    set θ := σ' (AdjoinRoot.root (CPolynomial.toPoly w.μ))
    have hof : σ'.comp (AdjoinRoot.of _) = σ := RingHom.ext fun a => by
      show σ' (algebraMap K (Risch.GC.K.Kμ w.μ) a) = σ a
      rw [← Risch.GC.K.resW_C hε pc a, hσ', evPtσ_algebraMap, eval₂_C]
    have hθ : (CPolynomial.toPoly w.μ).eval₂ σ θ = 0 := by
      have h0 := congrArg σ' (AdjoinRoot.eval₂_root (CPolynomial.toPoly w.μ))
      rw [map_zero, Polynomial.hom_eval₂, hof] at h0
      exact h0
    have hσθ : σ' = embAtσ σ w.μ θ hθ :=
      AdjoinRoot.ringHom_ext (by rw [hof]; exact (AdjoinRoot.lift_comp_of hθ).symm) (by rw [embAt_rootσ])
    have hres := lift_res_eq_evPtK hε f hf gw hgw he hys σ'
    have hx : ξ = σ' (Risch.GC.K.ev w.μ w.α) := by
      have h1 := RingHom.congr_fun hres (algebraMap K[X] (Risch.GC.K.OC C) X)
      rw [RingHom.comp_apply, hσ', evPtσ_algebraMap, evPtσ_algebraMap, eval₂_X, eval₂_X] at h1
      exact h1
    have hy : η = σ' (Risch.GC.K.ev w.μ (lget w.ys 0)) := by
      have h1 := RingHom.congr_fun hres (Risch.GC.K.yOC C)
      rw [RingHom.comp_apply, hσ', evPtσ_yOC, evPtσ_yOC] at h1
      exact h1
    refine ⟨θ, hθ, ?_⟩
    rw [hx, hy, hσθ, embAt_evσ, embAt_evσ]
  · rintro ⟨θ, hθ, rfl⟩
    set σ' := embAtσ σ w.μ θ hθ
    have hcomp : σ'.comp (algebraMap K (Risch.GC.K.Kμ w.μ)) = σ := embAt_compσ σ w.μ θ hθ
    have hab := ys_pow_liftK hε f hf he hys σ'
    rw [hcomp, embAt_evσ, embAt_evσ] at hab
    refine (overPl_inl_iffσ C σ v _ _).2 ⟨by rw [toKKσ, eval_map]; exact hab, fun z b hz hzval => ?_⟩
    set g : Risch.GC.K.OC C := ⟨z, mem_OC_of_inRK C hz⟩
    have hgv : g ∈ v.asIdeal := by
      rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap
        (K := FF C)]
      exact hzval
    have hker := ker_evPtK hε f hf gw hgw he hys σ'
    rw [hvP, ← hker, RingHom.mem_ker] at hgv
    have := evPt_inRσ C f hf gw hgw _ _ _ (ys_pow_liftK hε f hf he hys σ') g b hz
    rw [hgv, hcomp] at this
    simpa only [evKσ, embAt_evσ, σ'] using this.symm

end Risch.G5.K
