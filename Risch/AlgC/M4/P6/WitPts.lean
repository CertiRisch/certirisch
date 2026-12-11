import Risch.AlgC.M4.P6.PointsP
import Risch.AlgC.M2.PointsW

/-!
# ADR 0062 P6 (C, the link): the points over a witnessed finite place on P

`overPlσP_iff_root` (the plane `overPl_iff_root_ofσ'`): for a checked witness `w` with `PlaceIs C w v`, the
`T`-points over `v` are `(α(θ), y₀(θ))`, `θ` a root of `μ^τ`. The residue map `resW : 𝒪 → K[t]/(μ)` is surjective
with kernel `v`, sending `x ↦ α`, `y ↦ y₀`; the points are the embeddings of `κ(v)` (`exists_hom_of_overPlσP`,
`overPlσP_of_hom`), so the Kummer evaluation `evPtσ` of the original is not needed.
-/

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Risch.G5.K Risch.AlgC.M4
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}
variable {T : Type} [Field T]

/-- The embedding `K(θ) → T` over `τ` at a root `θ` of `μ`. -/
noncomputable def embAtτ (τ : K →+* T) (μ : Poly K) (θ : T) (hθ : (CPolynomial.toPoly μ).eval₂ τ θ = 0) :
    Kμ μ →+* T :=
  AdjoinRoot.lift τ θ hθ

lemma embAtτ_ev (τ : K →+* T) (μ : Poly K) (θ : T) (hθ : (CPolynomial.toPoly μ).eval₂ τ θ = 0) (a : Poly K) :
    embAtτ τ μ θ hθ (ev μ a) = (CPolynomial.toPoly a).eval₂ τ θ := by
  rw [embAtτ, Risch.GC.K.ev_apply, AdjoinRoot.lift_mk]

set_option synthInstance.maxHeartbeats 200000 in
/-- **The points over a witnessed place on P.** -/
theorem overPlσP_iff_root (τ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis K) (mc : MaxCert K) (hmax : BasisFacts C B mc) (π : Poly K)
    (w : PlaceWK K W) (pc : PlaceCheck S C B π w) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal)
    (ξ η : T) :
    OverPlσP τ C (.inl v) (.inl (ξ, η)) ↔ ∃ θ : T, (CPolynomial.toPoly w.μ).eval₂ τ θ = 0 ∧
      ξ = (CPolynomial.toPoly w.α).eval₂ τ θ ∧ η = (CPolynomial.toPoly (lget w.ys 0)).eval₂ τ θ := by
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have he := pc.e_pos
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  obtain ⟨ε, hε, hval⟩ := hv
  have hvP : v.asIdeal = placeW hε := by
    ext z
    have h1 := hval z 1
    rw [pow_one] at h1
    rw [h1, ← mem_comap_pow_iff ε (rhoW w) (eps_algebraMap hε) z 1, pow_one]; rfl
  have hresx : resW hε (xOC C) = ev w.μ w.α := by
    rw [xOC, resW_algebraMapK hε he, Risch.GC.K.ev2, eval₂_X]
  have hresy : resW hε (yOC C) = ev w.μ (lget w.ys 0) := resW_yOCK hε hys
  have hresC : ∀ a : K, resW hε (algebraMap K (OC C) a) = algebraMap K (Kμ w.μ) a := fun a => by
    rw [IsScalarTower.algebraMap_apply K K[X] (OC C), Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, resW_C hε pc]
  constructor
  · intro hP
    obtain ⟨h, hK, hx, hy⟩ := exists_hom_of_overPlσP C τ v hsm ξ η hP
    set E := h.comp (Ideal.Quotient.mk v.asIdeal)
    have hker : RingHom.ker (resW hε) ≤ RingHom.ker E := by
      intro z hz
      have hzv : z ∈ v.asIdeal := by rw [hvP, ← ker_resW hε]; exact hz
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hzv, map_zero]
    set σ' := RingHom.liftOfSurjective (resW hε) (resW_surjective hε hmax pc) ⟨E, hker⟩
    have hσ' : ∀ g, σ' (resW hε g) = E g := fun g => RingHom.liftOfSurjective_comp_apply _ _ ⟨E, hker⟩ g
    set θ := σ' (AdjoinRoot.root (CPolynomial.toPoly w.μ))
    have hof : σ'.comp (AdjoinRoot.of _) = τ := RingHom.ext fun a => by
      show σ' (algebraMap K (Kμ w.μ) a) = τ a
      rw [← hresC, hσ']; exact hK a
    have hθ : (CPolynomial.toPoly w.μ).eval₂ τ θ = 0 := by
      have h0 := congrArg σ' (AdjoinRoot.eval₂_root (CPolynomial.toPoly w.μ))
      rw [map_zero, Polynomial.hom_eval₂, hof] at h0
      exact h0
    have hσθ : σ' = embAtτ τ w.μ θ hθ :=
      AdjoinRoot.ringHom_ext (by rw [hof]; exact (AdjoinRoot.lift_comp_of hθ).symm)
        (by rw [embAtτ, AdjoinRoot.lift_root])
    refine ⟨θ, hθ, ?_, ?_⟩
    · rw [← hx, ← embAtτ_ev τ w.μ θ hθ, ← hσθ, ← hresx, hσ']; rfl
    · rw [← hy, ← embAtτ_ev τ w.μ θ hθ, ← hσθ, ← hresy, hσ']; rfl
  · rintro ⟨θ, hθ, rfl, rfl⟩
    set σ' := embAtτ τ w.μ θ hθ
    set h : (OC C ⧸ v.asIdeal) →+* T := Ideal.Quotient.lift v.asIdeal (σ'.comp (resW hε)) (fun z hz => by
      have : z ∈ RingHom.ker (resW hε) := by rw [ker_resW hε, ← hvP]; exact hz
      rw [RingHom.comp_apply, RingHom.mem_ker.1 this, map_zero])
    have hK : ∀ c : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = τ c := fun c => by
      simp only [h, Ideal.Quotient.lift_mk, RingHom.comp_apply, hresC, σ', embAtτ]
      exact AdjoinRoot.lift_of hθ
    have := overPlσP_of_hom C τ v h hK
    simp only [h, Ideal.Quotient.lift_mk, RingHom.comp_apply, hresx, hresy, σ', embAtτ_ev] at this
    exact this

end Risch.AlgC.M4.P6
