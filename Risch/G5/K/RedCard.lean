import Risch.G5.K.Points
import Risch.G5.K.RedOverPl
import Risch.G5.K.DiscRoots
import Risch.GC.K.G3a

/-!
# ADR 0058 part A S2: the points over a witnessed place, over `K` (G5 `RedCard`)

`main`'s `evPt_inR`, `embAt`, `embAt_ev`, `embAt_root`, `overPl_iff_root_of`, `pt_root_injective_of`,
`overPl_card_of` (D-S3b's `SuppFacts` form) with `OverPl` → `OverPlσ σ`, roots of `μ` through `σ`, for
every `σ : K →+* 𝕂` (class σ (kind 1)). `main`'s `RingHom.ext_rat` (maps out of `ℚ` agree) is replaced by
the agreement on `K` that the residue map gives (`resW_C`, `evPtσ_algebraMap`), and K0-H4
`lift_eq_of_res_eqK`'s `K`-agreement hypothesis holds for two lifts of `σ` (`AdjoinRoot.lift_of`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Card

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
  (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

-- `map_sum` out of `OC C` (as `ringHom_ext_OCK`)
set_option synthInstance.maxHeartbeats 200000 in
/-- Evaluation at a point, through the coordinates. -/
lemma evPt_inRσ {L : Type*} [Field L] [CharZero L] (τ : K →+* L) (a b : L)
    (hab : b ^ C.n = (CPolynomial.toPoly f).eval₂ τ a) (g : Risch.GC.K.OC C) (c : Fin C.n → K[X])
    (hg : InRK C (g : FF C) c) :
    evPtσ C f hf gw hgw τ a b hab g = ∑ k : Fin C.n, (c k).eval₂ τ a * b ^ (k : ℕ) := by
  have hg' : g = ∑ k : Fin C.n, algebraMap K[X] (Risch.GC.K.OC C) (c k) * Risch.GC.K.yOC C ^ (k : ℕ) := by
    apply Subtype.ext
    rw [hg]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply]; rfl
  rw [hg', map_sum (evPtσ C f hf gw hgw τ a b hab)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul (evPtσ C f hf gw hgw τ a b hab), map_pow (evPtσ C f hf gw hgw τ a b hab),
    evPtσ_algebraMap, evPtσ_yOC]

end Card

/-- The embedding `K(θ) → 𝕂` over `σ` at a root `θ` of `μ`. -/
noncomputable def embAtσ (σ : K →+* 𝕂) (μ : Poly K) (θ : 𝕂) (hθ : (CPolynomial.toPoly μ).eval₂ σ θ = 0) :
    Risch.GC.K.Kμ μ →+* 𝕂 :=
  AdjoinRoot.lift σ θ hθ

lemma embAt_evσ (σ : K →+* 𝕂) (μ : Poly K) (θ : 𝕂) (hθ : (CPolynomial.toPoly μ).eval₂ σ θ = 0) (a : Poly K) :
    embAtσ σ μ θ hθ (Risch.GC.K.ev μ a) = (CPolynomial.toPoly a).eval₂ σ θ := by
  rw [embAtσ, Risch.GC.K.ev_apply, AdjoinRoot.lift_mk]

lemma embAt_rootσ (σ : K →+* 𝕂) (μ : Poly K) (θ : 𝕂) (hθ : (CPolynomial.toPoly μ).eval₂ σ θ = 0) :
    embAtσ σ μ θ hθ (AdjoinRoot.root _) = θ := AdjoinRoot.lift_root _

lemma embAt_compσ (σ : K →+* 𝕂) (μ : Poly K) (θ : 𝕂) (hθ : (CPolynomial.toPoly μ).eval₂ σ θ = 0) :
    (embAtσ σ μ θ hθ).comp (algebraMap K (Risch.GC.K.Kμ μ)) = σ :=
  RingHom.ext fun a => by simp [embAtσ]

set_option synthInstance.maxHeartbeats 200000 in
/-- **The explicit point description**: for a checked witness `w` with `PlaceIs C w v`, the points over
`v` are `(α(θ), Y₀(θ))`, `θ` a root of `μ` through `σ`, `Y₀ = lget w.ys 0`. -/
theorem overPl_iff_root_ofσ (σ : K →+* 𝕂) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins) (w : PlaceWK K W)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hv : PlaceIs C w v.asIdeal)
    (P : G5.PtK 𝕂) :
    OverPlσ σ C f (.inl v) P ↔ ∃ θ : 𝕂, (CPolynomial.toPoly w.μ).eval₂ σ θ = 0 ∧
      P = some ((CPolynomial.toPoly w.α).eval₂ σ θ, (CPolynomial.toPoly (lget w.ys 0)).eval₂ σ θ) := by
  have hmax := hs.fin
  have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hs.fibs fw hfw)).1 w hw)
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

/-- Distinct roots of `μ` (through `σ`) give distinct points. -/
theorem pt_root_injective_ofσ (σ : K →+* 𝕂) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins) (w : PlaceWK K W)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hv : PlaceIs C w v.asIdeal) (θ₁ θ₂ : 𝕂)
    (h₁ : (CPolynomial.toPoly w.μ).eval₂ σ θ₁ = 0) (h₂ : (CPolynomial.toPoly w.μ).eval₂ σ θ₂ = 0)
    (hα : (CPolynomial.toPoly w.α).eval₂ σ θ₁ = (CPolynomial.toPoly w.α).eval₂ σ θ₂)
    (hy : (CPolynomial.toPoly (lget w.ys 0)).eval₂ σ θ₁ = (CPolynomial.toPoly (lget w.ys 0)).eval₂ σ θ₂) :
    θ₁ = θ₂ := by
  have hmax := hs.fin
  have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hs.fibs fw hfw)).1 w hw)
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  obtain ⟨ε, hε, -⟩ := hv
  have hσ := lift_eq_of_res_eqK hε f hf gw hgw hmax pc hys (embAtσ σ w.μ θ₁ h₁) (embAtσ σ w.μ θ₂ h₂)
    (fun a => by simp [embAtσ]) (by rw [embAt_evσ, embAt_evσ, hα]) (by rw [embAt_evσ, embAt_evσ, hy])
  have := congrArg (fun τ : Risch.GC.K.Kμ w.μ →+* 𝕂 => τ (AdjoinRoot.root _)) hσ
  simpa only [embAt_rootσ] using this

/-- **D-S3b over `K`.** The point count over a witnessed finite place is `deg μ` (the embeddings over `σ`
of its residue field `K[θ]/(μ)` into `𝕂`); in particular the set is finite. -/
theorem overPl_card_ofσ (σ : K →+* 𝕂) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : SuppFacts S C B mc Bi mci s) (fw : FibreWK K W) (hfw : fw ∈ s.fins) (w : PlaceWK K W)
    (hw : w ∈ fw.places) (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : PlaceIs C w v.asIdeal) :
    {P | OverPlσ σ C f (.inl v) P}.Finite ∧ {P | OverPlσ σ C f (.inl v) P}.ncard = w.μ.natDegree := by
  classical
  set R := ((CPolynomial.toPoly w.μ).map σ).roots.toFinset
  set pt : 𝕂 → G5.PtK 𝕂 := fun θ =>
    some ((CPolynomial.toPoly w.α).eval₂ σ θ, (CPolynomial.toPoly (lget w.ys 0)).eval₂ σ θ)
  have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec (hs.fibs fw hfw)).1 w hw)
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S.sound _ _ pc.μIrr
  have hμK : (CPolynomial.toPoly w.μ).map σ ≠ 0 :=
    (Polynomial.map_ne_zero_iff σ.injective).2 hμirr.ne_zero
  have hmemR : ∀ θ, θ ∈ R ↔ (CPolynomial.toPoly w.μ).eval₂ σ θ = 0 := fun θ => by
    rw [Multiset.mem_toFinset, mem_roots hμK, IsRoot, eval_map]
  have hset : {P : G5.PtK 𝕂 | OverPlσ σ C f (.inl v) P} = ↑(R.image pt) := by
    ext P
    rw [Set.mem_setOf_eq, overPl_iff_root_ofσ σ C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv,
      Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, (hmemR θ).2 hθ, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, (hmemR θ).1 hθ, rfl⟩
  have hinj : Set.InjOn pt ↑R := by
    intro θ₁ h₁ θ₂ h₂ h
    simp only [pt, Option.some.injEq, Prod.mk.injEq] at h
    exact pt_root_injective_ofσ σ C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv θ₁ θ₂
      ((hmemR θ₁).1 h₁) ((hmemR θ₂).1 h₂) h.1 h.2
  refine ⟨by rw [hset]; exact Finset.finite_toSet _, ?_⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    Multiset.toFinset_card_of_nodup (nodup_roots (hμirr.separable.map)),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_map, ← CPolynomial.natDegree_toPoly]

end Risch.G5.K
