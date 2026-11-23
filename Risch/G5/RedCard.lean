import Risch.G5.RedPrincipal
import Risch.G5.Points

/-!
# G5c milestone 2 (C2g): the points over a witnessed place; D-S3b

For a checked place witness `w` of a checked support with `PlaceIs C w v` (re-review L-1):
* `overPl_iff_root`: **the explicit point description**: `P` lies over `v` iff
  `P = (α(θ), Y₀(θ))` for a root `θ ∈ 𝕂` of `μ`, with `Y₀ = lget w.ys 0`. Proof: the residue map
  `res : OC C → ℚ(θ)` is surjective with kernel `v` (`resW_surjective`, `ker_resW`); evaluation at a
  point over `v` vanishes on `v`, so factors as `σ ∘ res`, `σ` the embedding at `θ = σ(root)`
  (G5's `lift_res_eq_evPt`); conversely `ker_evPt`.
* `pt_root_injective`: distinct roots give distinct points (`lift_eq_of_res_eq`: `α`, `ys₀` generate).
* `overPl_card` (D-S3b, signed off, statement verbatim): finitely many points, `deg μ` of them (`μ`
  is irreducible over `ℚ`, so separable).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Card

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

lemma aeval_eq_toKK (a : ℚ[X]) (ξ : 𝕂) : aeval ξ a = (toKK (p := p) a).eval ξ := by
  rw [aeval_def, toKK, eval_map]

/-- Evaluation at a point, through the coordinates. -/
lemma evPt_inR {L : Type*} [Field L] [CharZero L] (a b : L)
    (hab : b ^ C.n = aeval a (CPolynomial.toPoly f)) (g : OC C) (c : Fin C.n → ℚ[X])
    (hg : InR C (g : FF C) c) :
    evPt C f hf gw hgw a b hab g = ∑ k : Fin C.n, aeval a (c k) * b ^ (k : ℕ) := by
  have hg' : g = ∑ k : Fin C.n, algebraMap ℚ[X] (OC C) (c k) * yOC C ^ (k : ℕ) := by
    apply Subtype.ext
    rw [hg]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply]; rfl
  rw [hg', map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, evPt_algebraMap, evPt_yOC]

end Card

/-- The embedding `ℚ(θ) → 𝕂` at a root `θ` of `μ`. -/
noncomputable def embAt (μ : PQ) (θ : 𝕂) (hθ : aeval θ (CPolynomial.toPoly μ) = 0) : Kμ μ →+* 𝕂 :=
  AdjoinRoot.lift (algebraMap ℚ 𝕂) θ (by rw [← aeval_def]; exact hθ)

lemma embAt_ev (μ : PQ) (θ : 𝕂) (hθ : aeval θ (CPolynomial.toPoly μ) = 0) (a : PQ) :
    embAt μ θ hθ (ev μ a) = aeval θ (CPolynomial.toPoly a) := by
  rw [embAt, ev_apply, AdjoinRoot.lift_mk, ← aeval_def]

lemma embAt_root (μ : PQ) (θ : 𝕂) (hθ : aeval θ (CPolynomial.toPoly μ) = 0) :
    embAt μ θ hθ (AdjoinRoot.root _) = θ := AdjoinRoot.lift_root _

/-- **The explicit point description** (re-review L-1): for a checked witness `w` with
`PlaceIs C w v`, the points over `v` are `(α(θ), Y₀(θ))`, `θ` a root of `μ`, `Y₀ = lget w.ys 0`. -/
theorem overPl_iff_root_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal) (P : PtK 𝕂) :
    OverPl (p := p) C f (.inl v) P ↔ ∃ θ : 𝕂, aeval θ (CPolynomial.toPoly w.μ) = 0 ∧
      P = some (aeval θ (CPolynomial.toPoly w.α), aeval θ (CPolynomial.toPoly (lget w.ys 0))) := by
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hfins := hs.fibs
  have pc := placeCheck_of ((checkFibre_spec (hfins fw hfw)).1 w hw)
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hmax := hB_basis
  have he := pc.e_pos
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  obtain ⟨ε, hε, hval⟩ := hv
  have hvP : v.asIdeal = placeW hε := by
    ext z
    have h1 := hval z 1
    rw [pow_one] at h1
    rw [h1, ← mem_comap_pow_iff ε (rhoW w) (eps_algebraMap hε) z 1, pow_one]; rfl
  constructor
  · intro hP
    rcases P with _ | ⟨ξ, η⟩
    · exact (show False from hP).elim
    obtain ⟨hon, hvan⟩ := (overPl_inl_iff C v ξ η).1 hP
    have hab : η ^ C.n = aeval ξ (CPolynomial.toPoly f) := by rw [aeval_eq_toKK]; exact hon
    set E := evPt C f hf gw hgw ξ η hab
    have hker : RingHom.ker (resW hε) ≤ RingHom.ker E := by
      intro z hz
      rw [RingHom.mem_ker] at hz ⊢
      have hzv : z ∈ v.asIdeal := by rw [hvP, ← ker_resW hε]; exact hz
      rw [evPt_inR C f hf gw hgw ξ η hab z _ (coOC_spec C hf gw hgw z)]
      simp only [aeval_eq_toKK]
      refine hvan (z : FF C) _ (coOC_spec C hf gw hgw z) ?_
      show v.valuation (FF C) (algebraMap (OC C) (FF C) z) < 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hzv
    set σ := (RingHom.liftOfSurjective (resW hε) (resW_surjective hε hmax pc)) ⟨E, hker⟩
    have hσ : ∀ g, σ (resW hε g) = E g := fun g =>
      RingHom.liftOfSurjective_comp_apply _ _ ⟨E, hker⟩ g
    set θ := σ (AdjoinRoot.root (CPolynomial.toPoly w.μ))
    have hof : σ.comp (AdjoinRoot.of _) = algebraMap ℚ 𝕂 := RingHom.ext_rat _ _
    have hθ : aeval θ (CPolynomial.toPoly w.μ) = 0 := by
      have h0 := congrArg σ (AdjoinRoot.eval₂_root (CPolynomial.toPoly w.μ))
      rw [map_zero, Polynomial.hom_eval₂, hof] at h0
      rw [aeval_def]; exact h0
    have hσθ : σ = embAt w.μ θ hθ :=
      AdjoinRoot.ringHom_ext (by rw [hof]; exact (RingHom.ext_rat _ _))
        (by rw [embAt_root])
    have hres := lift_res_eq_evPt hε f hf gw hgw he hys σ
    have hx : ξ = σ (ev w.μ w.α) := by
      have h1 := RingHom.congr_fun hres (algebraMap ℚ[X] (OC C) X)
      rw [RingHom.comp_apply, hσ, evPt_algebraMap, evPt_algebraMap, aeval_X, aeval_X] at h1
      exact h1
    have hy : η = σ (ev w.μ (lget w.ys 0)) := by
      have h1 := RingHom.congr_fun hres (yOC C)
      rw [RingHom.comp_apply, hσ, evPt_yOC, evPt_yOC] at h1
      exact h1
    refine ⟨θ, hθ, ?_⟩
    rw [hx, hy, hσθ, embAt_ev, embAt_ev]
  · rintro ⟨θ, hθ, rfl⟩
    set σ := embAt w.μ θ hθ
    have hab := ys_pow_lift hε f hf he hys σ
    rw [embAt_ev, embAt_ev] at hab
    refine (overPl_inl_iff C v _ _).2 ⟨by rw [← aeval_eq_toKK]; exact hab, fun z b hz hzval => ?_⟩
    set g : OC C := ⟨z, mem_OC_of_inR C hz⟩
    have hgv : g ∈ v.asIdeal := by
      rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap
        (K := FF C)]
      exact hzval
    have hker := ker_evPt hε f hf gw hgw he hys σ
    rw [hvP, ← hker, RingHom.mem_ker] at hgv
    have := evPt_inR C f hf gw hgw _ _ (ys_pow_lift hε f hf he hys σ) g b hz
    rw [hgv] at this
    simpa only [embAt_ev, σ, aeval_eq_toKK] using this.symm

theorem overPl_iff_root (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal) (P : PtK 𝕂) :
    OverPl (p := p) C f (.inl v) P ↔ ∃ θ : 𝕂, aeval θ (CPolynomial.toPoly w.μ) = 0 ∧
      P = some (aeval θ (CPolynomial.toPoly w.α), aeval θ (CPolynomial.toPoly (lget w.ys 0))) := by
  apply overPl_iff_root_of (hs := checkSupp_facts C hs) <;> assumption

/-- Distinct roots of `μ` give distinct points. -/
theorem pt_root_injective_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal) (θ₁ θ₂ : 𝕂)
    (h₁ : aeval θ₁ (CPolynomial.toPoly w.μ) = 0) (h₂ : aeval θ₂ (CPolynomial.toPoly w.μ) = 0)
    (hα : aeval θ₁ (CPolynomial.toPoly w.α) = aeval θ₂ (CPolynomial.toPoly w.α))
    (hy : aeval θ₁ (CPolynomial.toPoly (lget w.ys 0)) = aeval θ₂ (CPolynomial.toPoly (lget w.ys 0))) :
    θ₁ = θ₂ := by
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hfins := hs.fibs
  have pc := placeCheck_of ((checkFibre_spec (hfins fw hfw)).1 w hw)
  haveI : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hmax := hB_basis
  have he := pc.e_pos
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  obtain ⟨ε, hε, hval⟩ := hv
  have hvP : v.asIdeal = placeW hε := by
    ext z
    have h1 := hval z 1
    rw [pow_one] at h1
    rw [h1, ← mem_comap_pow_iff ε (rhoW w) (eps_algebraMap hε) z 1, pow_one]; rfl
  have hσ := lift_eq_of_res_eq hε f hf gw hgw hmax pc hys (embAt w.μ θ₁ h₁) (embAt w.μ θ₂ h₂)
    (by rw [embAt_ev, embAt_ev, hα]) (by rw [embAt_ev, embAt_ev, hy])
  have := congrArg (fun σ : Kμ w.μ →+* 𝕂 => σ (AdjoinRoot.root _)) hσ
  simpa only [embAt_root] using this

theorem pt_root_injective (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal) (θ₁ θ₂ : 𝕂)
    (h₁ : aeval θ₁ (CPolynomial.toPoly w.μ) = 0) (h₂ : aeval θ₂ (CPolynomial.toPoly w.μ) = 0)
    (hα : aeval θ₁ (CPolynomial.toPoly w.α) = aeval θ₂ (CPolynomial.toPoly w.α))
    (hy : aeval θ₁ (CPolynomial.toPoly (lget w.ys 0)) = aeval θ₂ (CPolynomial.toPoly (lget w.ys 0))) :
    θ₁ = θ₂ := by
  apply pt_root_injective_of (hs := checkSupp_facts C hs) <;> assumption

/-- **D-S3b.** The point count over a witnessed finite place is `deg μ` (the embeddings of its
residue field `ℚ[θ]/(μ)` into `𝕂`); in particular the set is finite. -/
theorem overPl_card_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal) :
    {P | OverPl (p := p) C f (.inl v) P}.Finite ∧
      {P | OverPl (p := p) C f (.inl v) P}.ncard = w.μ.natDegree := by
  classical
  set R := ((CPolynomial.toPoly w.μ).map (algebraMap ℚ 𝕂)).roots.toFinset
  set pt : 𝕂 → PtK 𝕂 := fun θ =>
    some (aeval θ (CPolynomial.toPoly w.α), aeval θ (CPolynomial.toPoly (lget w.ys 0)))
  have hfins := hs.fibs
  have pc := placeCheck_of ((checkFibre_spec (hfins fw hfw)).1 w hw)
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  have hμK : (CPolynomial.toPoly w.μ).map (algebraMap ℚ 𝕂) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hμirr.ne_zero
  have hmemR : ∀ θ, θ ∈ R ↔ aeval θ (CPolynomial.toPoly w.μ) = 0 := fun θ => by
    rw [Multiset.mem_toFinset, mem_roots hμK, IsRoot, eval_map, ← aeval_def]
  have hset : {P : PtK 𝕂 | OverPl (p := p) C f (.inl v) P} = ↑(R.image pt) := by
    ext P
    rw [Set.mem_setOf_eq, overPl_iff_root_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv,
      Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, (hmemR θ).2 hθ, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, (hmemR θ).1 hθ, rfl⟩
  have hinj : Set.InjOn pt ↑R := by
    intro θ₁ h₁ θ₂ h₂ h
    simp only [pt, Option.some.injEq, Prod.mk.injEq] at h
    exact pt_root_injective_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv θ₁ θ₂
      ((hmemR θ₁).1 h₁) ((hmemR θ₂).1 h₂) h.1 h.2
  refine ⟨by rw [hset]; exact Finset.finite_toSet _, ?_⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    Multiset.toFinset_card_of_nodup (nodup_roots (hμirr.separable.map)),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_map, ← CPolynomial.natDegree_toPoly]

theorem overPl_card (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal) :
    {P | OverPl (p := p) C f (.inl v) P}.Finite ∧
      {P | OverPl (p := p) C f (.inl v) P}.ncard = w.μ.natDegree := by
  apply overPl_card_of (hs := checkSupp_facts C hs) <;> assumption

end Risch.G5
