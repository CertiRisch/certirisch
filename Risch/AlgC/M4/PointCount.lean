import Risch.AlgC.M4.SmoothCpProof

/-!
# ADR 0062 PK′, Lemma 8's count: points over a place

`κ(v) = OC/v` is finite over `K` (Zariski: a field of finite type over the Jacobson ring `K`), separable
(characteristic 0). `deg charpolyAt(v, c) = [κ(v) : K]` (the owed degree of `charpolyAt`), and the `ℂ_p`-points over
`v` correspond to the `K`-embeddings `κ(v) → ℂ_p`, of which there are `[κ(v) : K]`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

section Kappa

variable (v : HeightOneSpectrum (OC C))

theorem kappa_finite :
    letI := Ideal.Quotient.field v.asIdeal
    Module.Finite K (OC C ⧸ v.asIdeal) := by
  have := v.isMaximal
  let := Ideal.Quotient.field v.asIdeal
  have : Algebra.FiniteType K (OC C) := Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (OC C ⧸ v.asIdeal) :=
    Algebra.FiniteType.trans (S := OC C) inferInstance inferInstance
  exact finite_of_finite_type_of_isJacobsonRing K (OC C ⧸ v.asIdeal)

/-- **The degree of `charpolyAt`** (owed with Lemma 1/P1): `[κ(v) : K]`. -/
theorem natDegree_charpolyAt (c : OC C) :
    (charpolyAt C v c).natDegree = Module.finrank K (OC C ⧸ v.asIdeal) := by
  have := v.isMaximal
  let := Ideal.Quotient.field v.asIdeal
  have := kappa_finite C v
  set cb := Ideal.Quotient.mk v.asIdeal c
  have hint : IsIntegral K cb := IsIntegral.of_finite K cb
  have hdvd : (minpoly K cb).natDegree ∣ Module.finrank K (OC C ⧸ v.asIdeal) := by
    have h := IntermediateField.finrank_dvd_of_le_right (K := K) (le_top : IntermediateField.adjoin K {cb} ≤ ⊤)
    rwa [IntermediateField.adjoin.finrank hint, IntermediateField.finrank_top'] at h
  have hpos : 0 < (minpoly K cb).natDegree := minpoly.natDegree_pos hint
  rw [charpolyAt, natDegree_pow, Nat.div_mul_cancel hdvd]

end Kappa

/-! ### `OC C ≅ B` and the evaluation formula -/

theorem yOD_eq : yOD C = yOC C := Subtype.ext rfl

theorem psiD_surjective
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) :
    Function.Surjective (psiD C) := by
  intro z
  obtain ⟨b, hb⟩ := normal_main C hsm z
  refine ⟨AdjoinRoot.mk C.toPoly (bivOfVec b), Subtype.val_injective ?_⟩
  change algebraMap (OC C) (FF C) _ = algebraMap (OC C) (FF C) z
  rw [psiD_spec, toFFK_bivOfVec C _ b hb]; rfl

theorem psiD_injective : Function.Injective (psiD C) := fun a b h =>
  toFFK_injective C (by rw [← psiD_spec, ← psiD_spec, h])

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

/-- A ring hom out of `B` is fixed by its values on `K`, `x` and `y`: evaluation of `psiD` at a point. -/
theorem hom_psiD_eq {T : Type} [CommRing T] (g : OC C →+* T) (P : K[X][X]) :
    g (psiD C (AdjoinRoot.mk C.toPoly P)) =
      eval₂ (eval₂RingHom (g.comp (algebraMap K (OC C))) (g (xOC C))) (g (yOC C)) P := by
  rw [psiD, AdjoinRoot.lift_mk, hom_eval₂]
  congr 1
  · refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_X]; rfl

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem evalAt_bivOfVec (ξ η : ℂ_[p]) (b : Fin C.n → K[X]) :
    evalAt ((bivOfVec b).map (mapRingHom (embC σ))) ξ η = Risch.G5.K.evKσ (embC σ) b ξ η := by
  rw [evalAt_map_eq, bivOfVec, eval₂_finsetSum, Risch.G5.K.evKσ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval₂_monomial, coe_eval₂RingHom]

section Points

variable (v : HeightOneSpectrum (OC C))
  (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))

/-- The point of an embedding of `κ(v)`. -/
theorem overPlC_of_hom (h : (OC C ⧸ v.asIdeal) →+* ℂ_[p])
    (hK : ∀ c : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = embC σ c) :
    OverPlC σ C v (h (Ideal.Quotient.mk v.asIdeal (xOC C))) (h (Ideal.Quotient.mk v.asIdeal (yOC C))) := by
  set g : OC C →+* ℂ_[p] := h.comp (Ideal.Quotient.mk v.asIdeal)
  have hg : g.comp (algebraMap K (OC C)) = embC σ := RingHom.ext hK
  have hform : ∀ P : K[X][X], g (psiD C (AdjoinRoot.mk C.toPoly P)) =
      evalAt (P.map (mapRingHom (embC σ))) (g (xOC C)) (g (yOC C)) := fun P => by
    rw [hom_psiD_eq, hg, evalAt_map_eq]
  refine ⟨?_, fun z b hz hlt => ?_⟩
  · have := hform C.toPoly
    rw [AdjoinRoot.mk_self, map_zero, map_zero] at this
    exact this.symm
  · set zO := psiD C (AdjoinRoot.mk C.toPoly (bivOfVec b))
    have hzO : algebraMap (OC C) (FF C) zO = z := by rw [psiD_spec, toFFK_bivOfVec C z b hz]
    have hmem : zO ∈ v.asIdeal := by
      rw [← hzO] at hlt; exact (v.valuation_lt_one_iff_mem _).1 hlt
    have := hform (bivOfVec b)
    rw [show g zO = 0 by simp [g, Ideal.Quotient.eq_zero_iff_mem.2 hmem], evalAt_bivOfVec] at this
    exact this.symm

include hsm in
/-- The embedding of a point. -/
theorem exists_hom_of_overPlC (ξ η : ℂ_[p]) (hP : OverPlC σ C v ξ η) :
    ∃ h : (OC C ⧸ v.asIdeal) →+* ℂ_[p],
      (∀ c : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = embC σ c) ∧
      h (Ideal.Quotient.mk v.asIdeal (xOC C)) = ξ ∧ h (Ideal.Quotient.mk v.asIdeal (yOC C)) = η := by
  have h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0 := by rw [← evalAt_map_eq]; exact hP.1
  set ev := evB σ C ξ η h0
  set e := RingEquiv.ofBijective (psiD C) ⟨psiD_injective C, psiD_surjective C hsm⟩
  have he : ∀ b, e.symm (psiD C b) = b := fun b => e.symm_apply_apply b
  have hker : ∀ z ∈ v.asIdeal, ev (e.symm z) = 0 := by
    intro z hz
    obtain ⟨b, rfl⟩ := psiD_surjective C hsm z
    rw [he]
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective b
    have hlt : v.valuation (FF C) (toFFK C (AdjoinRoot.mk C.toPoly Q)) < 1 := by
      rw [← psiD_spec]; exact (v.valuation_lt_one_iff_mem _).2 hz
    have h := hP.2 _ _ (inRK_mod C Q) hlt
    rw [mk_eq_modK]
    change evB σ C ξ η h0 (AdjoinRoot.mk C.toPoly (Q %ₘ C.toPoly)) = 0
    rw [evB_mk, ← sum_fin_eq_eval₂K C _ _ _ (natDegree_mod_lt C Q)]
    exact h
  refine ⟨Ideal.Quotient.lift v.asIdeal (ev.comp e.symm.toRingHom) (fun z hz => hker z hz), fun c => ?_, ?_, ?_⟩
  · change ev (e.symm (algebraMap K (OC C) c)) = embC σ c
    have : algebraMap K (OC C) c = psiD C (AdjoinRoot.mk C.toPoly (Polynomial.C (Polynomial.C c))) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_C, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [this, he, evB_mk, eval₂_C, coe_eval₂RingHom, eval₂_C]
  · change ev (e.symm (xOC C)) = ξ
    have : xOC C = psiD C (AdjoinRoot.mk C.toPoly (Polynomial.C X)) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_C]; rfl
    rw [this, he, evB_mk, eval₂_C, coe_eval₂RingHom, eval₂_X]
  · change ev (e.symm (yOC C)) = η
    have : yOC C = psiD C (AdjoinRoot.mk C.toPoly X) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_X, yOD_eq]
    rw [this, he, evB_mk, eval₂_X]

include hsm in
/-- An embedding is fixed by its point. -/
theorem hom_eq_of_pt (h h' : (OC C ⧸ v.asIdeal) →+* ℂ_[p])
    (hK : ∀ c : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = embC σ c)
    (hK' : ∀ c : K, h' (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = embC σ c)
    (hx : h (Ideal.Quotient.mk v.asIdeal (xOC C)) = h' (Ideal.Quotient.mk v.asIdeal (xOC C)))
    (hy : h (Ideal.Quotient.mk v.asIdeal (yOC C)) = h' (Ideal.Quotient.mk v.asIdeal (yOC C))) : h = h' := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun z => ?_)
  obtain ⟨b, rfl⟩ := psiD_surjective C hsm z
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective b
  have h1 := hom_psiD_eq C (h.comp (Ideal.Quotient.mk v.asIdeal)) P
  have h2 := hom_psiD_eq C (h'.comp (Ideal.Quotient.mk v.asIdeal)) P
  have e1 : (h.comp (Ideal.Quotient.mk v.asIdeal)).comp (algebraMap K (OC C)) = embC σ := RingHom.ext hK
  have e2 : (h'.comp (Ideal.Quotient.mk v.asIdeal)).comp (algebraMap K (OC C)) = embC σ := RingHom.ext hK'
  rw [e1] at h1
  rw [e2] at h2
  change (h.comp (Ideal.Quotient.mk v.asIdeal)) _ = (h'.comp (Ideal.Quotient.mk v.asIdeal)) _
  rw [h1, h2]
  change eval₂ (eval₂RingHom _ (h (Ideal.Quotient.mk v.asIdeal (xOC C)))) (h (Ideal.Quotient.mk v.asIdeal (yOC C))) P =
    eval₂ (eval₂RingHom _ (h' (Ideal.Quotient.mk v.asIdeal (xOC C)))) (h' (Ideal.Quotient.mk v.asIdeal (yOC C))) P
  rw [hx, hy]


include hsm in
/-- **The points over `v`**: `[κ(v) : K]` of them (Lemma 8's count). -/
theorem ncard_overPlC :
    {q : ℂ_[p] × ℂ_[p] | OverPlC σ C v q.1 q.2}.ncard = Module.finrank K (OC C ⧸ v.asIdeal) ∧
      {q : ℂ_[p] × ℂ_[p] | OverPlC σ C v q.1 q.2}.Finite := by
  have := v.isMaximal
  let := Ideal.Quotient.field v.asIdeal
  have := kappa_finite C v
  let : Algebra K ℂ_[p] := (embC σ).toAlgebra
  set φ : ((OC C ⧸ v.asIdeal) →ₐ[K] ℂ_[p]) → ℂ_[p] × ℂ_[p] := fun h =>
    (h (Ideal.Quotient.mk v.asIdeal (xOC C)), h (Ideal.Quotient.mk v.asIdeal (yOC C)))
  have hK : ∀ (h : (OC C ⧸ v.asIdeal) →ₐ[K] ℂ_[p]) (c : K),
      (h : (OC C ⧸ v.asIdeal) →+* ℂ_[p]) (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = embC σ c :=
    fun h c => h.commutes c
  have hinj : Function.Injective φ := fun h h' e => by
    have := hom_eq_of_pt C σ v hsm h h' (hK h) (hK h') (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact AlgHom.toRingHom_injective this
  have hrange : Set.range φ = {q : ℂ_[p] × ℂ_[p] | OverPlC σ C v q.1 q.2} := by
    ext ⟨ξ, η⟩
    constructor
    · rintro ⟨h, he⟩
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact overPlC_of_hom C σ v h (hK h)
    · intro hq
      obtain ⟨g, hg, hx, hy⟩ := exists_hom_of_overPlC C σ v hsm ξ η hq
      exact ⟨{ g with commutes' := fun c => hg c }, Prod.ext hx hy⟩
  rw [← hrange]
  refine ⟨?_, Set.finite_range φ⟩
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, AlgHom.card]

end Points

end Risch.AlgC.M4
