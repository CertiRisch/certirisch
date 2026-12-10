import Risch.AlgC.M4.P6.RedModelP
import Risch.AlgC.M4.PointCount

/-!
# ADR 0062 P6 (C, the link): the points over a finite place, for any `τ : K →+* T`

Milestone 4's `PointCount` (over `ℂ_p`, `embC σ`) for any field `T` and `τ : K →+* T`, with P6-D11's `OverPlσP`:
the `T`-points over `v` are the images of `(x, y)` under the `K`-embeddings `κ(v) → T` (`overPlσP_of_hom`,
`exists_hom_of_overPlσP`, `hom_eq_of_ptP`), so there are `[κ(v) : K]` of them when `T` is algebraically closed
(`ncard_overPlσP`). The proofs are milestone 4's, with `τ` for `embC σ`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4

namespace Risch.AlgC.M4.P6

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
variable {T : Type} [Field T] (τ : K →+* T)

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem evalAt_map_eqτ (ξ η : T) (a : K[X][X]) :
    evalAt (a.map (mapRingHom τ)) ξ η = eval₂ (eval₂RingHom τ ξ) η a := by
  rw [evalAt, Polynomial.map_map, eval_map]
  congr 1
  exact Polynomial.ringHom_ext (fun r => by simp) (by simp)

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem evalAt_bivOfVecτ (ξ η : T) (b : Fin C.n → K[X]) :
    evalAt ((bivOfVec b).map (mapRingHom τ)) ξ η = Risch.G5.K.evKσ τ b ξ η := by
  rw [evalAt_map_eqτ, bivOfVec, eval₂_finsetSum, Risch.G5.K.evKσ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval₂_monomial, coe_eval₂RingHom]

section Points

variable (v : HeightOneSpectrum (OC C))
  (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))

/-- The point of an embedding of `κ(v)`. -/
theorem overPlσP_of_hom (h : (OC C ⧸ v.asIdeal) →+* T)
    (hK : ∀ c : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = τ c) :
    OverPlσP τ C (.inl v) (.inl (h (Ideal.Quotient.mk v.asIdeal (xOC C)), h (Ideal.Quotient.mk v.asIdeal (yOC C)))) := by
  set g : OC C →+* T := h.comp (Ideal.Quotient.mk v.asIdeal)
  have hg : g.comp (algebraMap K (OC C)) = τ := RingHom.ext hK
  have hform : ∀ P : K[X][X], g (psiD C (AdjoinRoot.mk C.toPoly P)) =
      evalAt (P.map (mapRingHom τ)) (g (xOC C)) (g (yOC C)) := fun P => by
    rw [hom_psiD_eq, hg, evalAt_map_eqτ]
  refine ⟨?_, fun z b hz hlt => ?_⟩
  · have := hform C.toPoly
    rw [AdjoinRoot.mk_self, map_zero, map_zero] at this
    exact this.symm
  · set zO := psiD C (AdjoinRoot.mk C.toPoly (bivOfVec b))
    have hzO : algebraMap (OC C) (FF C) zO = z := by rw [psiD_spec, toFFK_bivOfVec C z b hz]
    have hmem : zO ∈ v.asIdeal := by
      rw [← hzO] at hlt; exact (v.valuation_lt_one_iff_mem _).1 hlt
    have := hform (bivOfVec b)
    rw [show g zO = 0 by simp [g, Ideal.Quotient.eq_zero_iff_mem.2 hmem], evalAt_bivOfVecτ] at this
    exact this.symm

include hsm in
/-- The embedding of a point. -/
theorem exists_hom_of_overPlσP (ξ η : T) (hP : OverPlσP τ C (.inl v) (.inl (ξ, η))) :
    ∃ h : (OC C ⧸ v.asIdeal) →+* T,
      (∀ c : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = τ c) ∧
      h (Ideal.Quotient.mk v.asIdeal (xOC C)) = ξ ∧ h (Ideal.Quotient.mk v.asIdeal (yOC C)) = η := by
  have h0 : eval₂ (eval₂RingHom τ ξ) η C.toPoly = 0 := by rw [← evalAt_map_eqτ]; exact hP.1
  set ev : AdjoinRoot C.toPoly →+* T := AdjoinRoot.lift (eval₂RingHom τ ξ) η h0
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
    change ev (AdjoinRoot.mk C.toPoly (Q %ₘ C.toPoly)) = 0
    rw [AdjoinRoot.lift_mk, ← sum_fin_eq_eval₂K C _ _ _ (natDegree_mod_lt C Q)]
    exact h
  refine ⟨Ideal.Quotient.lift v.asIdeal (ev.comp e.symm.toRingHom) (fun z hz => hker z hz), fun c => ?_, ?_, ?_⟩
  · change ev (e.symm (algebraMap K (OC C) c)) = τ c
    have : algebraMap K (OC C) c = psiD C (AdjoinRoot.mk C.toPoly (Polynomial.C (Polynomial.C c))) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_C, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [this, he, AdjoinRoot.lift_mk, eval₂_C, coe_eval₂RingHom, eval₂_C]
  · change ev (e.symm (xOC C)) = ξ
    have : xOC C = psiD C (AdjoinRoot.mk C.toPoly (Polynomial.C X)) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_C]; rfl
    rw [this, he, AdjoinRoot.lift_mk, eval₂_C, coe_eval₂RingHom, eval₂_X]
  · change ev (e.symm (yOC C)) = η
    have : yOC C = psiD C (AdjoinRoot.mk C.toPoly X) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_X, yOD_eq]
    rw [this, he, AdjoinRoot.lift_mk, eval₂_X]

include hsm in
/-- An embedding is fixed by its point. -/
theorem hom_eq_of_ptP (h h' : (OC C ⧸ v.asIdeal) →+* T)
    (hK : ∀ c : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = τ c)
    (hK' : ∀ c : K, h' (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = τ c)
    (hx : h (Ideal.Quotient.mk v.asIdeal (xOC C)) = h' (Ideal.Quotient.mk v.asIdeal (xOC C)))
    (hy : h (Ideal.Quotient.mk v.asIdeal (yOC C)) = h' (Ideal.Quotient.mk v.asIdeal (yOC C))) : h = h' := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun z => ?_)
  obtain ⟨b, rfl⟩ := psiD_surjective C hsm z
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective b
  have h1 := hom_psiD_eq C (h.comp (Ideal.Quotient.mk v.asIdeal)) P
  have h2 := hom_psiD_eq C (h'.comp (Ideal.Quotient.mk v.asIdeal)) P
  have e1 : (h.comp (Ideal.Quotient.mk v.asIdeal)).comp (algebraMap K (OC C)) = τ := RingHom.ext hK
  have e2 : (h'.comp (Ideal.Quotient.mk v.asIdeal)).comp (algebraMap K (OC C)) = τ := RingHom.ext hK'
  rw [e1] at h1
  rw [e2] at h2
  change (h.comp (Ideal.Quotient.mk v.asIdeal)) _ = (h'.comp (Ideal.Quotient.mk v.asIdeal)) _
  rw [h1, h2]
  change eval₂ (eval₂RingHom _ (h (Ideal.Quotient.mk v.asIdeal (xOC C)))) (h (Ideal.Quotient.mk v.asIdeal (yOC C))) P =
    eval₂ (eval₂RingHom _ (h' (Ideal.Quotient.mk v.asIdeal (xOC C)))) (h' (Ideal.Quotient.mk v.asIdeal (yOC C))) P
  rw [hx, hy]


include hsm in
/-- **The points over `v`**: `[κ(v) : K]` of them (Lemma 8's count). -/
theorem ncard_overPlσP [IsAlgClosed T] :
    {q : T × T | OverPlσP τ C (.inl v) (.inl q)}.ncard = Module.finrank K (OC C ⧸ v.asIdeal) ∧
      {q : T × T | OverPlσP τ C (.inl v) (.inl q)}.Finite := by
  have := v.isMaximal
  let := Ideal.Quotient.field v.asIdeal
  have := kappa_finite C v
  let : Algebra K T := τ.toAlgebra
  set φ : ((OC C ⧸ v.asIdeal) →ₐ[K] T) → T × T := fun h =>
    (h (Ideal.Quotient.mk v.asIdeal (xOC C)), h (Ideal.Quotient.mk v.asIdeal (yOC C)))
  have hK : ∀ (h : (OC C ⧸ v.asIdeal) →ₐ[K] T) (c : K),
      (h : (OC C ⧸ v.asIdeal) →+* T) (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = τ c :=
    fun h c => h.commutes c
  have hinj : Function.Injective φ := fun h h' e => by
    have := hom_eq_of_ptP C τ v hsm h h' (hK h) (hK h') (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact AlgHom.toRingHom_injective this
  have hrange : Set.range φ = {q : T × T | OverPlσP τ C (.inl v) (.inl q)} := by
    ext ⟨ξ, η⟩
    constructor
    · rintro ⟨h, he⟩
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact overPlσP_of_hom C τ v h (hK h)
    · intro hq
      obtain ⟨g, hg, hx, hy⟩ := exists_hom_of_overPlσP C τ v hsm ξ η hq
      exact ⟨{ g with commutes' := fun c => hg c }, Prod.ext hx hy⟩
  rw [← hrange]
  refine ⟨?_, Set.finite_range φ⟩
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, AlgHom.card]

end Points

end Risch.AlgC.M4.P6
