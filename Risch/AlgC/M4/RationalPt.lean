import Risch.AlgC.M4.Step234b

/-!
# ADR 0062: places at rational points

For a smooth curve and a `K`-rational point `B = (x_B, y_B)` (`F(B) = 0`): a place `v_B` with `IsPlaceAt`, its residue
field has degree `1` (the only `ℂ_p`-point over it is `B`), and `charpolyAt(v_B, x) = X − x_B`,
`charpolyAt(v_B, y) = X − y_B`. Used by the non-vacuity instance (`E` supported at a rational point).
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
  {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])
  (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))

include hsm σ in
/-- **A place at a rational point.** -/
theorem exists_placeAt (hn : 1 ≤ C.n) (xB yB : K) (hB : evalAt C.toPoly xB yB = 0) :
    ∃ v : HeightOneSpectrum (OC C), IsPlaceAt C v xB yB := by
  have h0 : eval₂ (eval₂RingHom (embC σ) (embC σ xB)) (embC σ yB) C.toPoly = 0 := by
    rw [← evalAt_map_eq, ← evalAt_map_hom, hB, map_zero]
  set gx : AdjoinRoot C.toPoly := AdjoinRoot.mk C.toPoly (Polynomial.C (X - Polynomial.C xB))
  have hgx0 : gx ≠ 0 := by
    intro h
    rw [AdjoinRoot.mk_eq_zero] at h
    have hdeg := Polynomial.natDegree_le_of_dvd h (Polynomial.C_ne_zero.2 (X_sub_C_ne_zero xB))
    rw [natDegree_C, Risch.G5.K.natDegree_toPolyK] at hdeg
    omega
  have hev : ∀ Q : K[X][X], evB σ C (embC σ xB) (embC σ yB) h0 (AdjoinRoot.mk C.toPoly Q) =
      evalAt (Q.map (mapRingHom (embC σ))) (embC σ xB) (embC σ yB) := fun Q => by
    rw [evB_mk, evalAt_map_eq]
  obtain ⟨v, hv⟩ := exists_over C σ hsm _ _ h0 gx hgx0 (by rw [hev]; simp [evalAt])
  refine ⟨v, ?_, ?_⟩
  · rw [asIdeal_eq_of_over C σ hsm _ _ h0 v hv, Ideal.mem_comap, RingHom.mem_ker]
    have : algebraMap K[X] (OC C) (X - Polynomial.C xB) = eqvB C hsm gx := by
      simp only [gx, eqvB, RingEquiv.ofBijective_apply, psiD, AdjoinRoot.lift_mk, eval₂_C]
    rw [this]
    change evB σ C _ _ h0 ((eqvB C hsm).symm (eqvB C hsm gx)) = 0
    rw [RingEquiv.symm_apply_apply, hev]; simp [evalAt]
  · rw [asIdeal_eq_of_over C σ hsm _ _ h0 v hv, Ideal.mem_comap, RingHom.mem_ker]
    have : yOC C - algebraMap K[X] (OC C) (Polynomial.C yB) =
        eqvB C hsm (AdjoinRoot.mk C.toPoly (X - Polynomial.C (Polynomial.C yB))) := by
      simp only [eqvB, RingEquiv.ofBijective_apply, psiD, AdjoinRoot.lift_mk, eval₂_sub, eval₂_X, eval₂_C]
      rfl
    rw [this]
    change evB σ C _ _ h0 ((eqvB C hsm).symm (eqvB C hsm _)) = 0
    rw [RingEquiv.symm_apply_apply, hev]; simp [evalAt]

include hsm σ in
/-- **The residue field at a rational place has degree `1`.** -/
theorem finrank_placeAt (hn : 2 ≤ C.n) (xB yB : K) (v : HeightOneSpectrum (OC C)) (hv : IsPlaceAt C v xB yB) :
    Module.finrank K (OC C ⧸ v.asIdeal) = 1 := by
  rw [← (ncard_overPlC C σ v hsm).1]
  have : {q : ℂ_[p] × ℂ_[p] | OverPlC σ C v q.1 q.2} = {(embC σ xB, embC σ yB)} := by
    ext ⟨ξ, η⟩
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · exact pt_of_overA C σ hn xB yB v hv ξ η
    · rintro ⟨rfl, rfl⟩; exact overA C σ hsm hn xB yB v hv
  rw [this, Set.ncard_singleton]

omit [DecidableEq K] [CharZero K] in
theorem mk_eq_of_placeAt (v : HeightOneSpectrum (OC C)) (c : OC C) (a : K)
    (h : c - algebraMap K (OC C) a ∈ v.asIdeal) :
    Ideal.Quotient.mk v.asIdeal c = algebraMap K (OC C ⧸ v.asIdeal) a := by
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  exact h

include hsm σ in
/-- **`charpolyAt` at a rational place.** -/
theorem charpolyAt_placeAt (hn : 2 ≤ C.n) (xB yB : K) (v : HeightOneSpectrum (OC C)) (hv : IsPlaceAt C v xB yB) :
    charpolyAt C v (xOC C) = X - Polynomial.C xB ∧ charpolyAt C v (yOC C) = X - Polynomial.C yB := by
  have := v.isMaximal
  have hf := finrank_placeAt C σ hsm hn xB yB v hv
  have hx : Ideal.Quotient.mk v.asIdeal (xOC C) = algebraMap K (OC C ⧸ v.asIdeal) xB := by
    refine mk_eq_of_placeAt C v _ _ ?_
    have e : algebraMap K (OC C) xB = algebraMap K[X] (OC C) (Polynomial.C xB) := by
      rw [IsScalarTower.algebraMap_apply K K[X] (OC C), Polynomial.algebraMap_eq]
    rw [e, xOC, ← map_sub]; exact hv.1
  have hy : Ideal.Quotient.mk v.asIdeal (yOC C) = algebraMap K (OC C ⧸ v.asIdeal) yB := by
    refine mk_eq_of_placeAt C v _ _ ?_
    have e : algebraMap K (OC C) yB = algebraMap K[X] (OC C) (Polynomial.C yB) := by
      rw [IsScalarTower.algebraMap_apply K K[X] (OC C), Polynomial.algebraMap_eq]
    rw [e]; exact hv.2
  constructor
  · rw [charpolyAt, hx, minpoly.eq_X_sub_C, hf, natDegree_X_sub_C, Nat.div_one, pow_one]
  · rw [charpolyAt, hy, minpoly.eq_X_sub_C, hf, natDegree_X_sub_C, Nat.div_one, pow_one]

/-- `normCoord` of a single place. -/
theorem normCoord_single (v : HeightOneSpectrum (OC C)) (c : OC C) :
    normCoord C (Finsupp.single (.inl v) 1 : Divisor C) c = charpolyAt C v c := by
  classical
  rw [normCoord]
  have : (Finsupp.single (Sum.inl v) 1 : Divisor C).support.preimage Sum.inl Sum.inl_injective.injOn = {v} := by
    ext w
    simp [Finsupp.support_single_ne_zero _ one_ne_zero]
  rw [this, Finset.prod_singleton, Finsupp.single_eq_same]
  simp

end Risch.AlgC.M4
