import Risch.AlgC.M4.PointCount

/-!
# ADR 0062 PK′, steps 2–4: the place under a point

For a `ℂ_p`-point `P` of the curve, `evB_P : B → ℂ_p` is evaluation. If some `g ≠ 0` vanishes at `P`, its kernel is a
nonzero prime, so (through `B ≅ OC C`) a finite place `v` with `P` over `v`; and `v` is unique. B1 then gives the
order at `P` of any `z = Σ b_k yᵏ` as `−log v(z)`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
  {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])
  (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
  (ξ η : ℂ_[p]) (h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0)

/-- `OC C ≅ B`. -/
noncomputable def eqvB : AdjoinRoot C.toPoly ≃+* OC C :=
  RingEquiv.ofBijective (psiD C) ⟨psiD_injective C, psiD_surjective C hsm⟩

include h0 in
omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem evB_eq_evK (b : Fin C.n → K[X]) :
    evB σ C ξ η h0 (AdjoinRoot.mk C.toPoly (bivOfVec b)) = Risch.G5.K.evKσ (embC σ) b ξ η := by
  rw [evB_mk, ← evalAt_map_eq, evalAt_bivOfVec]

include h0 in
/-- A place under the point kills exactly `v`. -/
theorem evB_of_mem (v : HeightOneSpectrum (OC C)) (hP : OverPlC σ C v ξ η) (b : AdjoinRoot C.toPoly)
    (hb : psiD C b ∈ v.asIdeal) : evB σ C ξ η h0 b = 0 := by
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective b
  have hlt : v.valuation (FF C) (toFFK C (AdjoinRoot.mk C.toPoly Q)) < 1 := by
    rw [← psiD_spec]; exact (v.valuation_lt_one_iff_mem _).2 hb
  have h := hP.2 _ _ (inRK_mod C Q) hlt
  rw [mk_eq_modK, evB_mk, ← sum_fin_eq_eval₂K C _ _ _ (natDegree_mod_lt C Q)]
  exact h

include hsm h0 in
theorem asIdeal_eq_of_over (v : HeightOneSpectrum (OC C)) (hP : OverPlC σ C v ξ η) :
    v.asIdeal = (RingHom.ker (evB σ C ξ η h0)).comap ((eqvB C hsm).symm : OC C →+* AdjoinRoot C.toPoly) := by
  have := v.isMaximal
  refine this.eq_of_le ?_ fun z hz => ?_
  · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one, RingHom.mem_ker, map_one]; exact one_ne_zero
  · rw [Ideal.mem_comap, RingHom.mem_ker]
    apply evB_of_mem C σ ξ η h0 v hP
    change psiD C ((eqvB C hsm).symm z) ∈ v.asIdeal
    rw [show psiD C ((eqvB C hsm).symm z) = z from (eqvB C hsm).apply_symm_apply z]
    exact hz

include hsm h0 in
/-- **The place under a point is unique.** -/
theorem over_unique (v v' : HeightOneSpectrum (OC C)) (hP : OverPlC σ C v ξ η) (hP' : OverPlC σ C v' ξ η) :
    v = v' :=
  HeightOneSpectrum.ext (by rw [asIdeal_eq_of_over C σ hsm ξ η h0 v hP, asIdeal_eq_of_over C σ hsm ξ η h0 v' hP'])

include hsm h0 in
/-- **A point where a nonzero `g` vanishes lies over a place.** -/
theorem exists_over (g : AdjoinRoot C.toPoly) (hg : g ≠ 0) (hgP : evB σ C ξ η h0 g = 0) :
    ∃ v : HeightOneSpectrum (OC C), OverPlC σ C v ξ η := by
  set e := eqvB C hsm
  set 𝔫 := (RingHom.ker (evB σ C ξ η h0)).comap (e.symm : OC C →+* AdjoinRoot C.toPoly)
  have := RingHom.ker_isPrime (evB σ C ξ η h0)
  have hprime : 𝔫.IsPrime := Ideal.comap_isPrime _ _
  have hne : 𝔫 ≠ ⊥ := by
    intro hb
    have : e g ∈ 𝔫 := by
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change evB σ C ξ η h0 (e.symm (e g)) = 0
      rw [e.symm_apply_apply]; exact hgP
    rw [hb, Ideal.mem_bot] at this
    exact hg (e.injective (by rw [this, map_zero]))
  refine ⟨⟨𝔫, hprime, hne⟩, ⟨by rw [evalAt_map_eq]; exact h0, fun z b hz hlt => ?_⟩⟩
  set zO := psiD C (AdjoinRoot.mk C.toPoly (bivOfVec b))
  have hzO : algebraMap (OC C) (FF C) zO = z := by rw [psiD_spec, toFFK_bivOfVec C z b hz]
  have hmem : zO ∈ 𝔫 := by
    rw [← hzO] at hlt
    exact ((⟨𝔫, hprime, hne⟩ : HeightOneSpectrum (OC C)).valuation_lt_one_iff_mem _).1 hlt
  rw [Ideal.mem_comap, RingHom.mem_ker] at hmem
  change evB σ C ξ η h0 (e.symm (e (AdjoinRoot.mk C.toPoly (bivOfVec b)))) = 0 at hmem
  rw [e.symm_apply_apply, evB_eq_evK] at hmem
  exact hmem

include hsm in
/-- At a point over no place, `Σ b_k yᵏ ≠ 0` has order `0`. -/
theorem order_of_not_over (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (Xs Ys : PowerSeries ℂ_[p])
    (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys) (z : FF C) (b : Fin C.n → K[X]) (hz : Risch.G5.K.InRK C z b)
    (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (hz0 : z ≠ 0) (hno : ¬∃ v, OverPlC σ C v ξ η) :
    (evalSer (bivσ σ (bivOfVec b)) Xs Ys).order = 0 := by
  have hF : eval₂ (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys C.toPoly = 0 := by
    have := hpar.2.2.1; rw [evalSer_bivσ σ Xs Ys C.toPoly hint] at this; exact this
  have h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0 := by
    have := cc_εK σ ξ η Xs Ys hpar.1 hpar.2.1 C.toPoly
    change PowerSeries.constantCoeff (eval₂ _ Ys C.toPoly) = _ at this
    rw [hF, map_zero] at this; exact this.symm
  set g := AdjoinRoot.mk C.toPoly (bivOfVec b)
  have hg0 : g ≠ 0 := fun h => hz0 (by rw [← toFFK_bivOfVec C z b hz]; change toFFK C g = 0; rw [h, map_zero])
  have hev : evB σ C ξ η h0 g ≠ 0 := fun h => hno (exists_over C σ hsm ξ η h0 g hg0 h)
  rw [evalSer_bivσ σ Xs Ys _ (int_bivOfVec σ b hb), ← εB_mk σ C Xs Ys hF]
  by_contra hne
  apply hev
  rw [← cc_εB σ C ξ η Xs Ys hpar.1 hpar.2.1 hF h0]
  exact PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 hne

end Risch.AlgC.M4
