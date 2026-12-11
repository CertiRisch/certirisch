import Risch.AlgC.M4.P6.PointsP
import Risch.AlgC.M4.P6.OrdMul
import Risch.AlgC.M4.Top
import Risch.AlgC.M4.Bridge4

/-!
# ADR 0062 P6 (C, the reduction): a witness's `e` is the multiplicity of its points

At a point `(ξ, η)` over a finite place `v` of a curve `F = 0`, with `v(π(x)) = exp(−e)` for a separable `π` vanishing
at `ξ`, the multiplicity of `η` as a root of `F(ξ, ·)` is `e` (`mult_eq_e_C` over `ℂ_p`, `mult_eq_e` over `𝕂`).

Proof: `parP` is a local parametrization (`ParAt`), so milestone 4's B1 (`order_parAt_eq_val`) gives
`ord_{(ξ, η)} π(x) = e`; and `ordAff_C` gives `ord_{(ξ, η)} π(x) = mult_ξ(π)·mult_η F(ξ, ·)` with `mult_ξ(π) = 1`.

With `val_piHat_ofK` (`v(π̂(x)) = exp(−e_w)` at a witnessed place) this is the bridge between a checked witness's
`e_w` and the geometry of its points, which the reduction lemmas (and P7's prime search) use.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4

namespace Risch.AlgC.M4.P6

section Par

variable {E : Type*} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

lemma cc_parP_snd (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0) : cc (parP F ξ η).2 = η := by
  rw [parP]
  by_cases hy : evalAt (derivative F) ξ η ≠ 0
  · rw [if_pos hy]; exact (brY_spec F ξ η h0 hy).2
  · rw [if_neg hy]; simp

lemma coeff_one_parP (F : E[X][X]) (ξ η : E) :
    PowerSeries.coeff 1 (parP F ξ η).1 ≠ 0 ∨ PowerSeries.coeff 1 (parP F ξ η).2 ≠ 0 := by
  rw [parP]
  by_cases hy : evalAt (derivative F) ξ η ≠ 0
  · rw [if_pos hy]; left; simp
  · rw [if_neg hy]; right; simp

end Par

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Cp

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The vector of `π(x)`. -/
noncomputable def vecX (n : ℕ) (π : K[X]) : Fin n → K[X] := fun k => if (k : ℕ) = 0 then π else 0

omit [DecidableEq K] [CharZero K] in
lemma bivOfVec_vecX (n : ℕ) (hn : 1 ≤ n) (π : K[X]) : bivOfVec (vecX n π) = Polynomial.C π := by
  rw [bivOfVec, Finset.sum_eq_single ⟨0, hn⟩ (fun b _ hb => by
    rw [vecX, if_neg (fun h => hb (Fin.ext h)), monomial_zero_right]) (by simp)]
  simp [vecX]

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
lemma inRK_vecX (hn : 1 ≤ C.n) (π : K[X]) :
    InRK C (algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) π)) (vecX C.n π) := by
  rw [InRK, Finset.sum_eq_single ⟨0, hn⟩ (fun b _ hb => by
    rw [vecX, if_neg (fun h => hb (Fin.ext h)), map_zero, map_zero, zero_mul]) (by simp)]
  simp [vecX]

/-- **The multiplicity of a point is its place's `e`** (over `ℂ_p`). -/
theorem mult_eq_e_C (hn : 1 ≤ C.n) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hsm : SmoothCp (bivσ σ C.toPoly)) (v : HeightOneSpectrum (OC C)) (ξ η : ℂ_[p])
    (hP : OverPlC σ C v ξ η) (π : K[X]) (hπi : ∀ j, ‖σ (π.coeff j)‖ ≤ 1) (hπs : π.Separable)
    (e : ℕ) (he : 1 ≤ e)
    (hval : Place.val C (.inl v) (algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) π)) =
      WithZero.exp (-(e : ℤ))) :
    ((C.toPoly.map (mapRingHom (embC σ))).map (evalRingHom ξ)).rootMultiplicity η = e := by
  set F := C.toPoly
  set G := F.map (mapRingHom (embC σ)) with hG
  have h0 : evalAt G ξ η = 0 := hP.1
  have hsmP : evalAt (dXL G) ξ η ≠ 0 ∨ evalAt (derivative G) ξ η ≠ 0 := by
    have h := hsm ξ η (by rw [evalPt_eq_evalAt, bivσ_map σ F hint]; exact h0)
    rw [evalPt_eq_evalAt, evalPt_eq_evalAt, derivX_bivσ_map σ F hint, derivative_bivσ_map σ F hint] at h
    rw [hG, dXL_mapP, derivative_mapP]; exact h
  set Xs := (parP G ξ η).1
  set Ys := (parP G ξ η).2
  have hpar : ParAt (bivσ σ F) ξ η Xs Ys := by
    refine ⟨cc_parP_fst G ξ η h0 hsmP, cc_parP_snd G ξ η h0, ?_, coeff_one_parP G ξ η⟩
    rw [evalSer_eq_evalSerL, bivσ_map σ F hint]; exact evalSerL_parP_self G ξ η h0 hsmP
  have hbi : ∀ k j, ‖σ ((vecX C.n π k).coeff j)‖ ≤ 1 := fun k j => by
    unfold vecX; split_ifs
    · exact hπi j
    · simp
  have hord := (order_parAt_eq_val σ C hint hsm v ξ η hP Xs Ys hpar _ (vecX C.n π) (inRK_vecX C hn π) hbi e).2
    hval
  have hint2 : ∀ i j, ‖σ (((bivOfVec (vecX C.n π)).coeff i).coeff j)‖ ≤ 1 := fun i j => by
    rw [bivOfVec_vecX C.n hn, coeff_C]; split_ifs
    · exact hπi j
    · simp
  rw [evalSer_eq_evalSerL, bivσ_map σ _ hint2, bivOfVec_vecX C.n hn, Polynomial.map_C, coe_mapRingHom] at hord
  have hπ0 : π ≠ 0 := hπs.ne_zero
  have hπσ0 : π.map (embC σ) ≠ 0 := (Polynomial.map_ne_zero_iff (embC σ).injective).2 hπ0
  have hGξ : G.map (evalRingHom ξ) ≠ 0 := by
    have hm : (G.map (evalRingHom ξ)).Monic := ((Risch.GC.K.toPoly_monic C).map _).map _
    exact hm.ne_zero
  have hroot : (π.map (embC σ)).IsRoot ξ := by
    have hlt : Place.val C (.inl v) (algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) π)) < 1 := by
      rw [hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have := hP.2 _ (vecX C.n π) (inRK_vecX C hn π) hlt
    rw [← evalAt_bivOfVecτ, bivOfVec_vecX C.n hn, Polynomial.map_C, evalAt, Polynomial.map_C, eval_C,
      coe_mapRingHom, coe_evalRingHom] at this
    rw [IsRoot, eval_map]; rw [eval_map] at this; exact this
  have hm1 : (π.map (embC σ)).rootMultiplicity ξ = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable (hπs.map) ξ)
      ((rootMultiplicity_pos hπσ0).2 hroot)
  have hC := ordAff_C G (π.map (embC σ)) ξ η h0 hsmP hGξ hπσ0
  rw [ordAff] at hC
  rw [hC, hm1, Nat.cast_one, one_mul] at hord
  exact_mod_cast hord

end Cp

section Kp

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "𝕂" => PadicAlgCl p

omit [DecidableEq K] [CharZero K] in
lemma embC_eq : embC σ = (algebraMap 𝕂 ℂ_[p]).comp (embσ σ) := by
  ext c
  simp only [embC, embσ, RingHom.comp_apply]
  exact IsScalarTower.algebraMap_apply ℚ_[p] 𝕂 ℂ_[p] (σ c)

/-- A `𝕂`-point over `v` is a `ℂ_p`-point over `v`. -/
lemma overPlC_of_overPlσP (v : HeightOneSpectrum (OC C)) (ξ η : 𝕂)
    (hP : OverPlσP (embσ σ) C (.inl v) (.inl (ξ, η))) :
    OverPlC σ C v (algebraMap 𝕂 ℂ_[p] ξ) (algebraMap 𝕂 ℂ_[p] η) := by
  have hmap : ∀ a : K[X][X], evalAt (a.map (mapRingHom (embC σ))) (algebraMap 𝕂 ℂ_[p] ξ)
      (algebraMap 𝕂 ℂ_[p] η) = algebraMap 𝕂 ℂ_[p] (evalAt (a.map (mapRingHom (embσ σ))) ξ η) := fun a => by
    rw [← evalAt_map, Polynomial.map_map, embC_eq, ← mapRingHom_comp]
  refine ⟨by rw [hmap, hP.1, map_zero], fun z b hz hlt => ?_⟩
  rw [← evalAt_bivOfVecτ, hmap, evalAt_bivOfVecτ, hP.2 z b hz hlt, map_zero]

/-- **The multiplicity of a point is its place's `e`** (over `𝕂`). -/
theorem mult_eq_e (hn : 1 ≤ C.n) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hsm : SmoothCp (bivσ σ C.toPoly)) (v : HeightOneSpectrum (OC C)) (ξ η : 𝕂)
    (hP : OverPlσP (embσ σ) C (.inl v) (.inl (ξ, η))) (π : K[X]) (hπi : ∀ j, ‖σ (π.coeff j)‖ ≤ 1)
    (hπs : π.Separable) (e : ℕ) (he : 1 ≤ e)
    (hval : Place.val C (.inl v) (algebraMap (RatFunc K) (FF C) (algebraMap K[X] (RatFunc K) π)) =
      WithZero.exp (-(e : ℤ))) :
    ((C.toPoly.map (mapRingHom (embσ σ))).map (evalRingHom ξ)).rootMultiplicity η = e := by
  have h := mult_eq_e_C σ C hn hint hsm v _ _ (overPlC_of_overPlσP σ C v ξ η hP) π hπi hπs e he hval
  rw [eq_rootMultiplicity_map (algebraMap 𝕂 ℂ_[p]).injective η]
  convert h using 2
  rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext c
  · simp [embC_eq]
  · simp

end Kp

end Risch.AlgC.M4.P6
