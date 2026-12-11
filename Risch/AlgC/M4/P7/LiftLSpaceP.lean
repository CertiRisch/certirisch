import Risch.AlgC.M4.P7.LiftMemP

/-!
# ADR 0062 P7 (A2, step 11): `L(X) ≠ 0` once `deg X ≥ g` (Riemann over `K`)

Riemann's inequality on P over `K̄` (`riemann_P`, `k = K`) applied to the lift of `X` gives a nonzero
`v ∈ L_{K,q₀}(X_K̄)` once `deg X ≥ g`. Then `z = (Σ vₖyᵏ)/q₀` lies in `L(X)`: at each place `u`, a `K̄`-point over `u`,
moved to `𝕂` by an embedding `ι` extending `σ`, reads `v_u(z)` off the orders (the bridges, after scaling to integral
coordinates).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3 ordInfDatum)

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "Kb" => AlgebraicClosure K

/-- `cstK` commutes with mapping coefficients. -/
theorem cstK_map {T : Type} [Field T] (τ : K →+* T) (n : ℕ) (q : K[X]) :
    (fun k => (Risch.G5.cstK n q k).map τ) = Risch.G5.cstK n (q.map τ) := by
  funext k; simp only [Risch.G5.cstK]; split_ifs <;> simp

/-- **The pole bound** for Riemann's inequality. -/
theorem hpole_q₀ (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K Kb)))) (Dv : Divisor C) (q₀ : K[X])
    (hq₀ : q₀ ≠ 0)
    (hq₀v : ∀ (v : HeightOneSpectrum (OC C)) (ξ η : Kb), OverPlσP (algebraMap K Kb) C (.inl v) (.inl (ξ, η)) →
      (Dv (.inl v)).toNat ≤ (q₀.map (algebraMap K Kb)).rootMultiplicity ξ) (ξ η : Kb)
    (h0 : evalAt (C.toPoly.map (mapRingHom (algebraMap K Kb))) ξ η = 0) :
    ((liftDivP C (algebraMap K Kb) Dv (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
      ordP C.n (C.toPoly.map (mapRingHom (algebraMap K Kb))) (Risch.G5.cstK C.n (q₀.map (algebraMap K Kb)))
        (.inl (ξ, η)) := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  set τ := algebraMap K Kb
  set F := C.toPoly.map (mapRingHom τ)
  have hfin := finite_overτ C τ hC hsm
  have hfm : F.map (evalRingHom ξ) ≠ 0 := ((Risch.GC.K.toPoly_monic C).map _).map _ |>.ne_zero
  have hq0τ : q₀.map τ ≠ 0 := (Polynomial.map_ne_zero_iff τ.injective).2 hq₀
  have hord : ordP C.n F (Risch.G5.cstK C.n (q₀.map τ)) (.inl (ξ, η)) =
      (((q₀.map τ).rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η : ℕ) : WithTop ℤ) := by
    show Risch.G5.ofENat (ordAff F (bivOfVec _) ξ η) = _
    rw [bivOfVec_cstK C.n hn, ordAff_C F _ ξ η h0 (hsm.1 ξ η h0) hfm hq0τ, ← Nat.cast_mul]; rfl
  rw [hord]
  by_cases hover : ∃ v, OverPlσP τ C v (.inl (ξ, η))
  · obtain ⟨v, hv⟩ := hover
    rcases v with v | w
    · rw [liftDivP_apply_over C τ hfin Dv _ (.inl v) hv (fun u hu => place_uniqueτ C τ hC hsq hsm _ u _ hv hu)]
      have h1 := hq₀v v ξ η hv
      have hm1 : 1 ≤ (F.map (evalRingHom ξ)).rootMultiplicity η := (rootMultiplicity_pos hfm).2 h0
      have : (Dv (.inl v)) ≤ ((q₀.map τ).rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η : ℕ) := by
        have := Int.self_le_toNat (Dv (.inl v))
        have h2 : (q₀.map τ).rootMultiplicity ξ ≤ (q₀.map τ).rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η :=
          Nat.le_mul_of_pos_right _ hm1
        omega
      calc ((Dv (.inl v) : ℤ) : WithTop ℤ) ≤ ((((q₀.map τ).rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η : ℕ) : ℤ) : WithTop ℤ) :=
            WithTop.coe_le_coe.2 this
        _ = _ := by norm_cast
    · exact (show False from hv).elim
  · push Not at hover
    rw [liftDivP_apply_none C τ hfin Dv _ hover]
    simp

section Mem

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

/-- **`L(X) ≠ 0` once `deg X ≥ g`** (P, over `K`). -/
theorem exists_mem_LSpace (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K Kb))))
    (hsm𝕂 : SmoothProjP C.n (C.toPoly.map (mapRingHom (embσ σ))))
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmC : SmoothCp (bivσ σ C.toPoly))
    (hsmCI : SmoothCp (bivσ σ C.atInf.toPoly)) (Dv : Divisor C)
    (hdeg : (genusP C.n : ℤ) ≤ Dv.sum fun v m => m * (cntP C v : ℤ)) :
    ∃ z : FF C, z ≠ 0 ∧ z ∈ LSpace C Dv := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  set τ := algebraMap K Kb with hτ
  set F₁ := C.toPoly.map (mapRingHom τ) with hF₁
  have hdegC : C.toPoly.natDegree = C.n := by
    have := Risch.GC.K.natDegree_toPolyK C hC.2.1
    rwa [Curve.toPolyK, natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K))] at this
  have hfin₁ := finite_overτ C τ hC hsm
  obtain ⟨q₀, hq₀, hq₀v⟩ := exists_q₀ C τ hn Dv
  set D := liftDivP C τ Dv with hD
  have hDc : ∀ P, D P ≠ 0 → onCurveP C.n F₁ P := fun P hP => by
    by_contra hon
    apply hP
    refine liftDivP_apply_none C τ hfin₁ Dv P fun u hu => hon (onCurve_of_over C τ u P hu)
  obtain ⟨r, vs, hli, hmem, hr⟩ := riemann_P (K := Kb) (k := K) C.n hn C.toPoly
    (fun i hi => coeff_eq_zero_of_natDegree_lt (by omega))
    (by rw [← hdegC]; exact (Risch.GC.K.toPoly_monic C).coeff_natDegree)
    (fun ξ η h => hsm.1 ξ η h) (by rw [topF_mapP]; exact hsq.map) D (ratK3_liftDivP C hC hsm Dv) hDc q₀ hq₀
    (fun ξ η h0 => hpole_q₀ C hC hsq hsm Dv q₀ hq₀ hq₀v ξ η h0)
  have hdD : degK3 D = Dv.sum fun v m => m * (cntP C v : ℤ) := degK3_liftDivP_eq C τ hC hsq hsm Dv
  have hr1 : 1 ≤ r := by omega
  set v := vs ⟨0, hr1⟩ with hvdef
  have hv0 : v ≠ 0 := hli.ne_zero _
  have hvm := hmem ⟨0, hr1⟩
  -- the function
  set N : FF C := ∑ k : Fin C.n, algebraMap K[X] (FF C) (v k) * yF C ^ (k : ℕ) with hN
  have hNv : InRK C N v := by
    rw [InRK, hN]; refine Finset.sum_congr rfl fun k _ => ?_; rw [← IsScalarTower.algebraMap_apply]
  have hN0 : N ≠ 0 := inRK_ne_zero C hC N v hNv hv0
  have hqF : algebraMap K[X] (FF C) q₀ ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq₀)
  refine ⟨N * (algebraMap K[X] (FF C) q₀)⁻¹, mul_ne_zero hN0 (inv_ne_zero hqF), fun u => ?_⟩
  -- a point over `u`, and the inequality there
  have hnc : {P : PtK3 Kb | OverPlσP τ C u P}.ncard ≠ 0 := by
    rw [ncard_over C τ hC hsq hsm u]; exact (cntP_pos C u).ne'
  obtain ⟨P₁, hP₁⟩ := Set.nonempty_of_ncard_ne_zero hnc
  have hon₁ := onCurve_of_over C τ u P₁ hP₁
  have hineq := hvm P₁ hon₁
  rw [hD, liftDivP_apply_over C τ hfin₁ Dv P₁ u hP₁ (fun u' hu' => place_uniqueτ C τ hC hsq hsm u u' P₁ hP₁ hu')]
    at hineq
  -- move to `𝕂`
  letI : Algebra K 𝕂 := (embσ σ).toAlgebra
  set ι : Kb →+* 𝕂 := ((IsAlgClosed.lift : Kb →ₐ[K] 𝕂) : Kb →+* 𝕂) with hιdef
  have hι : ι.comp τ = embσ σ := (IsAlgClosed.lift : Kb →ₐ[K] 𝕂).comp_algebraMap
  have hP₂ : OverPlσP (embσ σ) C u (mapPt ι P₁) := hι ▸ (overPlσP_map_iff C τ ι u P₁).2 hP₁
  have hon₂ := onCurve_of_over C (embσ σ) u _ hP₂
  have htr : ∀ b : Fin C.n → K[X], ordP C.n (C.toPoly.map (mapRingHom (embσ σ))) (fun k => (b k).map (embσ σ))
      (mapPt ι P₁) = ordP C.n F₁ (fun k => (b k).map τ) P₁ := fun b => by
    rw [← hι]; exact ordP_map C τ ι hC hsq hsm b P₁ hon₁
  -- integral scaling
  obtain ⟨Nn, hNn⟩ := exists_pow_int σ ((Finset.univ.biUnion fun k => (v k).support.image (v k).coeff) ∪
    q₀.support.image q₀.coeff)
  set c : K := (p : K) ^ Nn with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hcv : ∀ k j, ‖σ ((Polynomial.C c * v k).coeff j)‖ ≤ 1 := fun k j => by
    rw [coeff_C_mul]
    by_cases hj : j ∈ (v k).support
    · exact hNn _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩))
    · rw [Polynomial.notMem_support_iff.1 hj, mul_zero, map_zero, norm_zero]; exact zero_le_one
  have hcq : ∀ k j, ‖σ ((Risch.G5.cstK C.n (Polynomial.C c * q₀) k).coeff j)‖ ≤ 1 := fun k j => by
    unfold Risch.G5.cstK; split_ifs
    · rw [coeff_C_mul]
      by_cases hj : j ∈ q₀.support
      · exact hNn _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, hj, rfl⟩))
      · rw [Polynomial.notMem_support_iff.1 hj, mul_zero, map_zero, norm_zero]; exact zero_le_one
    · simp
  -- the two functions and their coordinates
  set w₂ : FF C := algebraMap K[X] (FF C) (Polynomial.C c) * N with hw₂
  set w₁ : FF C := algebraMap K[X] (FF C) (Polynomial.C c * q₀) with hw₁
  have hcF : algebraMap K[X] (FF C) (Polynomial.C c) ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2
      (Polynomial.C_ne_zero.2 hc0))
  have hw₂0 : w₂ ≠ 0 := mul_ne_zero hcF hN0
  have hw₁0 : w₁ ≠ 0 := by rw [hw₁, map_mul]; exact mul_ne_zero hcF hqF
  have hw₂R : InRK C w₂ fun k => Polynomial.C c * v k := by
    rw [InRK, hw₂, hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), map_mul]
    ring
  have hw₁R : InRK C w₁ (Risch.G5.cstK C.n (Polynomial.C c * q₀)) := by
    have := inRK_vecX C hn (Polynomial.C c * q₀)
    rw [← IsScalarTower.algebraMap_apply] at this
    convert this using 1
    funext k
    simp [Risch.G5.cstK, vecX]
  have hb₂ := untop_ordP_over C σ hC hsq hint hsmC hsmCI w₂ hw₂0 _ hw₂R hcv u _ hP₂
  have hb₁ := untop_ordP_over C σ hC hsq hint hsmC hsmCI w₁ hw₁0 _ hw₁R hcq u _ hP₂
  -- scaling does not change orders over `𝕂`
  set F₂ := C.toPoly.map (mapRingHom (embσ σ)) with hF₂
  have hf₂ : ∀ ξ, F₂.map (evalRingHom ξ) ≠ 0 := fun ξ => (((Risch.GC.K.toPoly_monic C).map _).map _).ne_zero
  have hcσ : embσ σ c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hs₂ : ordP C.n F₂ (fun k => (Polynomial.C c * v k).map (embσ σ)) (mapPt ι P₁) =
      ordP C.n F₂ (fun k => (v k).map (embσ σ)) (mapPt ι P₁) := by
    simp only [Polynomial.map_mul, Polynomial.map_C]
    exact ordP_smul_C F₂ hn _ _ hcσ _ hon₂ hsm𝕂.1 hf₂
  have hs₁ : ordP C.n F₂ (fun k => (Risch.G5.cstK C.n (Polynomial.C c * q₀) k).map (embσ σ)) (mapPt ι P₁) =
      ordP C.n F₂ (fun k => (Risch.G5.cstK C.n q₀ k).map (embσ σ)) (mapPt ι P₁) := by
    have : (fun k => (Risch.G5.cstK C.n (Polynomial.C c * q₀) k).map (embσ σ)) =
        fun k => Polynomial.C (embσ σ c) * (Risch.G5.cstK C.n q₀ k).map (embσ σ) := by
      funext k; simp only [Risch.G5.cstK]; split_ifs <;> simp
    rw [this]
    exact ordP_smul_C F₂ hn _ _ hcσ _ hon₂ hsm𝕂.1 hf₂
  rw [hs₂, htr] at hb₂
  rw [hs₁, htr, cstK_map] at hb₁
  -- finiteness over `K̄`, then the inequality
  have hshF₁ : ∀ i j, (F₁.coeff i).coeff j ≠ 0 → i + j ≤ C.n := fun i j h => hC.2.2 i j (by
    rw [hF₁, coeff_map, coe_mapRingHom, coeff_map] at h; exact fun h0 => h (by rw [h0, map_zero]))
  have hmonF₁ : F₁.Monic := (Risch.GC.K.toPoly_monic C).map _
  have hdegF₁ : F₁.natDegree = C.n := by rw [hF₁, (Risch.GC.K.toPoly_monic C).natDegree_map, hdegC]
  have hsepF₁ : (topF C.n F₁).Separable := by rw [hF₁, topF_mapP]; exact hsq.map
  have hvτ : (fun k => (v k).map τ) ≠ 0 := fun h => hv0 (funext fun k => by
    have := congrFun h k; exact (Polynomial.map_eq_zero_iff τ.injective).1 this)
  have hRv : resultant F₁ (bivOfVec fun k => (v k).map τ) ≠ 0 :=
    resultant_ne_zero_of_lt C.n hn F₁ hshF₁ hsm hmonF₁ hdegF₁ _ (fun h0 => hvτ (funext fun k => by
      have := coeff_bivOfVec (fun k => (v k).map τ) k; rw [h0, coeff_zero] at this; exact this.symm))
      (natDegree_bivOfVec_lt C.n hn _)
  have hRq : resultant F₁ (bivOfVec (Risch.G5.cstK C.n (q₀.map τ))) ≠ 0 :=
    resultant_cstK (n := C.n) (F := F₁) hn _ ((Polynomial.map_ne_zero_iff τ.injective).2 hq₀)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1
    (ordP_ne_top C.n F₁ hshF₁ hmonF₁ hdegF₁ hsm hsepF₁ _ hRq P₁ hon₁)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1
    (ordP_ne_top C.n F₁ hshF₁ hmonF₁ hdegF₁ hsm hsepF₁ _ hRv P₁ hon₁)
  rw [← ha, ← hb, ← WithTop.coe_add, WithTop.coe_le_coe] at hineq
  rw [← ha, WithTop.untopD_coe] at hb₁
  rw [← hb, WithTop.untopD_coe] at hb₂
  -- the valuation
  have hz : N * (algebraMap K[X] (FF C) q₀)⁻¹ = w₂ * w₁⁻¹ := by
    rw [hw₂, hw₁, map_mul]; field_simp
  rw [hz, Place.val_mul'K, Place.val_inv'K C u hw₁0, ← WithZero.exp_log (Place.val_ne_zero'K C u hw₂0),
    ← WithZero.exp_log (Place.val_ne_zero'K C u hw₁0), ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
  omega

end Mem

end Risch.AlgC.M4.P7
