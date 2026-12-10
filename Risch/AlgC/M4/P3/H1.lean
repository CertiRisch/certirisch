import Risch.AlgC.M4.P3.H3Q

/-!
# ADR 0062 P3, H1: `E·(yⁱ)′` has polynomial coordinates (Trager Lemma [1], for smooth plane curves)

For `R ≠ 0` with `F·P + F_y·Q = R(x)` and `E` squarefree divisible by every prime factor of `R` (`E = rad R`): at every place `v`,
`v(E·F_x) ≤ v(F_y)`, through a `ℂ_p`-point and a parametrization (B1): where `F_y(P) = 0`, smoothness gives
`F_x(P) ≠ 0`, the chain rule `F_x·X′ + F_y·Y′ = 0` gives `ord F_y ≤ ord X′ = e − 1`, and `E(ξ) = 0` gives
`ord E(X) = e`. So `E·F_x/F_y ∈ OC = K[x][y]` (Lemma 1), which gives the derivative matrix `M` (`MatId`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P3

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

section Val

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "dS" => PowerSeries.derivative (R := ℂ_[p])

/-- **H1, one point.** Along a parametrization at a point of `C`, `ord F_y(X, Y) ≤ ord (E·F_x)(X, Y)` when both are
finite. -/
theorem order_Fy_le (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (ξ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys)
    (E R : K[X]) (P Q : K[X][X]) (hPQ : C.toPoly * P + derivative C.toPoly * Q = Polynomial.C R)
    (hR0 : R ≠ 0) (hRE : ∀ V : K[X], Prime V → V ∣ R → V ∣ E) (hE : IsCoprime E (derivative E)) (m1 m2 : ℕ)
    (h1 : (εK σ Xs Ys (Polynomial.C E * dXL C.toPoly)).order = m1)
    (h2 : (εK σ Xs Ys (derivative C.toPoly)).order = m2) : m2 ≤ m1 := by
  have hF : εK σ Xs Ys C.toPoly = 0 := by
    have := hpar.2.2.1; rwa [evalSer_bivσ σ Xs Ys C.toPoly hint] at this
  have hpt : ∀ a : K[X][X], PowerSeries.constantCoeff (εK σ Xs Ys a) = 0 →
      evalAt (a.map (mapRingHom (embC σ))) ξ η = 0 := fun a ha => by
    rw [evalAt_map_eq, ← cc_εK σ ξ η Xs Ys hpar.1 hpar.2.1]; exact ha
  by_cases hy : PowerSeries.constantCoeff (εK σ Xs Ys (derivative C.toPoly)) = 0
  swap
  · rw [PowerSeries.order_zero_of_isUnit ((PowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 hy))] at h2
    have : m2 = 0 := by exact_mod_cast h2.symm
    omega
  -- `F_y(P) = 0`, so `F_x(P) ≠ 0`
  have hFpt : evalPt (bivσ σ C.toPoly) ξ η = 0 := by
    rw [evalPt_eq_evalAt, bivσ_map σ C.toPoly hint]
    exact hpt _ (by rw [hF, map_zero])
  have hx : PowerSeries.constantCoeff (εK σ Xs Ys (dXL C.toPoly)) ≠ 0 := by
    intro hx0
    rcases hsmCp ξ η hFpt with h | h
    · exact h (by rw [evalPt_eq_evalAt, derivX_bivσ_map σ _ hint]; exact hpt _ hx0)
    · exact h (by rw [evalPt_eq_evalAt, derivative_bivσ_map σ _ hint]; exact hpt _ hy)
  have hxo : (εK σ Xs Ys (dXL C.toPoly)).order = 0 :=
    PowerSeries.order_zero_of_isUnit ((PowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 hx))
  -- `R(ξ) = 0`, so `E(ξ) = 0`
  have hR : (R.map (embC σ)).eval ξ = 0 := by
    have := congrArg (fun a => PowerSeries.constantCoeff (εK σ Xs Ys a)) hPQ
    simp only [map_add, map_mul, hF, zero_mul, zero_add, hy] at this
    rw [εK_C, cc_eX σ ξ Xs hpar.1] at this
    exact this.symm
  have hEr : (E.map (embC σ)).eval ξ = 0 := by
    classical
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hR0
    have h1 := congrArg (fun q => (q.map (embC σ)).eval ξ) hu
    simp only [Polynomial.map_mul, Polynomial.eval_mul, hR] at h1
    have hu0 : ((u : K[X]).map (embC σ)).eval ξ ≠ 0 := by
      obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
      rw [← hcu, Polynomial.map_C, Polynomial.eval_C]
      exact (_root_.map_ne_zero _).2 hc.ne_zero
    have h2 : (((UniqueFactorizationMonoid.normalizedFactors R).prod).map (embC σ)).eval ξ = 0 :=
      (mul_eq_zero.1 h1).resolve_right hu0
    rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.map_map] at h2
    obtain ⟨V, hV, hV0⟩ := Multiset.mem_map.1 h2
    obtain ⟨s, hs⟩ := hRE V (UniqueFactorizationMonoid.prime_of_normalized_factor V hV)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hV)
    have := congrArg (fun q => (q.map (embC σ)).eval ξ) hs
    simp only [Polynomial.map_mul, Polynomial.eval_mul] at this
    rw [this]
    simp only [Function.comp_apply] at hV0
    rw [hV0, zero_mul]
  -- the orders
  rw [map_mul, PowerSeries.order_mul, hxo, add_zero, εK_C, order_eX_root σ E hE ξ Xs hpar.1 hEr] at h1
  have he1 : 1 ≤ m1 := by
    by_contra h0
    have : m1 = 0 := by omega
    rw [this] at h1
    have hne : Xs - PowerSeries.C ξ ≠ 0 := by intro h0; rw [h0, PowerSeries.order_zero] at h1; simp at h1
    have := PowerSeries.coeff_order hne
    rw [h1] at this
    simp [hpar.1] at this
  have hX'o := order_derivative (Xs - PowerSeries.C ξ) m1 he1 h1
  rw [map_sub, PowerSeries.derivative_C, sub_zero] at hX'o
  have hch := deriv_εK σ Xs Ys C.toPoly
  rw [hF, map_zero] at hch
  have h3 : εK σ Xs Ys (derivative C.toPoly) * dS Ys = -(εK σ Xs Ys (dXL C.toPoly) * dS Xs) := by
    linear_combination hch.symm
  have h4 := congrArg PowerSeries.order h3
  rw [PowerSeries.order_neg, PowerSeries.order_mul, PowerSeries.order_mul, hxo, zero_add, h2, hX'o] at h4
  have h5 : (m2 : ℕ∞) ≤ ((m1 - 1 : ℕ) : ℕ∞) := by rw [← h4]; exact le_self_add
  have := ENat.natCast_le_natCast.1 h5
  omega

end Val

section Global

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- `K[x][y] → FF C`. -/
noncomputable def toFFB : K[X][X] →+* FF C := (toFFK C).comp (AdjoinRoot.mk C.toPoly)

/-- The coordinates of `G mod F`. -/
noncomputable def modVec (G : K[X][X]) : Fin C.n → K[X] := fun k => (G %ₘ C.toPoly).coeff k

lemma bivOfVec_modVec (G : K[X][X]) : bivOfVec (modVec C G) = G %ₘ C.toPoly := by
  ext1 i
  rw [coeff_bivOfVec]
  split_ifs with h
  · rfl
  · symm
    refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le ?_ (not_lt.1 h))
    rw [← Risch.G5.K.natDegree_toPolyK C]
    exact natDegree_modByMonic_lt _ (Risch.GC.K.toPoly_monic C) (by
      intro h1; have := congrArg natDegree h1
      rw [Risch.G5.K.natDegree_toPolyK, natDegree_one] at this; have := n_pos C; omega)

lemma toFFB_mod (G : K[X][X]) : toFFB C (G %ₘ C.toPoly) = toFFB C G := by
  simp only [toFFB, RingHom.comp_apply]
  congr 1
  rw [AdjoinRoot.mk_eq_mk]
  have := Polynomial.modByMonic_eq_sub_mul_div G (q := C.toPoly)
  rw [this]
  exact ⟨-(G /ₘ C.toPoly), by ring⟩

lemma inRK_modVec (G : K[X][X]) : Risch.G5.K.InRK C (toFFB C G) (modVec C G) := by
  have h := toFFB_mod C G
  rw [← h, ← bivOfVec_modVec C G]
  exact (toFFK_bivOfVec C _ (modVec C G) rfl).symm ▸ rfl

lemma toFFB_mem_OC (G : K[X][X]) : toFFB C G ∈ (algebraMap (OC C) (FF C)).range := by
  have hmem : toFFB C G ∈ OC C := by
    rw [inRK_modVec C G]
    refine Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ (isIntegral_yF C) _)
    rw [← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  exact ⟨⟨_, hmem⟩, rfl⟩

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

/-- B1 for `G ∈ K[x][y]`: the order of `G(X, Y)` along a parametrization is `−log v(G)`. -/
theorem order_εK_of_val (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (v : HeightOneSpectrum (OC C)) (ξ η : ℂ_[p]) (hP : OverPlC σ C v ξ η) (Xs Ys : PowerSeries ℂ_[p])
    (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys) (G : K[X][X]) (hGint : ∀ k j, ‖σ ((modVec C G k).coeff j)‖ ≤ 1)
    (m : ℕ) (hm : v.valuation (FF C) (toFFB C G) = WithZero.exp (-(m : ℤ))) :
    (εK σ Xs Ys G).order = m := by
  have hF : εK σ Xs Ys C.toPoly = 0 := by
    have := hpar.2.2.1; rwa [evalSer_bivσ σ Xs Ys C.toPoly hint] at this
  have ho := (b1_main σ C hint hsmCp v ξ η hP Xs Ys hpar _ (modVec C G) (inRK_modVec C G) hGint m).2 hm
  rw [evalSer_bivσ σ Xs Ys _ (int_bivOfVec σ _ hGint), bivOfVec_modVec,
    Polynomial.modByMonic_eq_sub_mul_div G (q := C.toPoly), map_sub, map_mul, hF, zero_mul, sub_zero] at ho
  exact ho

/-- **H1 at a place.** `v(E·F_x) ≤ v(F_y)`. -/
theorem val_EFx_le (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (E R : K[X]) (P Q : K[X][X]) (hPQ : C.toPoly * P + derivative C.toPoly * Q = Polynomial.C R)
    (hR0 : R ≠ 0) (hRE : ∀ V : K[X], Prime V → V ∣ R → V ∣ E) (hE : IsCoprime E (derivative E))
    (h1int : ∀ k j, ‖σ ((modVec C (Polynomial.C E * dXL C.toPoly) k).coeff j)‖ ≤ 1)
    (h2int : ∀ k j, ‖σ ((modVec C (derivative C.toPoly) k).coeff j)‖ ≤ 1)
    (hFy : toFFB C (derivative C.toPoly) ≠ 0) (v : HeightOneSpectrum (OC C)) :
    v.valuation (FF C) (toFFB C (Polynomial.C E * dXL C.toPoly)) ≤
      v.valuation (FF C) (toFFB C (derivative C.toPoly)) := by
  classical
  by_cases h0 : toFFB C (Polynomial.C E * dXL C.toPoly) = 0
  · rw [h0, map_zero]; exact zero_le
  obtain ⟨g1, hg1⟩ := toFFB_mem_OC C (Polynomial.C E * dXL C.toPoly)
  obtain ⟨g2, hg2⟩ := toFFB_mem_OC C (derivative C.toPoly)
  obtain ⟨m1, hm1⟩ := exists_val_eq C v g1 (fun h => h0 (by rw [← hg1, h, map_zero]))
  obtain ⟨m2, hm2⟩ := exists_val_eq C v g2 (fun h => hFy (by rw [← hg2, h, map_zero]))
  rw [hg1] at hm1
  rw [hg2] at hm2
  obtain ⟨hcard, -⟩ := ncard_overPlC C σ v hsm
  have hne : {q : ℂ_[p] × ℂ_[p] | OverPlC σ C v q.1 q.2}.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [hcard]; exact (finrank_pos_kappa C v).ne'
  obtain ⟨⟨ξ, η⟩, hP⟩ := hne
  have hFpt : evalPt (bivσ σ C.toPoly) ξ η = 0 := by
    rw [evalPt_eq_evalAt, bivσ_map σ C.toPoly hint]; exact hP.1
  obtain ⟨Xs, Ys, hpar⟩ := exists_parAt _ hsmCp ξ η hFpt
  have ho1 := order_εK_of_val C σ hint hsmCp v ξ η hP Xs Ys hpar _ h1int m1 hm1
  have ho2 := order_εK_of_val C σ hint hsmCp v ξ η hP Xs Ys hpar _ h2int m2 hm2
  have hle := order_Fy_le C σ hint hsmCp ξ η Xs Ys hpar E R P Q hPQ hR0 hRE hE m1 m2 ho1 ho2
  rw [hm1, hm2]
  exact WithZero.exp_le_exp.2 (by omega)

end Global

section Q

lemma sum_monomial_modVec (C : Curve) [Fact (Irreducible C.toPolyK)] (G : ℚ[X][X]) :
    ∑ j : Fin C.n, Polynomial.C (modVec C G j) * X ^ (j : ℕ) = G %ₘ C.toPoly := by
  rw [← bivOfVec_modVec C G, bivOfVec]
  exact Finset.sum_congr rfl fun j _ => C_mul_X_pow_eq_monomial

/-- **H1 (Trager Lemma [1] for class P).** For `F·P + F_y·Q = R(x) ≠ 0` and `E` squarefree divisible by every
prime factor of `R`, the
derivative matrix exists: `E·(yⁱ)′ = Σⱼ Mᵢⱼ yʲ` (`MatId`). -/
theorem exists_matId (C : Curve) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (E R : ℚ[X]) (P Q : ℚ[X][X]) (hPQ : C.toPoly * P + derivative C.toPoly * Q = Polynomial.C R)
    (hR0 : R ≠ 0) (hRE : ∀ V : ℚ[X], Prime V → V ∣ R → V ∣ E) (hE : IsCoprime E (derivative E)) :
    ∃ M : Fin C.n → Fin C.n → ℚ[X], MatId C E M := by
  classical
  have hFm : C.toPoly.Monic := Risch.GC.K.toPoly_monic C
  have hn1 : 1 ≤ C.n := n_pos C
  have hdeg : C.toPoly.natDegree = C.n := Risch.G5.K.natDegree_toPolyK C
  -- `F_y ≠ 0` in `FF C`
  have hFy : toFFB C (derivative C.toPoly) ≠ 0 := by
    intro h0
    have hmk : AdjoinRoot.mk C.toPoly (derivative C.toPoly) = 0 :=
      toFFK_injective C (by rw [map_zero]; exact h0)
    rw [AdjoinRoot.mk_eq_zero] at hmk
    have hd0 : derivative C.toPoly ≠ 0 := by
      intro hd
      have := Polynomial.derivative_eq_zero.1 hd
      omega
    have := Polynomial.natDegree_le_of_dvd hmk hd0
    have h2 : (derivative C.toPoly).natDegree < C.toPoly.natDegree :=
      natDegree_derivative_lt (by omega)
    omega
  -- a prime past every denominator
  obtain ⟨a, z, hz, haz⟩ := Ideal.mem_span_insert.1
    (one_mem_affine C.toPoly hFm C.n hdeg hn1 hsm.1)
  obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hz
  have habc : a * C.toPoly + b * dXL C.toPoly + c * derivative C.toPoly = 1 := by rw [haz, ← hbc]; ring
  let vs : Finset ℚ := coeffs2 C.toPoly ∪
    (Finset.univ.biUnion fun k => (modVec C (Polynomial.C E * dXL C.toPoly) k).support.image
      (modVec C (Polynomial.C E * dXL C.toPoly) k).coeff) ∪
    (Finset.univ.biUnion fun k => (modVec C (derivative C.toPoly) k).support.image
      (modVec C (derivative C.toPoly) k).coeff)
  obtain ⟨p, hp, hpS⟩ := exists_prime_avoid vs
  have : Fact p.Prime := ⟨hp⟩
  set σ : ℚ →+* ℚ_[p] := algebraMap ℚ ℚ_[p]
  have hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => norm_le_one_of_avoid <| by
    rcases coeffs2_mem C.toPoly i j with h | h
    · exact Or.inl h
    · exact Or.inr (hpS _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have h1int : ∀ k j, ‖σ ((modVec C (Polynomial.C E * dXL C.toPoly) k).coeff j)‖ ≤ 1 := fun k j =>
    norm_le_one_of_avoid <| by
      by_cases h : (modVec C (Polynomial.C E * dXL C.toPoly) k).coeff j = 0
      · exact Or.inl h
      · exact Or.inr (hpS _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨j, mem_support_iff.2 h, rfl⟩⟩))))
  have h2int : ∀ k j, ‖σ ((modVec C (derivative C.toPoly) k).coeff j)‖ ≤ 1 := fun k j =>
    norm_le_one_of_avoid <| by
      by_cases h : (modVec C (derivative C.toPoly) k).coeff j = 0
      · exact Or.inl h
      · exact Or.inr (hpS _ (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨j, mem_support_iff.2 h, rfl⟩⟩)))
  have hsmCp := smoothCp_of_cert σ _ a b c habc hint
  -- `w = E·F_x/F_y ∈ OC`
  set w := toFFB C (Polynomial.C E * dXL C.toPoly) / toFFB C (derivative C.toPoly)
  have hw : w ∈ (algebraMap (Risch.GC.K.OC C) (FF C)).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) _ fun v => ?_
    rw [map_div₀]
    have hv0 : v.valuation (FF C) (toFFB C (derivative C.toPoly)) ≠ 0 := (_root_.map_ne_zero _).2 hFy
    exact (div_le_one₀ (zero_lt_iff.2 hv0)).2
      (val_EFx_le C σ hsm hint hsmCp E R P Q hPQ hR0 hRE hE h1int h2int hFy v)
  obtain ⟨w', hw'⟩ := hw
  obtain ⟨cw, hcw⟩ := normal_main C hsm w'
  change Risch.G5.K.InRK C (algebraMap (Risch.GC.K.OC C) (FF C) w') cw at hcw
  rw [hw'] at hcw
  have hwc : toFFB C (bivOfVec cw) = w := toFFK_bivOfVec C w cw hcw
  -- the matrix
  let G : Fin C.n → ℚ[X][X] := fun i =>
    Polynomial.C (-((i : ℕ) : ℚ[X])) * X ^ ((i : ℕ) - 1) * bivOfVec cw
  refine ⟨fun i j => modVec C (G i) j, fun i => ?_⟩
  rw [sum_monomial_modVec, ← AdjoinRoot.mk_eq_zero]
  apply toFFK_injective C
  rw [map_zero]
  change toFFB C _ = 0
  have hEw : w * toFFB C (derivative C.toPoly) = toFFB C (Polynomial.C E * dXL C.toPoly) := by
    simp only [w]; field_simp
  simp only [map_sub, map_mul, map_neg, toFFB_mod, G, map_pow, hwc]
  rw [map_mul] at hEw
  linear_combination (toFFB C (Polynomial.C ((i : ℕ) : ℚ[X]))) * toFFB C X ^ ((i : ℕ) - 1) * hEw

end Q

end Risch.AlgC.M4.P3
