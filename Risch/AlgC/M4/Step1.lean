import Risch.AlgC.M4.InfDeg

/-!
# ADR 0062 PK′, step 1: `ψ ∈ R`, its degree, and its scaling (§2.3)

`ψ' := (x − x_A)^{Nd}·a` has no affine pole (`a`'s pole is `Nd·A`, and `x − x_A` vanishes at `A`), so it lies in
`OC C` (Dedekind: an element with `v ≤ 1` at every height-one prime is integral) and is `Σ b'_k yᵏ` (Lemma 1). At
infinity `v(x − x_A) = exp 1` (Lemma 2's part 3) and `a` is a unit (`E` is affine), so `v_w(ψ') = exp(Nd)` and
Lemma 2 gives `cdeg = Nd`. Scaling by the inverse of a coefficient of largest `σ`-norm makes every coefficient
`p`-integral and one of them `1`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

omit [DecidableEq K] [CharZero K] in
theorem xsub_eq (xA : K) : xF C - algebraMap K (FF C) xA =
    algebraMap (Risch.GC.K.OC C) (FF C) (algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA)) := by
  rw [← IsScalarTower.algebraMap_apply, map_sub, xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C),
    RatFunc.algebraMap_X, IsScalarTower.algebraMap_apply K K[X] (FF C), Polynomial.algebraMap_eq]

omit [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem divisor_apply_A (N d : ℕ) (E : Divisor C) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ((N • (E - d • Finsupp.single (Sum.inl vA) 1) : Divisor C) (Sum.inl vA)) = N * (E (Sum.inl vA) - d) := by
  simp [Finsupp.smul_apply, Finsupp.sub_apply]

omit [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem divisor_apply_ne (N d : ℕ) (E : Divisor C) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (q : Place C)
    (hq : q ≠ Sum.inl vA) : ((N • (E - d • Finsupp.single (Sum.inl vA) 1) : Divisor C) q) = N * E q := by
  simp [Finsupp.smul_apply, Finsupp.sub_apply, Ne.symm hq]

/-- `ψ'` has no affine pole. -/
theorem psi_mem_OC (xA yA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (d N : ℕ) (a : FF C)
    (ha : PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) :
    (xF C - algebraMap K (FF C) xA) ^ (N * d) * a ∈ (algebraMap (Risch.GC.K.OC C) (FF C)).range := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) _ fun v => ?_
  have hval := ha.2 (Sum.inl v)
  change v.valuation (FF C) a = _ at hval
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub] at hval
  rw [map_mul, map_pow, hval, xsub_eq, HeightOneSpectrum.valuation_of_algebraMap]
  have hE : 0 ≤ E (Sum.inl v) := hE0 _
  by_cases hv : v = vA
  · subst hv
    rw [divisor_apply_A]
    have h1 : v.intValuation (algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA)) ≤ WithZero.exp (-1) := by
      have := (v.intValuation_le_pow_iff_mem _ 1).2 (by rw [pow_one]; exact hvA.1)
      simpa using this
    calc v.intValuation _ ^ (N * d) * WithZero.exp (-(↑N * (E (Sum.inl v) - ↑d)))
        ≤ WithZero.exp (-1) ^ (N * d) * WithZero.exp (-(↑N * (E (Sum.inl v) - ↑d))) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le h1 _) _
      _ = WithZero.exp (-(↑N * E (Sum.inl v))) := by
          rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; ring
      _ ≤ 1 := by
          rw [← WithZero.exp_zero, WithZero.exp_le_exp]
          have : (0 : ℤ) ≤ N * E (Sum.inl v) := mul_nonneg (by positivity) hE
          linarith
  · rw [divisor_apply_ne _ _ _ _ _ _ (fun h => hv (Sum.inl_injective h))]
    calc v.intValuation _ ^ (N * d) * WithZero.exp (-(↑N * E (Sum.inl v)))
        ≤ 1 ^ (N * d) * 1 := by
          refine mul_le_mul' (pow_le_pow_left₀ zero_le (v.intValuation_le_one _) _) ?_
          rw [← WithZero.exp_zero, WithZero.exp_le_exp]
          have : (0 : ℤ) ≤ N * E (Sum.inl v) := mul_nonneg (by positivity) hE
          linarith
      _ = 1 := by rw [one_pow, one_mul]

/-- `v_w(ψ') = exp(Nd)` at every infinite place. -/
theorem psi_val_inf (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable) (xA : K)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (E : Divisor C) (hEaff : ∀ w, E (Sum.inr w) = 0) (d N : ℕ)
    (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) (w : InfPlace C) :
    Place.val C (Sum.inr w) ((xF C - algebraMap K (FF C) xA) ^ (N * d) * a) = WithZero.exp ((N * d : ℕ) : ℤ) := by
  have hval := ha.2 (Sum.inr w)
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub, divisor_apply_ne _ _ _ _ _ _ Sum.inr_ne_inl, hEaff, mul_zero,
    neg_zero] at hval
  have hx : Place.val C (Sum.inr w) (xF C - algebraMap K (FF C) xA) = WithZero.exp 1 := by
    rw [← Risch.G5.K.vInf_applyK, xsub_eq, ← IsScalarTower.algebraMap_apply,
      Risch.G5.K.vInf_polyK C w _ (X_sub_C_ne_zero xA), natDegree_X_sub_C, pow_one, Risch.G5.K.vInf_applyK,
      val_xF_inf C hC hsq w]
  rw [← Risch.G5.K.vInf_applyK, map_mul, map_pow, Risch.G5.K.vInf_applyK, Risch.G5.K.vInf_applyK, hx, hval,
    WithZero.exp_zero, mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]

/-- **Step 1.** -/
theorem step1_main (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (xA yA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (Sum.inr w) = 0) (d N : ℕ) (a : FF C)
    (ha : PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) :
    ∃ (c₀ : K) (b : Fin C.n → K[X]), c₀ ≠ 0 ∧
      Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b ∧
      (∀ k : Fin C.n, b k ≠ 0 → (b k).natDegree + k ≤ N * d) ∧ (∀ k i, R.isInt ((b k).coeff i) = true) ∧
      ∃ k i, R.res ((b k).coeff i) ≠ 0 := by
  classical
  set ψ := (xF C - algebraMap K (FF C) xA) ^ (N * d) * a
  obtain ⟨z, hz⟩ := psi_mem_OC C xA yA vA hvA E hE0 d N a ha
  obtain ⟨b', hb'⟩ := normal_main C hsm z
  change Risch.G5.K.InRK C (algebraMap (Risch.GC.K.OC C) (FF C) z) b' at hb'
  rw [hz] at hb'
  change Risch.G5.K.InRK C ψ b' at hb'
  have hx0 : xF C - algebraMap K (FF C) xA ≠ 0 := by
    rw [xsub_eq, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    refine (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF C)).injective).2 ?_
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (X_sub_C_ne_zero xA)
  have hψ0 : ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) ha.1
  -- `cdeg b' = Nd`
  have hcdeg : cdegB b' = N * d := by
    obtain ⟨w, hw⟩ := (lemma2_main C hC hsq ψ b' hb' hψ0).2
    rw [psi_val_inf C hC hsq xA vA E hEaff d N a ha w, WithZero.exp_inj] at hw
    exact_mod_cast hw.symm
  have hb'0 : ∃ k, b' k ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hψ0
    rw [show ψ = _ from hb']
    exact Finset.sum_eq_zero fun k _ => by rw [h k, map_zero, map_zero, zero_mul]
  -- a coefficient of largest norm
  set S := (Finset.univ : Finset (Fin C.n)).sigma fun k => (b' k).support
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hb'0
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hk
    exact ⟨⟨k, i⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨⟨k₀, i₀⟩, hmem, hmax⟩ := Finset.exists_max_image S (fun x => ‖σ ((b' x.1).coeff x.2)‖) hS
  set cm := (b' k₀).coeff i₀
  have hcm : cm ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
  have hσcm : 0 < ‖σ cm‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hcm)
  refine ⟨cm⁻¹, fun k => Polynomial.C cm⁻¹ * b' k, inv_ne_zero hcm, ?_, ?_, ?_, ⟨k₀, i₀, ?_⟩⟩
  · have hψe : (xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) cm⁻¹ * a) =
        algebraMap K (FF C) cm⁻¹ * ψ := by simp only [ψ]; ring
    unfold Risch.G5.K.InRK
    rw [hψe, show ψ = _ from hb', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, map_mul,
      IsScalarTower.algebraMap_apply K K[X] (FF C), Polynomial.algebraMap_eq, mul_assoc]
  · intro k hk
    have hk' : b' k ≠ 0 := fun h => hk (by simp [h])
    rw [natDegree_C_mul (inv_ne_zero hcm)]
    exact hcdeg ▸ le_cdegB b' k hk'
  · intro k i
    rw [hR.isInt_iff, coeff_C_mul, map_mul, norm_mul, map_inv₀, norm_inv]
    by_cases hc : (b' k).coeff i = 0
    · rw [hc, map_zero, norm_zero, mul_zero]; exact zero_le_one
    · have := hmax ⟨k, i⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_support_iff.2 hc⟩)
      rw [inv_mul_le_iff₀ hσcm, mul_one]; exact this
  · rw [coeff_C_mul, inv_mul_cancel₀ hcm]
    have h1 : ‖σ 1‖ ≤ 1 := by rw [map_one, norm_one]
    rw [← hR.res_eq 1 h1]
    have : (⟨σ 1, h1⟩ : ℤ_[R.p]) = 1 := Subtype.ext (by simp)
    rw [this]
    intro h0
    have h1' : (PadicInt.toZMod : ℤ_[R.p] →+* ZMod R.p) 1 = 1 := map_one _
    exact one_ne_zero (h1'.symm.trans h0)

end Risch.AlgC.M4
