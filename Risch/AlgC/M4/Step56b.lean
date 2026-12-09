import Risch.AlgC.M4.Step56a

/-!
# ADR 0062 PK′, steps 5–6 (part b): the zeros of `ψ′` in A's disc are those of `Wᴺ`, at most

With `u = u_x` (`normCoord E x`), `u(x) ∈ 𝔭_v^{E(v)}` at every finite place, so along a parametrization at a point
over `v` the order of `u(x)` is at least `E(v)`. With Lemma 6′'s point identity at the points `(x_A + t₀, Y(t₀))`
of A's branch: `ord_{t₀}(ψ along Y) = N·E(v_P) ≤ N·ord_{t₀} u(x_A + t)`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- A polynomial in `x` as a coordinate vector. -/
noncomputable def bConst (u : K[X]) : Fin C.n → K[X] := fun k => if (k : ℕ) = 0 then u else 0

omit [DecidableEq K] [CharZero K] in
theorem inRK_bConst (hn : 1 ≤ C.n) (u : K[X]) :
    Risch.G5.K.InRK C (algebraMap K[X] (FF C) u) (bConst C u) := by
  rw [Risch.G5.K.InRK, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp only [bConst, ↓reduceIte, pow_zero, mul_one]
    rw [← IsScalarTower.algebraMap_apply]
  · intro k _ hk
    have h0 : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [bConst, h0]
  · simp

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem bivOfVec_bConst (hn : 1 ≤ C.n) (u : K[X]) : bivOfVec (bConst C u) = Polynomial.C u := by
  rw [bivOfVec, Finset.sum_eq_single (⟨0, by omega⟩ : Fin C.n)]
  · simp [bConst]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [bConst, this]
  · simp

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem int_bConst {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (u : K[X]) (hu : ∀ j, ‖σ (u.coeff j)‖ ≤ 1) :
    ∀ k j, ‖σ ((bConst C u k).coeff j)‖ ≤ 1 := by
  intro k j
  simp only [bConst]
  split_ifs
  · exact hu j
  · simp

omit [DecidableEq K] [CharZero K] in
theorem algebraMap_eq_aeval (q : K[X]) :
    algebraMap K[X] (OC C) q = Polynomial.aeval (xOC C) q := by
  rw [xOC, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]

theorem charpolyAt_mem (v : HeightOneSpectrum (OC C)) :
    algebraMap K[X] (OC C) (charpolyAt C v (xOC C)) ∈ v.asIdeal := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := kappa_finite C v
  have hk : Module.finrank K (OC C ⧸ v.asIdeal) /
      (minpoly K (Ideal.Quotient.mk v.asIdeal (xOC C))).natDegree ≠ 0 := by
    intro h0
    have := natDegree_charpolyAt C v (xOC C)
    rw [charpolyAt, h0, pow_zero, natDegree_one] at this
    exact (Module.finrank_pos (R := K) (M := OC C ⧸ v.asIdeal)).ne' this.symm
  rw [← Ideal.Quotient.eq_zero_iff_mem, algebraMap_eq_aeval, ← Ideal.Quotient.mkₐ_eq_mk K,
    ← Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, charpolyAt, map_pow,
    minpoly.aeval, zero_pow hk]

theorem normCoord_mem (E : Divisor C) (v : HeightOneSpectrum (OC C)) :
    algebraMap K[X] (OC C) (normCoord C E (xOC C)) ∈ v.asIdeal ^ (E (.inl v)).toNat := by
  classical
  by_cases hv : v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn
  · rw [normCoord, ← Finset.mul_prod_erase _ _ hv, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (charpolyAt_mem C v) _)
  · have : E (.inl v) = 0 := by
      by_contra h; exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
    rw [this]; simp

theorem val_normCoord_le (E : Divisor C) (v : HeightOneSpectrum (OC C)) :
    Place.val C (.inl v) (algebraMap K[X] (FF C) (normCoord C E (xOC C))) ≤
      WithZero.exp (-((E (.inl v)).toNat : ℤ)) := by
  change v.valuation (FF C) _ ≤ _
  rw [IsScalarTower.algebraMap_apply K[X] (OC C) (FF C), HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_le_pow_iff_mem]
  exact normCoord_mem C E v

section Point

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])
  (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))

/-- Along a parametrization at a point over `v`, `u_x(x)` has order at least `E(v)`. -/
theorem order_normCoord_ge (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (hn : 1 ≤ C.n) (E : Divisor C) (hu : ∀ j, ‖σ ((normCoord C E (xOC C)).coeff j)‖ ≤ 1)
    (v : HeightOneSpectrum (OC C)) (ξ η : ℂ_[p]) (hv : OverPlC σ C v ξ η)
    (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys) :
    (((E (.inl v)).toNat : ℕ) : ℕ∞) ≤
      (evalSer (bivσ σ (bivOfVec (bConst C (normCoord C E (xOC C))))) Xs Ys).order := by
  set u := normCoord C E (xOC C)
  have hu0 : algebraMap K[X] (OC C) u ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap K[X] (FF C)) := by
      rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) (FF C)]
      exact (algebraMap (RatFunc K) (FF C)).injective.comp (IsFractionRing.injective K[X] (RatFunc K))
    have : algebraMap K[X] (FF C) u = 0 := by
      rw [IsScalarTower.algebraMap_apply K[X] (OC C) (FF C), h0, map_zero]
    exact (normCoord_monic C E _).ne_zero (hinj (by rw [this, map_zero]))
  obtain ⟨m, hm⟩ := exists_val_eq C v _ hu0
  rw [← IsScalarTower.algebraMap_apply] at hm
  have ho := (b1_main σ C hint hsmCp v ξ η hv Xs Ys hpar _ (bConst C u) (inRK_bConst C hn u)
    (int_bConst C σ u hu) m).2 hm
  rw [ho]
  have hle := val_normCoord_le C E v
  change v.valuation (FF C) _ ≤ _ at hle
  rw [hm, WithZero.exp_le_exp, neg_le_neg_iff] at hle
  exact_mod_cast hle

include hsm in
open Classical in
/-- A sum over the places, at most one of which a point lies over. -/
theorem sum_over_le (ξ η : ℂ_[p]) (h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0)
    (S : Finset (HeightOneSpectrum (OC C))) (f : HeightOneSpectrum (OC C) → ℕ∞) (m : ℕ∞)
    (hf : ∀ v, OverPlC σ C v ξ η → f v ≤ m) :
    ∑ v ∈ S, f v * (if OverPlC σ C v ξ η then 1 else 0) ≤ m := by
  classical
  by_cases hex : ∃ v ∈ S, OverPlC σ C v ξ η
  · obtain ⟨v, hvS, hv⟩ := hex
    rw [Finset.sum_eq_single v]
    · simp only [hv, ↓reduceIte, mul_one]; exact hf v hv
    · intro w _ hw
      simp only [show ¬ OverPlC σ C w ξ η from fun hw' => hw (over_unique C σ hsm ξ η h0 w v hw' hv),
        ↓reduceIte, mul_zero]
    · intro h; exact absurd hvS h
  · push Not at hex
    rw [Finset.sum_eq_zero fun v hv => by simp only [hex v hv, ↓reduceIte, mul_zero]]
    exact bot_le

end Point

end Risch.AlgC.M4
