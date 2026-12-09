import Risch.AlgC.M4.Step56b

/-!
# ADR 0062 PK′, step 5: `ψ′ = u·Wᴺ`

* `polyσ σ u ∈ ℤ_p[x]` (`u` through `σ`); `W(t) = u_x(x_A + t)` is distinguished of degree `d` (check (i));
* at every `t₀` of the open unit disc, `ord_{t₀}(ψ along A's branch) ≤ N·ord_{t₀} W` (point identity, Step56b);
* with the Weierstrass degree `N·d` of `ψ′`, `Wᴺ` is `ψ′`'s distinguished part (degrees and roots in `ℂ_p`), so
  `Wᴺ ∣ ψ′` in `ℤ_p⟦t⟧`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

/-- **`Wᴺ ∣ S`** when `S`'s Weierstrass degree is `N·deg W` and its zeros are among `Wᴺ`'s. -/
theorem dvd_of_orderAt_le (S : PowerSeries ℤ_[p]) (W : ℤ_[p][X])
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (N : ℕ)
    (hS : PowerSeries.map PadicInt.toZMod S ≠ 0)
    (hSo : (PowerSeries.map PadicInt.toZMod S).order = (N * W.natDegree : ℕ))
    (hle : ∀ t₀ : ℂ_[p], ‖t₀‖ < 1 → orderAt t₀ S ≤ N * orderAt t₀ (W : PowerSeries ℤ_[p])) :
    ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) ∣ S := by
  classical
  have hS' : PowerSeries.map (IsLocalRing.residue ℤ_[p]) S ≠ 0 := by
    intro h; apply hS
    have := order_map_eq S
    rw [h, PowerSeries.order_zero] at this
    exact PowerSeries.order_eq_top.1 this
  obtain ⟨D, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hS'
  have hDm := H.isDistinguishedAt.monic
  have hD0 : D ≠ 0 := hDm.ne_zero
  have hDdeg : D.natDegree = N * W.natDegree := by
    rw [H.natDegree_eq_toNat_order_map, ← order_map_eq, hSo]; rfl
  have hWNm : (W ^ N).Monic := hW.monic.pow N
  have hDj : (D.map jz).Monic := hDm.map _
  have hWj : ((W ^ N).map jz).Monic := hWNm.map _
  have hroots : (D.map jz).roots ≤ ((W ^ N).map jz).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots]
    by_cases ha : (D.map jz).IsRoot a
    · have hlt := norm_lt_one_of_root D H.isDistinguishedAt a ha
      have h1 : orderAt a S = (D.map jz).rootMultiplicity a := by
        rw [H.eq_mul, orderAt_mul _ hlt, orderAt_coe _ _ hD0, orderAt_unit _ hlt _ H.isUnit, add_zero]
      have h2 := hle a hlt
      rw [h1, orderAt_coe _ _ hW.monic.ne_zero] at h2
      rw [Polynomial.map_pow, roots_pow, Multiset.count_nsmul, count_roots]
      exact_mod_cast h2
    · rw [rootMultiplicity_eq_zero ha]; exact Nat.zero_le _
  have hdvd : D.map jz ∣ (W ^ N).map jz :=
    (IsAlgClosed.dvd_iff_roots_le_roots hDj.ne_zero hWj.ne_zero).2 hroots
  have heq : (W ^ N).map jz = D.map jz := by
    refine eq_of_monic_of_dvd_of_natDegree_le hDj hWj hdvd ?_
    rw [natDegree_map_eq_of_injective jz_injective', natDegree_map_eq_of_injective jz_injective', hDdeg,
      hW.monic.natDegree_pow]
  have : W ^ N = D := Polynomial.map_injective _ jz_injective' heq
  rw [this, H.eq_mul]
  exact dvd_mul_right _ _

/-- `u ∈ K[x]` through `σ`, into `ℤ_p[x]`. -/
noncomputable def polyσ {K : Type} [Field K] (σ : K →+* ℚ_[p]) (u : K[X]) : ℤ_[p][X] :=
  ∑ j ∈ u.support, monomial j (toZp (σ (u.coeff j)))

theorem coeff_polyσ {K : Type} [Field K] (σ : K →+* ℚ_[p]) (u : K[X]) (j : ℕ) :
    (polyσ σ u).coeff j = toZp (σ (u.coeff j)) := by
  classical
  simp only [polyσ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs with h
  · rw [h, map_zero]; exact PadicInt.ext (by rw [toZp_coe _ (by simp)]; simp)
  · rfl

theorem bivσ_C {K : Type} [Field K] (σ : K →+* ℚ_[p]) (u : K[X]) :
    bivσ σ (Polynomial.C u) = Polynomial.C (polyσ σ u) := by
  classical
  ext i j
  rw [coeff_bivσ, coeff_C, coeff_C]
  split_ifs with hi
  · rw [coeff_polyσ]
  · have hz : toZp (0 : ℚ_[p]) = (0 : ℤ_[p]) := PadicInt.ext (by rw [toZp_coe _ (by simp)]; simp)
    simp only [Polynomial.coeff_zero, map_zero, hz]

theorem sheetZ_C (x₀ : ℤ_[p]) (Y : PowerSeries ℤ_[p]) (q : ℤ_[p][X]) :
    sheetZ x₀ Y (Polynomial.C q) = ((q.comp (X + Polynomial.C x₀) : ℤ_[p][X]) : PowerSeries ℤ_[p]) := by
  simp [sheetZ_apply, shiftT]

section Point

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
  (σ : K →+* ℚ_[p])

theorem cc_recentre_zero (f : PowerSeries ℤ_[p]) :
    PowerSeries.constantCoeff (recentre 0 f) = jz (PowerSeries.constantCoeff f) := by
  have := norm_cc_recentre_sub_le (0 : ℂ_[p]) (by simp) f
  rw [norm_zero, norm_le_zero_iff, sub_eq_zero] at this
  exact this

open Classical in
/-- **The point identity along A's branch.** `ord_{t₀}(ψ along Y) = N·E(v)` at the point over `t₀`. -/
theorem orderAt_eq (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsmCp : SmoothCp (bivσ σ C.toPoly)) (hn : 2 ≤ C.n)
    (xA yA : K) (hxA : ‖σ xA‖ ≤ 1) (hyA : ‖σ yA‖ ≤ 1) (vA : HeightOneSpectrum (OC C))
    (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (d N : ℕ) (a : FF C)
    (ha : PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) (c₀ : K) (hc₀ : c₀ ≠ 0)
    (b : Fin C.n → K[X])
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hbint : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1)
    (Y : PowerSeries ℤ_[p]) (hY : sheetZ (toZp (σ xA)) Y (bivσ σ C.toPoly) = 0)
    (hY0 : PowerSeries.constantCoeff Y = toZp (σ yA)) (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) :
    orderAt t₀ (sheetZ (toZp (σ xA)) Y (bivσ σ (bivOfVec b))) = (N : ℕ∞) * ∑ v ∈ E.support.preimage Sum.inl
      Sum.inl_injective.injOn, (((E (.inl v)).toNat : ℕ) : ℕ∞) *
        (if OverPlC σ C v (jz (toZp (σ xA)) + t₀) (PowerSeries.constantCoeff (recentreHom t₀ ht Y)) then 1 else 0) := by
  set x₀ := toZp (σ xA)
  have hx₀ : jz x₀ = embC σ xA := jz_toZp σ xA hxA
  set Xs : PowerSeries ℂ_[p] := PowerSeries.C (jz x₀ + t₀) + PowerSeries.X
  set Ys := recentreHom t₀ ht Y
  set ξ := jz x₀ + t₀
  set η := PowerSeries.constantCoeff Ys
  have hpar := parAt_sheetZ _ t₀ ht x₀ Y hY
  rw [orderAt_sheetZ t₀ ht]
  have hpi := point_identity C σ hint hsm hsmCp (by omega) xA yA hxA vA hvA E hE0 d N a ha c₀ hc₀ b hb hbint
    ξ η Xs Ys hpar
  have hF : eval₂ (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys C.toPoly = 0 := by
    have := hpar.2.2.1; rw [evalSer_bivσ σ Xs Ys C.toPoly hint] at this; exact this
  have h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0 := by
    have := cc_εK σ ξ η Xs Ys hpar.1 hpar.2.1 C.toPoly
    change PowerSeries.constantCoeff (eval₂ _ Ys C.toPoly) = _ at this
    rw [hF, map_zero] at this; exact this.symm
  -- the order of `x − x_A`
  have hXs : evalSer (bivσ σ (bivOfVec (bXA C xA))) Xs Ys = PowerSeries.C t₀ + PowerSeries.X := by
    rw [bivσ_bXA C σ (by omega) xA hxA, evalSer]
    simp only [Polynomial.map_C, eval_C, coe_eval₂RingHom, eval₂_sub, eval₂_X, eval₂_C, RingHom.coe_comp,
      Function.comp_apply, Xs, map_add]
    ring
  have hord : (evalSer (bivσ σ (bivOfVec b)) Xs Ys).order = (N : ℕ∞) * ∑ v ∈ E.support.preimage Sum.inl
      Sum.inl_injective.injOn, (((E (.inl v)).toNat : ℕ) : ℕ∞) * (if OverPlC σ C v ξ η then 1 else 0) := by
    rw [hXs] at hpi
    rcases eq_or_ne t₀ 0 with rfl | ht0
    · have hA : OverPlC σ C vA ξ η := by
        have hξ : ξ = embC σ xA := by simp [ξ, hx₀]
        have hη : η = embC σ yA := by
          simp only [η, Ys]
          change PowerSeries.constantCoeff (recentre 0 Y) = _
          rw [cc_recentre_zero, hY0, jz_toZp σ yA hyA]
        rw [hξ, hη]; exact overA C σ hsm hn xA yA vA hvA
      simp only [hA, ↓reduceIte, mul_one, map_zero, zero_add] at hpi
      rw [PowerSeries.order_X, mul_one] at hpi
      rw [add_comm (((N * d : ℕ) : ℕ∞))] at hpi
      exact WithTop.add_right_cancel (ENat.natCast_ne_top _) hpi
    · have hnA : ¬ OverPlC σ C vA ξ η := fun hov => by
        obtain ⟨h1, -⟩ := pt_of_overA C σ hn xA yA vA hvA ξ η hov
        apply ht0
        have : jz x₀ + t₀ = jz x₀ := by rw [← hx₀] at h1; exact h1
        simpa using this
      have hcc : (PowerSeries.C t₀ + PowerSeries.X : PowerSeries ℂ_[p]).order = 0 := by
        by_contra h
        have := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 h
        exact ht0 (by simpa using this)
      simp only [hnA, ↓reduceIte, mul_zero, add_zero, hcc, zero_add] at hpi
      exact hpi
  exact hord

open Classical in
/-- **The pointwise bound.** At every `t₀` of the open unit disc, `ord_{t₀}(ψ along Y) ≤ N·ord_{t₀}(u_x along Y)`. -/
theorem orderAt_le (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsmCp : SmoothCp (bivσ σ C.toPoly)) (hn : 2 ≤ C.n)
    (xA yA : K) (hxA : ‖σ xA‖ ≤ 1) (hyA : ‖σ yA‖ ≤ 1) (vA : HeightOneSpectrum (OC C))
    (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (d N : ℕ) (a : FF C)
    (ha : PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) (c₀ : K) (hc₀ : c₀ ≠ 0)
    (b : Fin C.n → K[X])
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hbint : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (hu : ∀ j, ‖σ ((normCoord C E (xOC C)).coeff j)‖ ≤ 1)
    (Y : PowerSeries ℤ_[p]) (hY : sheetZ (toZp (σ xA)) Y (bivσ σ C.toPoly) = 0)
    (hY0 : PowerSeries.constantCoeff Y = toZp (σ yA)) (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) :
    orderAt t₀ (sheetZ (toZp (σ xA)) Y (bivσ σ (bivOfVec b))) ≤
      N * orderAt t₀ (sheetZ (toZp (σ xA)) Y (bivσ σ (bivOfVec (bConst C (normCoord C E (xOC C)))))) := by
  rw [orderAt_eq C σ hint hsm hsmCp hn xA yA hxA hyA vA hvA E hE0 d N a ha c₀ hc₀ b hb hbint Y hY hY0 t₀ ht]
  set Xs : PowerSeries ℂ_[p] := PowerSeries.C (jz (toZp (σ xA)) + t₀) + PowerSeries.X
  set Ys := recentreHom t₀ ht Y
  set ξ := jz (toZp (σ xA)) + t₀
  set η := PowerSeries.constantCoeff Ys
  have hpar := parAt_sheetZ _ t₀ ht (toZp (σ xA)) Y hY
  rw [orderAt_sheetZ t₀ ht]
  have hF : eval₂ (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys C.toPoly = 0 := by
    have := hpar.2.2.1; rw [evalSer_bivσ σ Xs Ys C.toPoly hint] at this; exact this
  have h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0 := by
    have := cc_εK σ ξ η Xs Ys hpar.1 hpar.2.1 C.toPoly
    change PowerSeries.constantCoeff (eval₂ _ Ys C.toPoly) = _ at this
    rw [hF, map_zero] at this; exact this.symm
  gcongr
  exact sum_over_le C σ hsm ξ η h0 _ _ _ fun v hv =>
    order_normCoord_ge C σ hint hsmCp (by omega) E hu v ξ η hv Xs Ys hpar

end Point

end Risch.AlgC.M4
