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

end Risch.AlgC.M4
