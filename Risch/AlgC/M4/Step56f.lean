import Risch.AlgC.M4.Step56e

/-!
# ADR 0062 PK′, step 6 (part f): Euler's formula and the degree bound for `Tr(ρ)`

`Z = h·(ψ/c − (x − x_A)^{Nd})ᵏ` (`h = xⁱyʲ`, `i + j ≤ n − 3`) is integral, so `Z = Σ β_m yᵐ`; by Lemma 3,
`Tr(r·Z/F_y) = r·β_{n−1}`, and by Lemma 2, `deg β_{n−1} ≤ kNd − 2`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- `F_y` in `FF C`. -/
noncomputable abbrev FyF : FF C := Polynomial.aeval (yF C) (derivative C.toPolyK)

/-- **Euler's formula, applied.** -/
theorem trace_euler (hlen : C.low.length = C.n) (hn : 1 ≤ C.n) (Z : FF C) (β : Fin C.n → K[X])
    (hZ : Risch.G5.K.InRK C Z β) (r : RatFunc K) :
    Algebra.trace (RatFunc K) (FF C) (algebraMap (RatFunc K) (FF C) r * Z / FyF C) =
      r * algebraMap K[X] (RatFunc K) (β ⟨C.n - 1, by omega⟩) := by
  rw [hZ, Finset.mul_sum, Finset.sum_div, map_sum]
  rw [Finset.sum_eq_single (⟨C.n - 1, by omega⟩ : Fin C.n)]
  · rw [show algebraMap (RatFunc K) (FF C) r * (algebraMap (RatFunc K) (FF C)
        (algebraMap K[X] (RatFunc K) (β ⟨C.n - 1, by omega⟩)) * yF C ^ (C.n - 1)) / FyF C =
        algebraMap (RatFunc K) (FF C) (r * algebraMap K[X] (RatFunc K) (β ⟨C.n - 1, by omega⟩)) *
          (yF C ^ (C.n - 1) / FyF C) by rw [map_mul]; ring]
    rw [← Algebra.smul_def, LinearMap.map_smul, lemma3_main C hlen _ (by omega), ite_eq_left rfl, smul_eq_mul,
      mul_one]
  · intro m _ hm
    have hm' : (m : ℕ) ≠ C.n - 1 := fun h => hm (Fin.ext h)
    rw [show algebraMap (RatFunc K) (FF C) r * (algebraMap (RatFunc K) (FF C)
        (algebraMap K[X] (RatFunc K) (β m)) * yF C ^ (m : ℕ)) / FyF C =
        algebraMap (RatFunc K) (FF C) (r * algebraMap K[X] (RatFunc K) (β m)) *
          (yF C ^ (m : ℕ) / FyF C) by rw [map_mul]; ring]
    rw [← Algebra.smul_def, LinearMap.map_smul, lemma3_main C hlen _ m.2]
    simp [hm']
  · simp

/-- Bounds at infinity. -/
theorem vInf_le_of_inRK (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable) (z : FF C)
    (b : Fin C.n → K[X]) (hz : Risch.G5.K.InRK C z b) (m : ℕ) (hm : ∀ k, b k ≠ 0 → (b k).natDegree + k ≤ m)
    (w : InfPlace C) : vInf C w z ≤ WithZero.exp (m : ℤ) := by
  rw [vInf_applyK]
  refine (val_z_le C hC hsq z b hz w).trans ?_
  rw [WithZero.exp_le_exp, Nat.cast_le]
  exact Finset.sup_le fun k hk => hm k (Finset.mem_filter.1 hk).2

omit [DecidableEq K] [CharZero K] in
theorem xF_eq : xF C = algebraMap K[X] (FF C) X := by
  rw [xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), RatFunc.algebraMap_X]

/-- **The degree bound** (Lemma 2): `Z = Σ β_m yᵐ` with `deg β_{n−1} + 2 ≤ kNd` (or `β_{n−1} = 0`). -/
theorem beta_deg (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (xA yA : K) (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d N : ℕ) (a : FF C)
    (ha : PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) (c₀ cK : K) (hc₀ : c₀ ≠ 0)
    (hcK : cK ≠ 0) (i j k : ℕ) (hij : i + j + 3 ≤ C.n) :
    ∃ β : Fin C.n → K[X], Risch.G5.K.InRK C (xF C ^ i * yF C ^ j *
        ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a) * algebraMap K (FF C) cK⁻¹ -
          (xF C - algebraMap K (FF C) xA) ^ (N * d)) ^ k) β ∧
      (β ⟨C.n - 1, by omega⟩ = 0 ∨ (β ⟨C.n - 1, by omega⟩).natDegree + 2 ≤ k * (N * d)) := by
  have hn : 3 ≤ C.n := hC.1
  set t := xF C - algebraMap K (FF C) xA
  set Z := xF C ^ i * yF C ^ j * (t ^ (N * d) * (algebraMap K (FF C) c₀ * a) * algebraMap K (FF C) cK⁻¹ -
    t ^ (N * d)) ^ k
  by_cases hZ0 : Z = 0
  · refine ⟨0, ?_, Or.inl rfl⟩
    rw [hZ0, Risch.G5.K.InRK]; simp
  -- `Z` is integral
  have hmem : Z ∈ integralClosure K[X] (FF C) := by
    obtain ⟨ψ0, hψ0⟩ := psi_mem_OC C xA yA vA hvA E hE0 d N a ha
    have hc : ∀ c : K, algebraMap K (FF C) c ∈ integralClosure K[X] (FF C) := fun c => by
      rw [IsScalarTower.algebraMap_apply K K[X] (FF C)]; exact Subalgebra.algebraMap_mem _ _
    have hx : xF C ∈ integralClosure K[X] (FF C) := by rw [xF_eq]; exact Subalgebra.algebraMap_mem _ _
    have hy : yF C ∈ integralClosure K[X] (FF C) := (yOC C).2
    have ht : t ∈ integralClosure K[X] (FF C) := Subalgebra.sub_mem _ hx (hc xA)
    have hψ : t ^ (N * d) * (algebraMap K (FF C) c₀ * a) =
        algebraMap K (FF C) c₀ * algebraMap (OC C) (FF C) ψ0 := by rw [hψ0]; ring
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx _) (Subalgebra.pow_mem _ hy _))
      (Subalgebra.pow_mem _ (Subalgebra.sub_mem _ ?_ (Subalgebra.pow_mem _ ht _)) _)
    rw [hψ]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hc c₀) ψ0.2) (hc _)
  obtain ⟨β, hβ⟩ := normal_main C hsm ⟨Z, hmem⟩
  change Risch.G5.K.InRK C Z β at hβ
  refine ⟨β, hβ, ?_⟩
  -- the bound at infinity
  have hbound : ∀ w, vInf C w Z ≤ WithZero.exp ((i + j + k * (N * d) : ℕ) : ℤ) := by
    intro w
    have hx : vInf C w (xF C) ≤ WithZero.exp ((1 : ℕ) : ℤ) := by
      refine vInf_le_of_inRK C hC hsq _ (bConst C X) ?_ 1 (fun k hk => ?_) w
      · rw [xF_eq]; exact inRK_bConst C (by omega) X
      · simp only [bConst] at hk ⊢
        split_ifs at hk ⊢ with h0
        · rw [natDegree_X, h0]
        · exact absurd rfl hk
    have hy : vInf C w (yF C) ≤ WithZero.exp ((1 : ℕ) : ℤ) := by
      have := inRK_bYA C (by omega) (0 : K)
      rw [map_zero, sub_zero] at this
      refine vInf_le_of_inRK C hC hsq _ _ this 1 (fun k hk => ?_) w
      simp only [bYA] at hk ⊢
      split_ifs at hk ⊢ with h0 h1
      · simp at hk
      · rw [natDegree_one, h1]
      · exact absurd rfl hk
    have ht : vInf C w t ≤ WithZero.exp ((1 : ℕ) : ℤ) := by
      refine vInf_le_of_inRK C hC hsq _ _ (inRK_bXA C (by omega) xA) 1 (fun k hk => ?_) w
      simp only [bXA] at hk ⊢
      split_ifs at hk ⊢ with h0
      · rw [natDegree_X_sub_C, h0]
      · exact absurd rfl hk
    have hψ : vInf C w (t ^ (N * d) * (algebraMap K (FF C) c₀ * a) * algebraMap K (FF C) cK⁻¹) =
        WithZero.exp ((N * d : ℕ) : ℤ) := by
      rw [show t ^ (N * d) * (algebraMap K (FF C) c₀ * a) * algebraMap K (FF C) cK⁻¹ =
        algebraMap K (FF C) c₀ * algebraMap K (FF C) cK⁻¹ * (t ^ (N * d) * a) by ring, map_mul, map_mul,
        vInf_constK C w _ hc₀, vInf_constK C w _ (inv_ne_zero hcK), one_mul, one_mul, vInf_applyK,
        psi_val_inf C hC hsq xA vA E hEaff d N a ha w]
    have htN : vInf C w (t ^ (N * d)) ≤ WithZero.exp ((N * d : ℕ) : ℤ) := by
      rw [map_pow]
      calc vInf C w t ^ (N * d) ≤ WithZero.exp ((1 : ℕ) : ℤ) ^ (N * d) := pow_le_pow_left₀ zero_le ht _
        _ = _ := by rw [← WithZero.exp_nsmul]; congr 1; simp
    have hdiff : vInf C w (t ^ (N * d) * (algebraMap K (FF C) c₀ * a) * algebraMap K (FF C) cK⁻¹ -
        t ^ (N * d)) ≤ WithZero.exp ((N * d : ℕ) : ℤ) :=
      (Valuation.map_sub _ _ _).trans (max_le hψ.le htN)
    simp only [Z, map_mul, map_pow]
    calc vInf C w (xF C) ^ i * vInf C w (yF C) ^ j * vInf C w (t ^ (N * d) * (algebraMap K (FF C) c₀ * a) *
          algebraMap K (FF C) cK⁻¹ - t ^ (N * d)) ^ k ≤
        WithZero.exp ((1 : ℕ) : ℤ) ^ i * WithZero.exp ((1 : ℕ) : ℤ) ^ j * WithZero.exp ((N * d : ℕ) : ℤ) ^ k := by
          gcongr
      _ = _ := by
          rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add,
            ← WithZero.exp_add]
          congr 1; push_cast; ring
  obtain ⟨w, hw⟩ := (lemma2_main C hC hsq Z β hβ hZ0).2
  have hcd : cdegB β ≤ i + j + k * (N * d) := by
    have := hbound w
    rw [vInf_applyK, hw, WithZero.exp_le_exp, Nat.cast_le] at this
    exact this
  by_cases hβ0 : β ⟨C.n - 1, by omega⟩ = 0
  · exact Or.inl hβ0
  · right
    have := le_cdegB β _ hβ0
    simp only at this
    omega

end Risch.AlgC.M4
