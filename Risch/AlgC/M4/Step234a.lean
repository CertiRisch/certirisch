import Risch.AlgC.M4.PointPlace
import Risch.AlgC.M4.Step1
import Risch.AlgC.M4.B2

/-!
# ADR 0062 PK′, steps 2–4: the identity at one point

`ψ = (x − x_A)^{Nd}·(c₀·a)`, `div a = N·E − Nd·A`. At a `ℂ_p`-point `P` with a parametrization:
`ord_P(Ψ) + Nd·[P over A] = Nd·ord_P(x − x_A) + N·Σ_{v ∈ supp E} E(v)·[P over v]` (in `ℕ∞`). Over a place `v` this is B1
and the valuations; over no place both orders vanish.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]


theorem val_const_fin (v : HeightOneSpectrum (OC C)) (k : K) (hk : k ≠ 0) :
    v.valuation (FF C) (algebraMap K (FF C) k) = 1 := by
  have h : ∀ r : K, v.valuation (FF C) (algebraMap K (FF C) r) ≤ 1 := fun r => by
    rw [IsScalarTower.algebraMap_apply K (OC C) (FF C)]
    exact v.valuation_le_one _
  refine le_antisymm (h k) ?_
  have h1 : v.valuation (FF C) (algebraMap K (FF C) k) * v.valuation (FF C) (algebraMap K (FF C) k⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hk, map_one, map_one]
  calc (1 : WithZero (Multiplicative ℤ)) = _ := h1.symm
    _ ≤ v.valuation (FF C) (algebraMap K (FF C) k) * 1 := mul_le_mul_right (h _) _
    _ = _ := mul_one _


/-- A nonzero integral element has value `exp(−m)`. -/
theorem exists_val_eq (v : HeightOneSpectrum (OC C)) (z : OC C) (hz : z ≠ 0) :
    ∃ m : ℕ, v.valuation (FF C) (algebraMap (OC C) (FF C) z) = WithZero.exp (-(m : ℤ)) := by
  have hle := v.valuation_le_one (K := FF C) z
  have hne : v.valuation (FF C) (algebraMap (OC C) (FF C) z) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact fun h => hz (IsFractionRing.injective (OC C) (FF C) (by rw [h, map_zero]))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.valuation (FF C) (algebraMap (OC C) (FF C) z) = WithZero.exp k :=
    ⟨_, (WithZero.exp_log hne).symm⟩
  rw [hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  refine ⟨(-k).toNat, ?_⟩
  rw [hk]; congr 1; omega

/-- `x − x_A` as a coordinate vector. -/
noncomputable def bXA (xA : K) : Fin C.n → K[X] := fun k => if (k : ℕ) = 0 then X - Polynomial.C xA else 0

omit [DecidableEq K] [CharZero K] in
theorem inRK_bXA (hn : 1 ≤ C.n) (xA : K) :
    Risch.G5.K.InRK C (xF C - algebraMap K (FF C) xA) (bXA C xA) := by
  rw [Risch.G5.K.InRK, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp only [bXA, ↓reduceIte, pow_zero, mul_one]
    rw [← IsScalarTower.algebraMap_apply, map_sub, xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C),
      RatFunc.algebraMap_X, IsScalarTower.algebraMap_apply K K[X] (FF C), Polynomial.algebraMap_eq]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [bXA, this]
  · intro h; exact absurd (Finset.mem_univ _) h

section Point

open Classical

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

omit [DecidableEq K] [Fact (Irreducible C.toPolyK)] in
theorem int_bXA (xA : K) (hxA : ‖σ xA‖ ≤ 1) : ∀ k j, ‖σ ((bXA C xA k).coeff j)‖ ≤ 1 := by
  intro k j
  simp only [bXA]
  split_ifs
  · rcases j with _ | _ | j <;> simp [coeff_X, coeff_C, hxA]
  · simp

/-- **The identity at one point.** -/
theorem point_identity (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsmCp : SmoothCp (bivσ σ C.toPoly)) (hn : 1 ≤ C.n)
    (xA yA : K) (hxA : ‖σ xA‖ ≤ 1) (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (d N : ℕ) (a : FF C)
    (ha : PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) (c₀ : K) (hc₀ : c₀ ≠ 0)
    (b : Fin C.n → K[X])
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hbint : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1)
    (ξ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys) :
    (evalSer (bivσ σ (bivOfVec b)) Xs Ys).order + ((N * d : ℕ) : ℕ∞) * (if OverPlC σ C vA ξ η then 1 else 0) =
      ((N * d : ℕ) : ℕ∞) * (evalSer (bivσ σ (bivOfVec (bXA C xA))) Xs Ys).order +
        (N : ℕ∞) * ∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
          (((E (.inl v)).toNat : ℕ) : ℕ∞) * (if OverPlC σ C v ξ η then 1 else 0) := by
  have hF : eval₂ (eval₂RingHom (PowerSeries.C.comp (embC σ)) Xs) Ys C.toPoly = 0 := by
    have := hpar.2.2.1; rw [evalSer_bivσ σ Xs Ys C.toPoly hint] at this; exact this
  have h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0 := by
    have := cc_εK σ ξ η Xs Ys hpar.1 hpar.2.1 C.toPoly
    change PowerSeries.constantCoeff (eval₂ _ Ys C.toPoly) = _ at this
    rw [hF, map_zero] at this; exact this.symm
  set zx := xF C - algebraMap K (FF C) xA
  set ψ := zx ^ (N * d) * (algebraMap K (FF C) c₀ * a)
  have hzx0 : zx ≠ 0 := by
    rw [show zx = _ from xsub_eq C xA, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    refine (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF C)).injective).2 ?_
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (X_sub_C_ne_zero xA)
  have hψ0 : ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hzx0)
    (mul_ne_zero ((_root_.map_ne_zero _).2 hc₀) ha.1)
  have hbX := inRK_bXA C hn xA
  have hbXint := int_bXA C σ xA hxA
  by_cases hex : ∃ v, OverPlC σ C v ξ η
  · obtain ⟨v, hv⟩ := hex
    have hiff : ∀ w, OverPlC σ C w ξ η ↔ w = v := fun w =>
      ⟨fun hw => over_unique C σ hsm ξ η h0 w v hw hv, fun hw => hw ▸ hv⟩
    simp only [hiff, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    -- the orders through B1
    obtain ⟨kX, hkX⟩ := exists_val_eq C v (algebraMap K[X] (OC C) (X - Polynomial.C xA))
      (fun h => hzx0 (by rw [show zx = _ from xsub_eq C xA, h, map_zero]))
    rw [← xsub_eq] at hkX
    have hoX := (b1_main σ C hint hsmCp v ξ η hv Xs Ys hpar zx (bXA C xA) hbX hbXint kX).2 hkX
    obtain ⟨ψ', hψ'⟩ := psi_mem_OC C xA yA vA hvA E hE0 d N a ha
    have hψO : ψ = algebraMap (OC C) (FF C) (algebraMap K (OC C) c₀ * ψ') := by
      rw [map_mul, hψ', ← IsScalarTower.algebraMap_apply]; simp only [ψ]; ring
    obtain ⟨mΨ, hmΨ⟩ := exists_val_eq C v (algebraMap K (OC C) c₀ * ψ')
      (fun h => hψ0 (by rw [hψO, h, map_zero]))
    rw [← hψO] at hmΨ
    have hoΨ := (b1_main σ C hint hsmCp v ξ η hv Xs Ys hpar ψ b hb hbint mΨ).2 hmΨ
    rw [hoΨ, hoX]
    -- the valuations
    have hval := ha.2 (Sum.inl v)
    change v.valuation (FF C) a = _ at hval
    rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub] at hval
    have hψval : v.valuation (FF C) ψ = WithZero.exp (-((N * d : ℕ) * (kX : ℤ))) * v.valuation (FF C) a := by
      simp only [ψ, map_mul, map_pow, val_const_fin C v c₀ hc₀, one_mul]
      rw [show v.valuation (FF C) zx = WithZero.exp (-(kX : ℤ)) from hkX, ← WithZero.exp_nsmul]
      congr 2; simp
    rw [hmΨ, hval] at hψval
    rw [← WithZero.exp_add, WithZero.exp_inj] at hψval
    have hEv : (0 : ℤ) ≤ E (Sum.inl v) := hE0 _
    have hsupp : (if v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn then
        (((E (Sum.inl v)).toNat : ℕ) : ℕ∞) else 0) = (((E (Sum.inl v)).toNat : ℕ) : ℕ∞) := by
      split_ifs with hs
      · rfl
      · have h0E : E (Sum.inl v) = 0 := by
          by_contra h; exact hs (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
        rw [h0E]; rfl
    rw [hsupp]
    rcases eq_or_ne v vA with rfl | hvA'
    · rw [divisor_apply_A] at hψval
      simp only [↓reduceIte]
      have : ((mΨ : ℕ) : ℤ) + (N * d : ℕ) = (N * d : ℕ) * kX + N * (E (Sum.inl v)).toNat := by
        rw [Int.toNat_of_nonneg hEv]; push_cast at hψval ⊢; linarith
      have : mΨ + N * d = N * d * kX + N * (E (Sum.inl v)).toNat := by exact_mod_cast this
      exact_mod_cast this
    · rw [divisor_apply_ne _ _ _ _ _ _ (fun h => hvA' (Sum.inl_injective h))] at hψval
      simp only [show ¬ (vA = v) from fun h => hvA' h.symm, ↓reduceIte, add_zero]
      have : ((mΨ : ℕ) : ℤ) = (N * d : ℕ) * kX + N * (E (Sum.inl v)).toNat := by
        rw [Int.toNat_of_nonneg hEv]; push_cast at hψval ⊢; linarith
      have : mΨ = N * d * kX + N * (E (Sum.inl v)).toNat := by exact_mod_cast this
      exact_mod_cast this
  · -- over no place: both orders vanish
    have hall : ∀ w, ¬ OverPlC σ C w ξ η := fun w hw => hex ⟨w, hw⟩
    simp only [hall, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
    rw [order_of_not_over C σ hsm ξ η hint Xs Ys hpar ψ b hb hbint hψ0 hex,
      order_of_not_over C σ hsm ξ η hint Xs Ys hpar zx (bXA C xA) hbX hbXint hzx0 hex, mul_zero]

end Point

end Risch.AlgC.M4
