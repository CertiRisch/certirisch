import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5b.InfBoundK
import Risch.AlgC.M4.Step1

/-!
# ADR 0065 C5b-1: step 1 of Theorem CK′ (§10.4; internal statement C5b-I1)

If `N·(E − d·A) = (φ)`, then `ψ := (x − x_A)^{Nd}·φ` has no affine pole, so it lies in `O` (Lemma C1, through
`Risch.GC.K.span_eq_integralClosure`) and is `Σᵢ bᵢ(x)·wᵢ` in C1's basis. At every place over `∞`, `φ` is a unit (`E` is affine) and
`x − x_A` has the valuation of `x`, so `v(ψ) = v(x^{Nd})`, and C4b's `bound_of_val` (Lemma C2) gives
`deg bᵢ + δᵢ ≤ Nd` (1C). Scaling by the inverse of a coefficient of largest `σ`-norm (M4's step 1) makes every
coefficient `p`-integral and one of them `1`.
-/

open Polynomial Risch.GC IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- M4's `xsub_eq` (over `K` there is one `algebraMap K (FF C)`, so the ℚ copy's `Rat.cast` step is gone). -/
theorem xsub_eq (xA : K) : xF C - algebraMap K (FF C) xA =
    algebraMap (Risch.GC.K.OC C) (FF C) (algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA)) :=
  Risch.AlgC.M4.xsub_eq C xA

/-- `ψ = (x − x_A)^{Nd}·φ` has no affine pole (M4's `psi_mem_OC`, with only `x − x_A ∈ v_A` used). -/
theorem psi_mem_OC (xA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C))
    (hvA : algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ vA.asIdeal)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (d N : ℕ) (a : FF C)
    (ha : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) :
    (xF C - algebraMap K (FF C) xA) ^ (N * d) * a ∈ (algebraMap (Risch.GC.K.OC C) (FF C)).range := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) _ fun v => ?_
  have hval := ha.2 (Sum.inl v)
  change v.valuation (FF C) a = _ at hval
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub] at hval
  rw [map_mul, map_pow, hval, xsub_eq, HeightOneSpectrum.valuation_of_algebraMap]
  have hE : 0 ≤ E (Sum.inl v) := hE0 _
  by_cases hv : v = vA
  · subst hv
    rw [Risch.AlgC.M4.divisor_apply_A]
    have h1 : v.intValuation (algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA)) ≤
        WithZero.exp (-1) := by
      have := (v.intValuation_le_pow_iff_mem _ 1).2 (by rw [pow_one]; exact hvA)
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
  · rw [Risch.AlgC.M4.divisor_apply_ne _ _ _ _ _ _ (fun h => hv (Sum.inl_injective h))]
    calc v.intValuation _ ^ (N * d) * WithZero.exp (-(↑N * E (Sum.inl v)))
        ≤ 1 ^ (N * d) * 1 := by
          refine mul_le_mul' (pow_le_pow_left₀ zero_le (v.intValuation_le_one _) _) ?_
          rw [← WithZero.exp_zero, WithZero.exp_le_exp]
          have : (0 : ℤ) ≤ N * E (Sum.inl v) := mul_nonneg (by positivity) hE
          linarith
      _ = 1 := by rw [one_pow, one_mul]

/-- The valuation at an infinite place, as a valuation on `FF C`. -/
noncomputable def vInf (w : Risch.GC.K.InfPlace C) : Valuation (FF C) (WithZero (Multiplicative ℤ)) :=
  (w.1.valuation (FF C.atInf)).comap (Risch.GC.K.phiInf C : FF C →+* FF C.atInf)

theorem vInf_apply (w : Risch.GC.K.InfPlace C) (z : FF C) : vInf C w z = Risch.GC.K.Place.val C (.inr w) z := rfl

/-- `x` has a pole at every place over `∞`. -/
theorem one_lt_vInf_x (w : Risch.GC.K.InfPlace C) : 1 < vInf C w (xF C) := by
  have ht : xF C.atInf = algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf)
      (algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf),
      RatFunc.algebraMap_X]
    rfl
  have hlt : w.1.valuation (FF C.atInf) (xF C.atInf) < 1 := by
    rw [ht, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact w.2
  have hne : xF C.atInf ≠ 0 := by
    rw [ht]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (Risch.GC.K.OC C.atInf) (FF C.atInf))).2 ?_
    intro h0
    have h1 := congrArg (algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf)) h0
    rw [map_zero, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf), RatFunc.algebraMap_X] at h1
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF C.atInf)).injective).2 RatFunc.X_ne_zero h1
  have h0 : 0 < w.1.valuation (FF C.atInf) (xF C.atInf) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hne
  change 1 < w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C (xF C))
  rw [Risch.GC.K.phiInf_xF, map_inv₀]
  exact (one_lt_inv₀ h0).2 hlt

/-- Constants have no pole at infinity. -/
theorem vInf_const_le (w : Risch.GC.K.InfPlace C) (c : K) : vInf C w (algebraMap K (FF C) c) ≤ 1 := by
  change w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C (algebraMap K (FF C) c)) ≤ 1
  have hc : Risch.GC.K.phiInf C (algebraMap K (FF C) c) = algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf)
      (algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) (Polynomial.C c)) := by
    rw [← IsScalarTower.algebraMap_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), Risch.GC.K.phiInf_algebraMap,
      Risch.GC.K.sigK_const, ← IsScalarTower.algebraMap_apply]
  rw [hc, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.1.intValuation_le_one _

/-- At infinity, `v(x − x_A) = v(x)`. -/
theorem vInf_xsub (w : Risch.GC.K.InfPlace C) (xA : K) :
    vInf C w (xF C - algebraMap K (FF C) xA) = vInf C w (xF C) :=
  Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (vInf_const_le C w xA) (one_lt_vInf_x C w))

/-- `v(ψ) = v(x^{Nd})` at every place over `∞`. -/
theorem psi_val_inf (xA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (E : Risch.GC.K.Divisor C)
    (hEaff : ∀ w, E (Sum.inr w) = 0) (d N : ℕ) (a : FF C)
    (ha : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) (w : Risch.GC.K.InfPlace C) :
    Risch.GC.K.Place.val C (.inr w) ((xF C - algebraMap K (FF C) xA) ^ (N * d) * a) =
      Risch.GC.K.Place.val C (.inr w) (xF C ^ (N * d)) := by
  have hval := ha.2 (Sum.inr w)
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub, Risch.AlgC.M4.divisor_apply_ne _ _ _ _ _ _ Sum.inr_ne_inl, hEaff,
    mul_zero, neg_zero, WithZero.exp_zero] at hval
  rw [← vInf_apply, ← vInf_apply, map_mul, map_pow, map_pow, vInf_xsub, vInf_apply C w a, hval, mul_one]

/-- An element of `O` has coordinates in C1's basis (Lemma C1: `Risch.GC.K.span_eq_integralClosure`). -/
theorem exists_InB {B : OrderBasis K} {mc : MaxCert K} (hmax : checkMax C B mc = true) (z : Risch.GC.K.OC C) :
    ∃ b : Fin C.n → Polynomial K, InBK C B (z : FF C) b := by
  have hz : (z : FF C) ∈ B.span C := by
    rw [Risch.GC.K.span_eq_integralClosure C B mc hmax]; exact z.2
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial K)).1 hz
  refine ⟨b, ?_⟩
  unfold InBK
  rw [← hb, Risch.GC.KR.elemR_eq_elem]

/-- **C5b-I1 (step 1).** -/
theorem step1_main {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (xA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C))
    (hvA : algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ vA.asIdeal)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (Sum.inr w) = 0) (d N : ℕ) (φ : FF C)
    (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 φ) :
    ∃ (c₀ : K) (b : Fin C.n → Polynomial K), c₀ ≠ 0 ∧
      InBK C B ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) b ∧
      (∀ i : Fin C.n, b i ≠ 0 → ((b i).natDegree : ℤ) + δ.getD i 0 ≤ (N * d : ℕ)) ∧
      (∀ i k, R.isInt ((b i).coeff k) = true) ∧ ∃ i k, R.res ((b i).coeff k) ≠ 0 := by
  classical
  have hmax : checkMax C B mc = true := by
    have h := hA; unfold Risch.GC.AC.checkAccept at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1
  set ψ := (xF C - algebraMap K (FF C) xA) ^ (N * d) * φ
  obtain ⟨z, hz⟩ := psi_mem_OC C xA vA hvA E hE0 d N φ hφ
  obtain ⟨b', hb'⟩ := exists_InB C hmax z
  change InBK C B (algebraMap (Risch.GC.K.OC C) (FF C) z) b' at hb'
  rw [hz] at hb'
  have hx0 : xF C - algebraMap K (FF C) xA ≠ 0 := by
    rw [xsub_eq, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C)]
    refine (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF C)).injective).2 ?_
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).2 (X_sub_C_ne_zero xA)
  have hψ0 : ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) hφ.1
  -- (1C) for `b'`
  have hdeg' : ∀ i : Fin C.n, b' i ≠ 0 → ((b' i).natDegree : ℤ) + δ.getD i 0 ≤ (N * d : ℕ) := by
    refine Risch.GC.C4b.OverK.bound_of_val hA b' (N * d) fun w => ?_
    rw [← show ψ = _ from hb', psi_val_inf C xA vA E hEaff d N φ hφ w]
  have hb'0 : ∃ i, b' i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hψ0
    rw [show ψ = _ from hb']
    exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_smul]
  -- a coefficient of largest norm
  set S := (Finset.univ : Finset (Fin C.n)).sigma fun i => (b' i).support
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hb'0
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.2 hi
    exact ⟨⟨i, k⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨⟨i₀, k₀⟩, hmem, hmaxn⟩ := Finset.exists_max_image S (fun x => ‖σ ((b' x.1).coeff x.2)‖) hS
  set cm := (b' i₀).coeff k₀
  have hcm : cm ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
  have hσcm : 0 < ‖σ cm‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hcm)
  refine ⟨cm⁻¹, fun i => Polynomial.C cm⁻¹ * b' i, inv_ne_zero hcm, ?_, ?_, ?_, ⟨i₀, k₀, ?_⟩⟩
  · have hψe : (xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) cm⁻¹ * φ) =
        algebraMap K (FF C) cm⁻¹ * ψ := by simp only [ψ]; ring
    unfold InBK
    rw [hψe, show ψ = _ from hb', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← mul_assoc]
    congr 1
    -- over `K`, `congr 1` closes it (the ℚ copy's `Rat.cast` step is gone)
  · intro i hi
    have hi' : b' i ≠ 0 := fun h => hi (by simp [h])
    rw [natDegree_C_mul (inv_ne_zero hcm)]
    exact hdeg' i hi'
  · intro i k
    rw [hR.isInt_iff, coeff_C_mul, map_mul, norm_mul, map_inv₀, norm_inv]
    by_cases hc : (b' i).coeff k = 0
    · rw [hc, map_zero, norm_zero, mul_zero]; exact zero_le_one
    · have := hmaxn ⟨i, k⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_support_iff.2 hc⟩)
      rw [inv_mul_le_iff₀ hσcm, mul_one]; exact this
  · rw [coeff_C_mul, inv_mul_cancel₀ hcm]
    have h1 : ‖σ 1‖ ≤ 1 := by rw [map_one, norm_one]
    rw [← hR.res_eq 1 h1]
    have : (⟨σ 1, h1⟩ : ℤ_[R.p]) = 1 := Subtype.ext (by simp)
    rw [this]
    intro h0
    have h1' : (PadicInt.toZMod : ℤ_[R.p] →+* ZMod R.p) 1 = 1 := map_one _
    exact one_ne_zero (h1'.symm.trans h0)

end Risch.GC.C5b.OverK
