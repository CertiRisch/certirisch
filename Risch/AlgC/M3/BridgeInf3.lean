import Risch.AlgC.M2.RB.DescKOver
import Risch.AlgC.M3.RedModel3
import Risch.AlgC.M3.BiInfMax

/-!
# ADR 0060 stage S4: the bridge at infinity from M3-S13 (general lemmas, M3-S13b)

* `place_of_hom`: a ring hom `ψ : FF C → Ck⸨s⸩` fixing the constants through `τ` and seeing some element
  lies over a place `Q` of `C`, with `ord ψ(a) = k·ord_Q(a)` (M2's `dplace_over_gen` with `ψ` for `p.φ ∘ E`).
* `branchEmb`: a branch `(X, Y)` with `Yⁿ = F^τ(X)`, `ord X < 0`, gives `FF C → Ck⸨s⸩` (`x ↦ X`, `y ↦ Y`).
General (no cyclic structure beyond the curve shape `yⁿ = F`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Polynomial IsDedekindDomain

section Hom

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {Ck : Type} [Field Ck]

theorem place_of_hom {C : Curve K} [Fact (Irreducible C.toPolyK)] (ψ : FF C →+* LaurentSeries Ck)
    (τ : K →+* Ck) (hψ : ∀ c : K, ψ (algebraMap K[X] (FF C) (Polynomial.C c)) = HahnSeries.C (τ c))
    (hp : ∃ a : FF C, a ≠ 0 ∧ (ψ a).order ≠ 0) :
    ∃ (Q : Risch.GC.K.Place C) (k : ℕ), 1 ≤ k ∧ ∀ (a : FF C) (j : ℤ), a ≠ 0 →
      Risch.GC.K.Place.val C Q a = WithZero.exp (-j) → (ψ a).order = (k : ℤ) * j := by
  classical
  let V := ordVal ψ
  have hV : ∀ a, a ≠ 0 → V a = WithZero.exp (-(ψ a).order) := fun a ha => by
    show ordVal ψ a = _
    rw [ordVal_apply _ ha]
  have hnt : ∃ a : FF C, a ≠ 0 ∧ V a ≠ 1 := by
    obtain ⟨a, ha0, ha⟩ := hp
    refine ⟨a, ha0, ?_⟩
    rw [hV a ha0, ne_eq, ← WithZero.exp_zero, WithZero.exp_inj]
    omega
  have hc : ∀ c : K, V (algebraMap K[X] (FF C) (Polynomial.C c)) ≤ 1 := fun c => by
    by_cases hc0 : c = 0
    · rw [hc0, Polynomial.C_0, map_zero, map_zero]; exact zero_le
    have hne : algebraMap K[X] (FF C) (Polynomial.C c) ≠ 0 := fun h0 =>
      (Polynomial.C_ne_zero.2 hc0) (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
    rw [hV _ hne, hψ, HahnSeries.order_C, neg_zero, WithZero.exp_zero]
  have hfin : ∀ (P : Risch.GC.K.Place C) (k : ℕ), 1 ≤ k →
      (∀ a, V a = (Risch.GC.K.Place.val C P a) ^ k) → 1 ≤ k ∧ ∀ (a : FF C) (j : ℤ), a ≠ 0 →
      Risch.GC.K.Place.val C P a = WithZero.exp (-j) → (ψ a).order = (k : ℤ) * j := by
    intro P k hk hVP
    refine ⟨hk, fun a j ha hval => ?_⟩
    have h1 := hVP a
    rw [hval, hV a ha, ← WithZero.exp_nsmul, WithZero.exp_inj] at h1
    simp only [nsmul_eq_mul] at h1
    linarith
  by_cases hX : V (xF C) ≤ 1
  · obtain ⟨P, k, hk, hVP, -⟩ := exists_place_of_valK V
      (val_poly_le_oneK K V hc (by rwa [← Risch.GC.K.xF_eq_algebraMap])) hnt
    exact ⟨.inl P, k, hfin _ k hk hVP⟩
  · push Not at hX
    let V' := V.comap (Risch.GC.K.phiInf C).symm.toRingHom
    have hV'a : ∀ a, V' (Risch.GC.K.phiInf C a) = V a := fun a => by
      simp [V', Valuation.comap_apply]
    have hXinf : (Risch.GC.K.phiInf C).symm (algebraMap K[X] (FF C.atInf) X) = (xF C)⁻¹ := by
      rw [← Risch.GC.K.xF_eq_algebraMap (C := C.atInf), RingEquiv.symm_apply_eq, map_inv₀,
        Risch.GC.K.phiInf_xF, inv_inv]
    have hV'X : V' (algebraMap K[X] (FF C.atInf) X) < 1 := by
      simp only [V', Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hXinf, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hX
    have hc' : ∀ c : K, V' (algebraMap K[X] (FF C.atInf) (Polynomial.C c)) ≤ 1 := fun c => by
      have e1 : algebraMap K[X] (FF C.atInf) (Polynomial.C c) =
          Risch.GC.K.phiInf C (algebraMap K[X] (FF C) (Polynomial.C c)) := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
          Risch.GC.K.phiInf_const]
      rw [e1, hV'a]; exact hc c
    have hnt' : ∃ a : FF C.atInf, a ≠ 0 ∧ V' a ≠ 1 := by
      obtain ⟨a, ha0, ha⟩ := hnt
      refine ⟨Risch.GC.K.phiInf C a, (_root_.map_ne_zero _).2 ha0, ?_⟩
      rw [hV'a]; exact ha
    obtain ⟨P', k, hk, hVP, hmem⟩ := exists_place_of_valK (D := C.atInf) V' (val_poly_le_oneK K V' hc' hV'X.le) hnt'
    have hX' : algebraMap K[X] (Risch.GC.K.OC C.atInf) X ∈ P'.asIdeal := hmem _ hV'X
    refine ⟨.inr ⟨P', hX'⟩, k, hfin _ k hk fun a => ?_⟩
    rw [← hV'a, hVP]
    rfl

end Hom

section Branch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- **The branch embedding** `FF C → Ck⸨s⸩`, `x ↦ X`, `y ↦ Y`, constants through `σ`, for a branch of
`yⁿ = f` (`X` transcendental, `Yⁿ = f^σ(X)`). -/
noncomputable def branchEmb {f : Poly K} (hf : Risch.GC.K.superF C = some f) (σ : K →+* Ck)
    (X Y : LaurentSeries Ck) (hX : Risch.Hyp.IsTransc X)
    (hY : Y ^ C.n = (CPolynomial.toPoly f).eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) X) :
    FF C →+* LaurentSeries Ck :=
  letI : Algebra K Ck := σ.toAlgebra
  AdjoinRoot.lift (expandK X hX) Y (by
    rw [Curve.toPolyK, Risch.G5.K.toPoly_of_superFK C hf, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, eval₂_sub, eval₂_X_pow, eval₂_C, expandK_algebraMap, hY]
    exact sub_self _)

variable {f : Poly K} (hf : Risch.GC.K.superF C = some f) (σ : K →+* Ck) (X Y : LaurentSeries Ck)
  (hX : Risch.Hyp.IsTransc X)
  (hY : Y ^ C.n = (CPolynomial.toPoly f).eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) X)

lemma branchEmb_poly (p : K[X]) :
    branchEmb hf σ X Y hX hY (algebraMap K[X] (FF C) p) =
      p.eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) X := by
  letI : Algebra K Ck := σ.toAlgebra
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), AdjoinRoot.algebraMap_eq]
  show AdjoinRoot.lift (expandK X hX) Y _ (AdjoinRoot.of _ _) = _
  rw [AdjoinRoot.lift_of, expandK_algebraMap]
  rfl

lemma branchEmb_y : branchEmb hf σ X Y hX hY (yF C) = Y := by
  letI : Algebra K Ck := σ.toAlgebra
  show AdjoinRoot.lift (expandK X hX) Y _ (AdjoinRoot.root _) = _
  exact AdjoinRoot.lift_root _

lemma branchEmb_x : branchEmb hf σ X Y hX hY (xF C) = X := by
  rw [Risch.GC.K.xF_eq_algebraMap, branchEmb_poly, eval₂_X]

lemma branchEmb_C (c : K) :
    branchEmb hf σ X Y hX hY (algebraMap K[X] (FF C) (Polynomial.C c)) = HahnSeries.C (σ c) := by
  rw [branchEmb_poly, eval₂_C]; rfl

/-- **A branch at infinity is a place** (with index `1`): if `ord X < 0` and some `YᵅX⁻ᵝ` has order `1`,
there is an infinite place `w` of `C` with `ord Φ(a) = ord_w(a)` for all `a ≠ 0`. -/
theorem branch_place {e : ℕ} (he : 0 < e) (hXo : X.orderTop = ((-(e : ℤ) : ℤ) : WithTop ℤ))
    (hu : ∃ α β : ℕ, (Y ^ α * (X ^ β)⁻¹).orderTop = 1) :
    ∃ w : Risch.GC.K.InfPlace C, ∀ a : FF C, a ≠ 0 →
      (branchEmb hf σ X Y hX hY a).order = -WithZero.log (Risch.GC.K.Place.val C (.inr w) a) := by
  classical
  set Φ := branchEmb hf σ X Y hX hY with hΦ
  have hx0 : xF C ≠ 0 := Risch.GC.K.xF_ne_zero C
  have hX0 : X ≠ 0 := by intro h0; rw [h0, HahnSeries.orderTop_zero] at hXo; exact WithTop.top_ne_coe hXo
  have hXord : X.order = -(e : ℤ) := by
    have := (HahnSeries.order_eq_orderTop_of_ne_zero hX0).trans hXo; exact_mod_cast this
  obtain ⟨Q, k, hk, hQ⟩ := place_of_hom Φ σ (branchEmb_C hf σ X Y hX hY)
    ⟨xF C, hx0, by rw [branchEmb_x, hXord]; omega⟩
  have hvne : ∀ (P : Risch.GC.K.Place C) (a : FF C), a ≠ 0 → Risch.GC.K.Place.val C P a ≠ 0 := fun P a ha => by
    rcases P with v | w
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ha
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha)
  have hQa : ∀ a : FF C, a ≠ 0 → (Φ a).order = (k : ℤ) * -WithZero.log (Risch.GC.K.Place.val C Q a) :=
    fun a ha => hQ a _ ha (by rw [neg_neg, WithZero.exp_log (hvne Q a ha)])
  -- `k = 1` from the uniformizer
  obtain ⟨α, β, hαβ⟩ := hu
  have hΦz : Φ (yF C ^ α * (xF C ^ β)⁻¹) = Y ^ α * (X ^ β)⁻¹ := by
    rw [map_mul, map_pow, map_inv₀, map_pow, branchEmb_y, branchEmb_x]
  have hΦz0 : Φ (yF C ^ α * (xF C ^ β)⁻¹) ≠ 0 := by
    rw [hΦz]; intro h0; rw [h0, HahnSeries.orderTop_zero] at hαβ; exact WithTop.top_ne_coe hαβ
  have hz0 : yF C ^ α * (xF C ^ β)⁻¹ ≠ 0 := fun h0 => hΦz0 (by rw [h0, map_zero])
  have hzord : (Φ (yF C ^ α * (xF C ^ β)⁻¹)).order = 1 := by
    have h1 := HahnSeries.order_eq_orderTop_of_ne_zero hΦz0
    rw [hΦz, hαβ] at h1
    rw [hΦz]; exact_mod_cast h1
  have hk1 : k = 1 := by
    have h1 := hQa _ hz0
    rw [hzord] at h1
    have : ((k : ℤ)) = 1 := Int.eq_one_of_mul_eq_one_right (by omega) h1.symm
    exact_mod_cast this
  subst hk1
  -- `Q` is infinite
  rcases Q with v | w
  · exfalso
    have hxv : v.valuation (FF C) (xF C) ≤ 1 := by
      rw [Risch.GC.K.xF_eq_algebraMap, IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C)]
      exact v.valuation_le_one _
    have h1 := hQa (xF C) hx0
    rw [branchEmb_x, hXord] at h1
    have hlog : 0 ≤ -WithZero.log (Risch.GC.K.Place.val C (.inl v) (xF C)) := by
      have hv0 := hvne (.inl v) (xF C) hx0
      have : WithZero.log (Risch.GC.K.Place.val C (.inl v) (xF C)) ≤ 0 := by
        rw [← WithZero.exp_le_exp, WithZero.exp_log hv0, WithZero.exp_zero]; exact hxv
      omega
    simp only [Nat.cast_one, one_mul] at h1
    omega
  · exact ⟨w, fun a ha => by rw [hQa a ha]; simp⟩

end Branch

end Risch.AlgC.M3
