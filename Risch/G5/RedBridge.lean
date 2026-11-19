import Risch.G5.RedCompare
import Risch.G5.InfBound

/-!
# G5c milestone 2 (C2-br): D-S2 at a finite place (`ordK_bridge` for `v = .inl v`)

At a point `P = (ξ, η)` of `C` over `𝕂` lying over a finite place `v` (`OverPl`), the recipe's
order of `z ∈ R` is `ord_v(z)`:
* `φ(a) = ordK_P(a)` is additive on `OC C` (`ordK_mul`), finite on nonzero elements;
* the elements of `OC C` vanishing at `P` form a proper prime ideal containing the maximal `v`, so
  equal to `v`; hence `φ` vanishes exactly off `v` (`ordK_pos_iff`), and `φ = φ(ϖ)·ord_v`
  (`eq_mul_ordV`);
* `φ(ϖ) = 1`: at `η ≠ 0` the minimal polynomial `π` of `ξ` over `ℚ` has `φ(π) = 1`; at `η = 0`,
  `f = yⁿ ∈ v^n` has `φ(f) = n` (a simple root of `f`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section Generic

variable {K : Type*} [Field K]

/-- The coordinates of a polynomial in `x`: `(a, 0, …, 0)`. -/
noncomputable def polyB (n : ℕ) (a : K[X]) : Fin n → K[X] := fun k => if (k : ℕ) = 0 then a else 0

lemma nrmK_polyB (n : ℕ) (F a : K[X]) : nrmK n F (polyB n a) = a ^ n := by
  rw [nrmK, mulMatK_eq, Matrix.det_of_isLowerTriangular]
  · have hd : ∀ i : Fin n, mulMatG n F (polyB n a) i i = a := fun i => by
      simp only [mulMatG, le_refl, dite_true, Nat.sub_self, polyB, if_true]
    rw [Finset.prod_congr rfl fun i _ => hd i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    simp only [mulMatG, polyB]
    rw [dif_neg (by omega), if_neg (by have := j.2; omega), mul_zero]

open Classical in
lemma ordK_polyB (n : ℕ) (hn : (n : K) ≠ 0) (F a : K[X]) (ha : a ≠ 0) (ξ η : K) :
    ordK n F (polyB n a) (some (ξ, η)) =
      (((if η = 0 then n * a.rootMultiplicity ξ else a.rootMultiplicity ξ : ℕ) : ℤ) : WithTop ℤ) := by
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  by_cases hη : η = 0
  · rw [if_pos hη, hη, ordK_branch_eq n F _ ξ (by rw [nrmK_polyB]; exact pow_ne_zero _ ha),
      nrmK_polyB]
    congr 2
    classical
    rw [← count_roots, ← count_roots, roots_pow, Multiset.count_nsmul]
  · rw [if_neg hη]
    simp only [ordK, if_pos hη]
    have : (∑ k : Fin n, shiftK (polyB n a k) ξ * brK n F ξ η ^ (k : ℕ)) = shiftK a ξ := by
      rw [Finset.sum_eq_single ⟨0, hn1⟩]
      · simp [polyB]
      · intro k _ hk
        have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
        simp [polyB, this, shiftK]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, order_shiftK _ ha]; rfl

variable [IsAlgClosed K]

lemma ordK_ne_top_aff (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X])
    (hN : nrmK n F b ≠ 0) (ξ η : K) (hP : η ^ n = F.eval ξ) : ordK n F b (some (ξ, η)) ≠ ⊤ := by
  classical
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  intro htop
  have hs := sum_fibre n hn F b hN ξ
  have hmem : η ∈ (nthRoots n (F.eval ξ)).toFinset := Multiset.mem_toFinset.2 ((mem_nthRoots hn1).2 hP)
  have : ∑ η ∈ (nthRoots n (F.eval ξ)).toFinset, ordK n F b (some (ξ, η)) = ⊤ :=
    WithTop.sum_eq_top.2 ⟨η, hmem, htop⟩
  rw [this] at hs
  exact WithTop.top_ne_coe hs

end Generic

section Bridge

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma inR_add {z₁ z₂ : FF C} {b₁ b₂ : Fin C.n → ℚ[X]} (h₁ : InR C z₁ b₁) (h₂ : InR C z₂ b₂) :
    InR C (z₁ + z₂) (b₁ + b₂) := by
  unfold InR at *
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, map_add, add_mul]

lemma inR_zero : InR C 0 0 := by
  unfold InR; simp

lemma inR_polyB (a : ℚ[X]) :
    InR C (algebraMap ℚ[X] (FF C) a) (polyB C.n a) := by
  have hn : 0 < C.n := by
    rcases Nat.eq_zero_or_pos C.n with h | h
    · exfalso
      have h1 : C.toPolyK.natDegree = 0 := by
        rw [Curve.toPolyK, Curve.toPoly, h]; simp
      exact (Fact.out : Irreducible C.toPolyK).not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2 (by
        rw [degree_eq_natDegree (Fact.out : Irreducible C.toPolyK).ne_zero, h1]; rfl))
    · exact h
  unfold InR
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [polyB, if_true, pow_zero, mul_one]
    exact IsScalarTower.algebraMap_apply _ _ _ _
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [polyB, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evK_add {n : ℕ} (b₁ b₂ : Fin n → ℚ[X]) (ξ η : 𝕂) :
    evK (p := p) (b₁ + b₂) ξ η = evK (p := p) b₁ ξ η + evK (p := p) b₂ ξ η := by
  unfold evK toKK
  simp only [Pi.add_apply, Polynomial.map_add, eval_add, add_mul, Finset.sum_add_distrib]

lemma evK_polyB {n : ℕ} (hn : 0 < n) (a : ℚ[X]) (ξ η : 𝕂) :
    evK (p := p) (polyB n a) ξ η = (toKK (p := p) a).eval ξ := by
  rw [evK, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [polyB]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [polyB, this, toKK]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma toKK_polyB {n : ℕ} (a : ℚ[X]) :
    (fun k => toKK (p := p) (polyB n a k)) = polyB n (toKK (p := p) a) := by
  funext k; simp only [polyB, toKK]; split_ifs <;> simp

/-- An element with coordinates lies in `OC C`. -/
lemma mem_OC_of_inR {z : FF C} {b : Fin C.n → ℚ[X]} (hz : InR C z b) : z ∈ OC C := by
  rw [hz]
  refine Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · rw [← IsScalarTower.algebraMap_apply]; exact Subalgebra.algebraMap_mem _ _
  · exact isIntegral_yF C

/-- **D-S2 at a finite place.** -/
theorem ordK_bridge_fin (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (v : HeightOneSpectrum (OC C)) (ξ η : 𝕂) (hP : OverPl (p := p) C f (.inl v) (some (ξ, η)))
    (z : FF C) (b : Fin C.n → Polynomial ℚ) (hz : InR C z b) (hz0 : z ≠ 0) :
    ordK C.n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) (some (ξ, η)) =
      ((-(WithZero.log (Risch.GC.Place.val C (.inl v) z)) : ℤ) : WithTop ℤ) := by
  classical
  have hn2 : 2 ≤ C.n := two_le_n_of_superF hf
  have hnK : (C.n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set fP := CPolynomial.toPoly f
  set F := toKK (p := p) fP
  have hon : η ^ C.n = F.eval ξ := hP.1
  -- a simple root of `F`, so nonzero norms
  have hdeg : 1 ≤ fP.natDegree := by
    rw [← CPolynomial.natDegree_toPoly]
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
    · rw [h0, Nat.gcd_zero_right] at hgcd; omega
    · exact h0
  have hBK : toKK (p := p) (CPolynomial.toPoly gw.s) * F +
      toKK (p := p) (CPolynomial.toPoly gw.t) * derivative F = 1 := by
    have := congrArg (toKK (p := p)) (bezout_toPoly hgw)
    simp only [toKK, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at this
    rwa [← derivative_map] at this
  have hFdeg : 1 ≤ F.natDegree := by
    show 1 ≤ (fP.map (algebraMap ℚ 𝕂)).natDegree
    rw [natDegree_map]; exact hdeg
  obtain ⟨a₀, ha₀, ha₀2⟩ := exists_simple_root F _ _ hBK hFdeg
  have hF0 : F ≠ 0 := by rintro h; rw [h, natDegree_zero] at hFdeg; omega
  have hNne : ∀ c : Fin C.n → ℚ[X], c ≠ 0 → nrmK C.n F (fun k => toKK (p := p) (c k)) ≠ 0 := by
    intro c hc
    refine nrmK_ne_zero C.n (by omega) F a₀ ha₀ ha₀2 _ fun h => hc ?_
    funext k
    have := congrFun h k
    simp only [Pi.zero_apply, toKK] at this
    exact (Polynomial.map_eq_zero_iff (algebraMap ℚ 𝕂).injective).1 this
  -- coordinates on `OC C`
  set co : OC C → (Fin C.n → ℚ[X]) := fun a => Classical.choose (exists_inR_OC C hf gw hgw a)
  have hco : ∀ a : OC C, InR C (a : FF C) (co a) := fun a =>
    Classical.choose_spec (exists_inR_OC C hf gw hgw a)
  have hco0 : ∀ a : OC C, a ≠ 0 → co a ≠ 0 := by
    intro a ha h0
    apply ha
    have := hco a
    rw [h0] at this
    have h2 : (a : FF C) = 0 := by rw [this]; unfold InR at *; simp
    exact Subtype.ext h2
  set ordP : (Fin C.n → ℚ[X]) → WithTop ℤ := fun c =>
    ordK C.n F (fun k => toKK (p := p) (c k)) (some (ξ, η))
  set φ : OC C → ℤ := fun a => (ordP (co a)).untopD 0
  have hφ : ∀ a : OC C, a ≠ 0 → ordP (co a) = ((φ a : ℤ) : WithTop ℤ) := by
    intro a ha
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1
      (ordK_ne_top_aff C.n hnK F _ (hNne _ (hco0 a ha)) ξ η hon)
    have hx' : ordP (co a) = (x : WithTop ℤ) := hx.symm
    simp only [φ]
    rw [hx', WithTop.untopD_coe]
  -- additivity
  have hmul : ∀ a b : OC C, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b := by
    intro a b ha hb
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hrep := isProdRep_toKK (p := p) (isProdRep_of_inR C hf (hco a) (hco b)
      (by rw [← Subalgebra.coe_mul]; exact hco (a * b)))
    have h := ordK_mul C.n hnK F hF0 _ _ _ hrep (some (ξ, η)) hon
    have h' : ordP (co (a * b)) = ordP (co a) + ordP (co b) := h
    rw [hφ _ hab, hφ _ ha, hφ _ hb, ← WithTop.coe_add] at h'
    exact WithTop.coe_injective h'
  -- the kernel of evaluation at `P` is `v`
  have hcoadd : ∀ a b : OC C, co (a + b) = co a + co b := fun a b =>
    inR_unique C hf (hco (a + b)) (by rw [Subalgebra.coe_add]; exact inR_add C (hco a) (hco b))
  have hev_mul : ∀ a b : OC C, evK (p := p) (co (a * b)) ξ η =
      evK (p := p) (co a) ξ η * evK (p := p) (co b) ξ η := fun a b =>
    evK_prod (isProdRep_of_inR C hf (hco a) (hco b) (by rw [← Subalgebra.coe_mul]; exact hco (a * b)))
      ξ η hon
  set I : Ideal (OC C) :=
    { carrier := {a | evK (p := p) (co a) ξ η = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *; rw [hcoadd, evK_add, ha, hb, add_zero]
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        have : co 0 = 0 := inR_unique C hf (hco 0) (by rw [ZeroMemClass.coe_zero]; exact inR_zero C)
        rw [this]; simp [evK, toKK]
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq, smul_eq_mul] at *; rw [hev_mul, ha, mul_zero] }
  have hmemI : ∀ a : OC C, a ∈ I ↔ evK (p := p) (co a) ξ η = 0 := fun a => Iff.rfl
  have hvI : v.asIdeal ≤ I := by
    intro a ha
    rw [hmemI]
    refine hP.2 (a : FF C) (co a) (hco a) ?_
    show v.valuation (FF C) (algebraMap (OC C) (FF C) a) < 1
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact ha
  have hn1 : 0 < C.n := by omega
  have hco_poly : ∀ q : ℚ[X], co (algebraMap ℚ[X] (OC C) q) = polyB C.n q := fun q =>
    inR_unique C hf (hco _) (inR_polyB C q)
  have hItop : I ≠ ⊤ := by
    intro h
    have h1 : (1 : OC C) ∈ I := h ▸ Submodule.mem_top
    rw [hmemI, show (1 : OC C) = algebraMap ℚ[X] (OC C) 1 from (map_one _).symm, hco_poly,
      evK_polyB hn1, toKK, Polynomial.map_one, eval_one] at h1
    exact one_ne_zero h1
  have hIv : I = v.asIdeal := (v.isMaximal.eq_of_le hItop hvI).symm
  have hzero : ∀ a : OC C, a ≠ 0 → a ∉ v.asIdeal → φ a = 0 := by
    intro a ha hav
    have hev : evK (p := p) (co a) ξ η ≠ 0 := fun h => hav (hIv ▸ (hmemI a).2 h)
    have hnp : ¬ 0 < ordP (co a) := fun h =>
      hev ((ordK_pos_iff C.n hnK F _ (hNne _ (hco0 a ha)) ξ η hon).1 h)
    have h0 : ordP (co a) = 0 := le_antisymm (not_lt.1 hnp) (ordK_nonneg_aff _ _ _ _ _)
    rw [hφ a ha] at h0
    exact WithTop.coe_eq_zero.1 h0
  have hpos : ∀ a : OC C, a ≠ 0 → a ∈ v.asIdeal → 0 < φ a := by
    intro a ha hav
    have hev : evK (p := p) (co a) ξ η = 0 := (hmemI a).1 (hIv ▸ hav)
    have : 0 < ordP (co a) := (ordK_pos_iff C.n hnK F _ (hNne _ (hco0 a ha)) ξ η hon).2 hev
    rw [hφ a ha] at this
    exact WithTop.coe_lt_coe.1 this
  -- a uniformizer
  obtain ⟨ϖ, hϖv⟩ := v.intValuation_exists_uniformizer
  have hϖ : ϖ ∈ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, hϖv, ← WithZero.exp_zero,
      WithZero.exp_lt_exp]; omega
  have hϖ2 : ϖ ∉ v.asIdeal ^ 2 := by
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, hϖv, WithZero.exp_le_exp]; omega
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; exact hϖ2 (Ideal.zero_mem _)
  have heq := eq_mul_ordV v φ hmul hzero hϖ hϖ2
  -- `φ(ϖ) = 1`, through an element `u ∈ v` with `φ(u) ≤ ord_v(u)`
  have he : φ ϖ = 1 := by
    have he1 : 1 ≤ φ ϖ := hpos ϖ hϖ0 hϖ
    obtain ⟨u, hu0, huv, hule⟩ : ∃ u : OC C, u ≠ 0 ∧ u ∈ v.asIdeal ∧ φ u ≤ ordInt v u := by
      by_cases hη : η = 0
      · -- `u = f(x) = yⁿ ∈ vⁿ`, `φ(u) = C.n`
        set u := algebraMap ℚ[X] (OC C) fP
        have hu0 : u ≠ 0 := fun h => by
          have := (algebraMap_OC_injective C) (h.trans (map_zero _).symm)
          rw [this, natDegree_zero] at hdeg; omega
        set yO : OC C := ⟨yF C, isIntegral_yF C⟩
        have hyn : yO ^ C.n = u := Subtype.ext (by
          rw [SubmonoidClass.coe_pow]
          show yF C ^ C.n = algebraMap ℚ[X] (FF C) fP
          exact yF_pow_n C hf)
        have hyv : yO ∈ v.asIdeal := by
          rw [← hIv, hmemI]
          have hcoy : co yO = fun k : Fin C.n => if (k : ℕ) = 1 then (1 : ℚ[X]) else 0 :=
            inR_unique C hf (hco yO) (by
              unfold InR
              rw [Finset.sum_eq_single ⟨1, by omega⟩]
              · simp only [if_true, map_one, pow_one, one_mul]; rfl
              · intro k _ hk
                have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
                simp only [this, if_false, map_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h)
          rw [hcoy, evK, Finset.sum_eq_single ⟨1, by omega⟩]
          · simp [hη]
          · intro k _ hk
            have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
            simp [this, toKK]
          · intro h; exact absurd (Finset.mem_univ _) h
        have huvn : u ∈ v.asIdeal ^ C.n := hyn ▸ Ideal.pow_mem_pow hyv C.n
        refine ⟨u, hu0, by rw [← pow_one v.asIdeal]; exact Ideal.pow_le_pow_right hn1 huvn,
          ?_⟩
        have h1 : φ u = C.n := by
          have hF : F.eval ξ = 0 := by rw [← hon, hη, zero_pow (by omega)]
          have hm : F.rootMultiplicity ξ = 1 := by
            have hsep : F.Separable := (separable_def F).2 ⟨_, _, hBK⟩
            exact le_antisymm (rootMultiplicity_le_one_of_separable hsep ξ)
              ((rootMultiplicity_pos hF0).2 hF)
          have := hφ u hu0
          simp only [ordP] at this
          rw [hco_poly, toKK_polyB, ordK_polyB C.n hnK F _ hF0 ξ η, if_pos hη, hm, mul_one] at this
          exact (WithTop.coe_injective this).symm
        rw [h1]; exact (ordInt_ge_iff v hu0 C.n).2 huvn
      · -- `u = π(x)`, `π` the minimal polynomial of `ξ` over `ℚ`, `φ(u) = 1`
        have hint : IsIntegral ℚ[X] ϖ := integralClosure.isIntegral ϖ
        have hund := Ideal.under_ne_bot_of_integral_mem hϖ0 hϖ hint
        obtain ⟨q, hqv, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hund
        have hqev : (toKK (p := p) q).eval ξ = 0 := by
          have := (hmemI _).1 (hIv ▸ hqv)
          rwa [hco_poly, evK_polyB hn1] at this
        have halg : IsAlgebraic ℚ ξ := ⟨q, hq0, by rw [aeval_def, eval₂_eq_eval_map]; exact hqev⟩
        set π := minpoly ℚ ξ
        have hπint : IsIntegral ℚ ξ := halg.isIntegral
        have hπ0 : π ≠ 0 := minpoly.ne_zero hπint
        set u := algebraMap ℚ[X] (OC C) π
        have hu0 : u ≠ 0 := fun h => hπ0 ((algebraMap_OC_injective C) (h.trans (map_zero _).symm))
        have hπξ : (toKK (p := p) π).eval ξ = 0 := by
          rw [toKK, eval_map, ← aeval_def]; exact minpoly.aeval ℚ ξ
        have huv : u ∈ v.asIdeal := by
          rw [← hIv, hmemI, hco_poly, evK_polyB hn1]; exact hπξ
        refine ⟨u, hu0, huv, ?_⟩
        have h1 : φ u = 1 := by
          have hπK0 : toKK (p := p) π ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hπ0
          have hm : (toKK (p := p) π).rootMultiplicity ξ = 1 := by
            have hsep : (toKK (p := p) π).Separable := (minpoly.irreducible hπint).separable.map
            exact le_antisymm (rootMultiplicity_le_one_of_separable hsep ξ)
              ((rootMultiplicity_pos hπK0).2 hπξ)
          have := hφ u hu0
          simp only [ordP] at this
          rw [hco_poly, toKK_polyB, ordK_polyB C.n hnK F _ hπK0 ξ η, if_neg hη, hm] at this
          exact (WithTop.coe_injective this).symm
        rw [h1]
        have := (ordInt_ge_iff v hu0 1).2 (by rw [pow_one]; exact huv)
        exact_mod_cast this
    have h2 := heq u hu0
    have h3 : 1 ≤ ordInt v u := by
      have := (ordInt_ge_iff v hu0 1).2 (by rw [pow_one]; exact huv); exact_mod_cast this
    nlinarith
  -- conclusion
  set a : OC C := ⟨z, mem_OC_of_inR C hz⟩
  have ha0 : a ≠ 0 := fun h => hz0 (congrArg Subtype.val h)
  have hcoa : co a = b := inR_unique C hf (hco a) hz
  have hval : -(WithZero.log (Risch.GC.Place.val C (.inl v) z)) = ordInt v a := by
    show -(WithZero.log (v.valuation (FF C) (algebraMap (OC C) (FF C) a))) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap]; rfl
  rw [hval, ← hcoa]
  show ordP (co a) = _
  rw [hφ a ha0, heq a ha0, he, one_mul]

end Bridge

end Risch.G5
