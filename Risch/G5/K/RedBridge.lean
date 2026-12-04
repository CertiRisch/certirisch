import Risch.G5.K.InfBound
import Risch.G5.K.RedCoords
import Risch.G5.K.RedGood
import Risch.G5.Base.RedBridge

/-!
# K0-3: G5c milestone 2 (C2-br, step 3) over `K`: D-S2 at a finite place (`ordK_bridge_finσ`)

At a point `P = (ξ, η)` of `C` over `𝕂` lying over a finite place `v` (Appendix D.5's `OverPlσ` at
`σ`), the recipe's order of `z ∈ R` (coefficients through `σ`) is `ord_v(z)`:
* `φ(a) = ordK_P(a)` is additive on `OC C` (`ordK_mul`), finite on nonzero elements;
* the elements of `OC C` vanishing at `P` form a proper prime ideal containing the maximal `v`, so
  equal to `v`; hence `φ` vanishes exactly off `v` (`ordK_pos_iff`), and `φ = φ(ϖ)·ord_v`
  (`eq_mul_ordV`);
* `φ(ϖ) = 1`: at `η ≠ 0` a polynomial `π` over `K` of least degree with `ξ` a root of
  `π.map (σ)` (irreducible, so separable: no `K`-algebra structure on `𝕂`, D-3, where `main`
  takes `minpoly ℚ ξ`) has `φ(π) = 1`; at `η = 0`, `f = yⁿ ∈ v^n` has `φ(f) = n` (a simple root).

Class σ (kind 1): `main`'s text with `algebraMap ℚ 𝕂` replaced by `σ`, for every `σ`. `main`'s
generic section (`polyB`, `nrmK_polyB`, `ordK_polyB`, `ordK_ne_top_aff`; any field) and `RedCompare`
(`ordInt`, `eq_mul_ordV`; any Dedekind domain) are reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly IsDedekindDomain Valued

section Bridge

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma inR_addK {z₁ z₂ : FF C} {b₁ b₂ : Fin C.n → K[X]} (h₁ : InRK C z₁ b₁) (h₂ : InRK C z₂ b₂) :
    InRK C (z₁ + z₂) (b₁ + b₂) := by
  unfold InRK at *
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, map_add, add_mul]

lemma inR_zeroK : InRK C 0 0 := by
  unfold InRK; simp

lemma inR_polyBK (a : K[X]) :
    InRK C (algebraMap K[X] (FF C) a) (G5.polyB C.n a) := by
  have hn : 0 < C.n := by
    rcases Nat.eq_zero_or_pos C.n with h | h
    · exfalso
      have h1 : C.toPolyK.natDegree = 0 := by
        rw [Curve.toPolyK, Curve.toPoly, h]; simp
      exact (Fact.out : Irreducible C.toPolyK).not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2 (by
        rw [degree_eq_natDegree (Fact.out : Irreducible C.toPolyK).ne_zero, h1]; rfl))
    · exact h
  unfold InRK
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [G5.polyB, if_true, pow_zero, mul_one]
    exact IsScalarTower.algebraMap_apply _ _ _ _
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [G5.polyB, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evKσ_add (σ : K →+* PadicAlgCl p) {n : ℕ} (b₁ b₂ : Fin n → K[X]) (ξ η : 𝕂) :
    evKσ σ (b₁ + b₂) ξ η = evKσ σ b₁ ξ η + evKσ σ b₂ ξ η := by
  unfold evKσ
  simp only [Pi.add_apply, eval₂_add, add_mul, Finset.sum_add_distrib]

lemma evKσ_polyB (σ : K →+* PadicAlgCl p) {n : ℕ} (hn : 0 < n) (a : K[X]) (ξ η : 𝕂) :
    evKσ σ (G5.polyB n a) ξ η = (toKKσ σ a).eval ξ := by
  rw [evKσ, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [G5.polyB, toKKσ, eval_map]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [G5.polyB, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma toKKσ_polyB (σ : K →+* PadicAlgCl p) {n : ℕ} (a : K[X]) :
    (fun k => toKKσ σ (G5.polyB n a k)) = G5.polyB n (toKKσ σ a) := by
  funext k; simp only [G5.polyB, toKKσ]; split_ifs <;> simp

/-- Appendix D.5's `evKσ` at `σ`, as `main`'s `evK`'s sum. -/
lemma evKσ_eq_sumσ (σ : K →+* PadicAlgCl p) {n : ℕ} (b : Fin n → K[X]) (ξ η : 𝕂) :
    evKσ σ b ξ η = ∑ k : Fin n, (toKKσ σ (b k)).eval ξ * η ^ (k : ℕ) := by
  simp only [evKσ, toKKσ, eval_map]

/-- An element with coordinates lies in `Risch.GC.K.OC C`. -/
lemma mem_OC_of_inRK {z : FF C} {b : Fin C.n → K[X]} (hz : InRK C z b) : z ∈ Risch.GC.K.OC C := by
  rw [hz]
  refine Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · rw [← IsScalarTower.algebraMap_apply]; exact Subalgebra.algebraMap_mem _ _
  · exact Risch.GC.K.isIntegral_yF C

/-- **D-S2 at a finite place**, without `gcd(n, deg f) = 1` (ADR 0060 S4: the K1 texts allow a
constant `f`). The norm of a nonzero `Σ bₖ yᵏ` is nonzero because `Yⁿ − f` is prime over `K[x]`. -/
theorem ordK_bridge_finσ_gen (σ : K →+* PadicAlgCl p) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (ξ η : 𝕂) (hP : OverPlσ σ C f (.inl v) (some (ξ, η)))
    (z : FF C) (b : Fin C.n → Polynomial K) (hz : InRK C z b) (hz0 : z ≠ 0) :
    G5.ordK C.n (toKKσ σ (CPolynomial.toPoly f)) (fun k => toKKσ σ (b k)) (some (ξ, η)) =
      ((-(WithZero.log (Risch.GC.K.Place.val C (.inl v) z)) : ℤ) : WithTop ℤ) := by
  classical
  have hn2 : 2 ≤ C.n := two_le_n_of_superFK hf
  have hnK : (C.n : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set fP := CPolynomial.toPoly f
  set F := toKKσ σ fP
  have hon : η ^ C.n = F.eval ξ := by
    show _ = (fP.map (σ)).eval ξ
    rw [hP.1, eval_map]
  have hfP0 : fP ≠ 0 := by
    intro h0
    have h0' : f = 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff _).mp h0
    rw [h0', mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgw
    exact zero_ne_one hgw
  have hBK : toKKσ σ (CPolynomial.toPoly gw.s) * F +
      toKKσ σ (CPolynomial.toPoly gw.t) * derivative F = 1 := by
    have := congrArg (toKKσ σ) (bezout_toPolyK hgw)
    simp only [toKKσ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at this
    rwa [← derivative_map] at this
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (σ).injective).2 hfP0
  -- `Yⁿ − f` is prime over `K[x]`, so nonzero norms
  have hprime : Prime ((X : (K[X])[X]) ^ C.n - Polynomial.C fP) := by
    have hirr : Irreducible C.toPoly :=
      (Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K) (Risch.GC.K.toPoly_monic C)).2
        (Fact.out : Irreducible C.toPolyK)
    rw [toPoly_of_superFK C hf] at hirr
    exact hirr.prime
  have hNne : ∀ c : Fin C.n → K[X], c ≠ 0 → G5.nrmK C.n F (fun k => toKKσ σ (c k)) ≠ 0 := by
    intro c hc
    have hNK : G5.nrmK C.n F (fun k => toKKσ σ (c k)) = toKKσ σ (G5.nrmK C.n fP c) := by
      rw [G5.nrmK, G5.nrmK, G5.mulMatK_eq, G5.mulMatK_eq]
      conv_rhs => rw [toKKσ, ← coe_mapRingHom, RingHom.map_det, G5.map_mulMatG]
      rfl
    rw [hNK]
    exact (Polynomial.map_ne_zero_iff (σ).injective).2 (G5.nrmK_ne_zero_of_prime C.n fP hprime c hc)
  -- coordinates on `Risch.GC.K.OC C`
  set co : Risch.GC.K.OC C → (Fin C.n → K[X]) := fun a => Classical.choose (exists_inR_OCK C hf gw hgw a)
  have hco : ∀ a : Risch.GC.K.OC C, InRK C (a : FF C) (co a) := fun a =>
    Classical.choose_spec (exists_inR_OCK C hf gw hgw a)
  have hco0 : ∀ a : Risch.GC.K.OC C, a ≠ 0 → co a ≠ 0 := by
    intro a ha h0
    apply ha
    have := hco a
    rw [h0] at this
    have h2 : (a : FF C) = 0 := by rw [this]; unfold InRK at *; simp
    exact Subtype.ext h2
  set ordP : (Fin C.n → K[X]) → WithTop ℤ := fun c =>
    G5.ordK C.n F (fun k => toKKσ σ (c k)) (some (ξ, η))
  set φ : Risch.GC.K.OC C → ℤ := fun a => (ordP (co a)).untopD 0
  have hφ : ∀ a : Risch.GC.K.OC C, a ≠ 0 → ordP (co a) = ((φ a : ℤ) : WithTop ℤ) := by
    intro a ha
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1
      (G5.ordK_ne_top_aff C.n hnK F _ (hNne _ (hco0 a ha)) ξ η hon)
    have hx' : ordP (co a) = (x : WithTop ℤ) := hx.symm
    simp only [φ]
    rw [hx', WithTop.untopD_coe]
  -- additivity
  have hmul : ∀ a b : Risch.GC.K.OC C, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b := by
    intro a b ha hb
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hrep := isProdRep_toKKσ σ (isProdRep_of_inRK C hf (hco a) (hco b)
      (by rw [← Subalgebra.coe_mul]; exact hco (a * b)))
    have h := G5.ordK_mul C.n hnK F hF0 _ _ _ hrep (some (ξ, η)) hon
    have h' : ordP (co (a * b)) = ordP (co a) + ordP (co b) := h
    rw [hφ _ hab, hφ _ ha, hφ _ hb, ← WithTop.coe_add] at h'
    exact WithTop.coe_injective h'
  -- the kernel of evaluation at `P` is `v`
  have hcoadd : ∀ a b : Risch.GC.K.OC C, co (a + b) = co a + co b := fun a b =>
    inR_uniqueK C hf (hco (a + b)) (by rw [Subalgebra.coe_add]; exact inR_addK C (hco a) (hco b))
  have hev_mul : ∀ a b : Risch.GC.K.OC C, evKσ σ (co (a * b)) ξ η =
      evKσ σ (co a) ξ η * evKσ σ (co b) ξ η := fun a b =>
    evKσ_prod σ (isProdRep_of_inRK C hf (hco a) (hco b) (by rw [← Subalgebra.coe_mul]; exact hco (a * b)))
      ξ η hon
  set I : Ideal (Risch.GC.K.OC C) :=
    { carrier := {a | evKσ σ (co a) ξ η = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *; rw [hcoadd, evKσ_add, ha, hb, add_zero]
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        have : co 0 = 0 := inR_uniqueK C hf (hco 0) (by rw [ZeroMemClass.coe_zero]; exact inR_zeroK C)
        rw [this]; simp [evKσ]
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq, smul_eq_mul] at *; rw [hev_mul, ha, mul_zero] }
  have hmemI : ∀ a : Risch.GC.K.OC C, a ∈ I ↔ evKσ σ (co a) ξ η = 0 := fun a => Iff.rfl
  have hvI : v.asIdeal ≤ I := by
    intro a ha
    rw [hmemI]
    refine hP.2 (a : FF C) (co a) (hco a) ?_
    show v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) a) < 1
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact ha
  have hn1 : 0 < C.n := by omega
  have hco_poly : ∀ q : K[X], co (algebraMap K[X] (Risch.GC.K.OC C) q) = G5.polyB C.n q := fun q =>
    inR_uniqueK C hf (hco _) (inR_polyBK C q)
  have hItop : I ≠ ⊤ := by
    intro h
    have h1 : (1 : Risch.GC.K.OC C) ∈ I := h ▸ Submodule.mem_top
    rw [hmemI, show (1 : Risch.GC.K.OC C) = algebraMap K[X] (Risch.GC.K.OC C) 1 from (map_one _).symm, hco_poly,
      evKσ_polyB σ hn1, toKKσ, Polynomial.map_one, eval_one] at h1
    exact one_ne_zero h1
  have hIv : I = v.asIdeal := (v.isMaximal.eq_of_le hItop hvI).symm
  have hzero : ∀ a : Risch.GC.K.OC C, a ≠ 0 → a ∉ v.asIdeal → φ a = 0 := by
    intro a ha hav
    have hev : evKσ σ (co a) ξ η ≠ 0 := fun h => hav (hIv ▸ (hmemI a).2 h)
    have hnp : ¬ 0 < ordP (co a) := fun h =>
      hev (by
        rw [evKσ_eq_sumσ]; exact (G5.ordK_pos_iff C.n hnK F _ (hNne _ (hco0 a ha)) ξ η hon).1 h)
    have h0 : ordP (co a) = 0 := le_antisymm (not_lt.1 hnp) (G5.ordK_nonneg_aff _ _ _ _ _)
    rw [hφ a ha] at h0
    exact WithTop.coe_eq_zero.1 h0
  have hpos : ∀ a : Risch.GC.K.OC C, a ≠ 0 → a ∈ v.asIdeal → 0 < φ a := by
    intro a ha hav
    have hev : evKσ σ (co a) ξ η = 0 := (hmemI a).1 (hIv ▸ hav)
    have : 0 < ordP (co a) := (G5.ordK_pos_iff C.n hnK F _ (hNne _ (hco0 a ha)) ξ η hon).2
      (by rw [← evKσ_eq_sumσ]; exact hev)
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
  have heq := G5.eq_mul_ordV v φ hmul hzero hϖ hϖ2
  -- `φ(ϖ) = 1`, through an element `u ∈ v` with `φ(u) ≤ ord_v(u)`
  have he : φ ϖ = 1 := by
    have he1 : 1 ≤ φ ϖ := hpos ϖ hϖ0 hϖ
    obtain ⟨u, hu0, huv, hule⟩ : ∃ u : Risch.GC.K.OC C, u ≠ 0 ∧ u ∈ v.asIdeal ∧ φ u ≤ G5.ordInt v u := by
      by_cases hη : η = 0
      · -- `u = f(x) = yⁿ ∈ vⁿ`, `φ(u) = C.n`
        set u := algebraMap K[X] (Risch.GC.K.OC C) fP
        have hu0 : u ≠ 0 := fun h => by
          have := (Risch.GC.K.algebraMap_OC_injective C) (h.trans (map_zero _).symm)
          exact hfP0 this
        set yO : Risch.GC.K.OC C := ⟨yF C, Risch.GC.K.isIntegral_yF C⟩
        have hyn : yO ^ C.n = u := Subtype.ext (by
          rw [SubmonoidClass.coe_pow]
          show yF C ^ C.n = algebraMap K[X] (FF C) fP
          exact yF_pow_nK C hf)
        have hyv : yO ∈ v.asIdeal := by
          rw [← hIv, hmemI]
          have hcoy : co yO = fun k : Fin C.n => if (k : ℕ) = 1 then (1 : K[X]) else 0 :=
            inR_uniqueK C hf (hco yO) (by
              unfold InRK
              rw [Finset.sum_eq_single ⟨1, by omega⟩]
              · simp only [if_true, map_one, pow_one, one_mul]; rfl
              · intro k _ hk
                have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
                simp only [this, if_false, map_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h)
          rw [hcoy, evKσ, Finset.sum_eq_single ⟨1, by omega⟩]
          · simp [hη]
          · intro k _ hk
            have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
            simp [this]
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
          rw [hco_poly, toKKσ_polyB, G5.ordK_polyB C.n hnK F _ hF0 ξ η, if_pos hη, hm, mul_one] at this
          exact (WithTop.coe_injective this).symm
        rw [h1]; exact (G5.ordInt_ge_iff v hu0 C.n).2 huvn
      · -- `u = π(x)`, `π` of least degree over `K` with root `ξ`, `φ(u) = 1`
        have hint : IsIntegral K[X] ϖ := integralClosure.isIntegral ϖ
        have hund := Ideal.under_ne_bot_of_integral_mem hϖ0 hϖ hint
        obtain ⟨q, hqv, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hund
        have hqev : (toKKσ σ q).eval ξ = 0 := by
          have := (hmemI _).1 (hIv ▸ hqv)
          rwa [hco_poly, evKσ_polyB σ hn1] at this
        -- `π`: a nonzero polynomial over `K` of least degree with `ξ` a root of `π.map (σ)`
        -- (irreducible; no `K`-algebra structure on `𝕂`, D-3)
        have hexd : ∃ d : ℕ, ∃ r : K[X], r ≠ 0 ∧ r.natDegree = d ∧ (toKKσ σ r).eval ξ = 0 :=
          ⟨_, q, hq0, rfl, hqev⟩
        obtain ⟨π, hπ0, hπd, hπξ⟩ := Nat.find_spec hexd
        have hπmin : ∀ r : K[X], r ≠ 0 → (toKKσ σ r).eval ξ = 0 → Nat.find hexd ≤ r.natDegree :=
          fun r hr hrξ => Nat.find_min' hexd ⟨r, hr, rfl, hrξ⟩
        have hπirr : Irreducible π := by
          have hπpos : 0 < π.natDegree := by
            rcases Nat.eq_zero_or_pos π.natDegree with h0 | h0
            · exfalso
              rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hπξ hπ0
              rw [toKKσ, Polynomial.map_C, eval_C, map_eq_zero_iff _ (σ).injective] at hπξ
              exact hπ0 (by rw [hπξ, Polynomial.C_0])
            · exact h0
          refine ⟨fun hu => by
            have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a c hac => ?_⟩
          have ha0 : a ≠ 0 := fun h => hπ0 (by rw [hac, h, zero_mul])
          have hc0 : c ≠ 0 := fun h => hπ0 (by rw [hac, h, mul_zero])
          have hdeg := Polynomial.natDegree_mul ha0 hc0
          rw [← hac] at hdeg
          have hev : (toKKσ σ a).eval ξ * (toKKσ σ c).eval ξ = 0 := by
            rw [← eval_mul, toKKσ, toKKσ, ← Polynomial.map_mul, ← hac]; exact hπξ
          by_contra hnu
          simp only [not_or] at hnu
          have hadeg : 0 < a.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2
            (Polynomial.degree_pos_of_ne_zero_of_nonunit ha0 hnu.1)
          have hcdeg : 0 < c.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2
            (Polynomial.degree_pos_of_ne_zero_of_nonunit hc0 hnu.2)
          rcases mul_eq_zero.1 hev with h | h
          · have := hπmin a ha0 h; omega
          · have := hπmin c hc0 h; omega
        set u := algebraMap K[X] (Risch.GC.K.OC C) π
        have hu0 : u ≠ 0 := fun h =>
          hπ0 ((Risch.GC.K.algebraMap_OC_injective C) (h.trans (map_zero _).symm))
        have huv : u ∈ v.asIdeal := by
          rw [← hIv, hmemI, hco_poly, evKσ_polyB σ hn1]; exact hπξ
        refine ⟨u, hu0, huv, ?_⟩
        have h1 : φ u = 1 := by
          have hπK0 : toKKσ σ π ≠ 0 := (Polynomial.map_ne_zero_iff (σ).injective).2 hπ0
          have hm : (toKKσ σ π).rootMultiplicity ξ = 1 := by
            have hsep : (toKKσ σ π).Separable := hπirr.separable.map
            exact le_antisymm (rootMultiplicity_le_one_of_separable hsep ξ)
              ((rootMultiplicity_pos hπK0).2 hπξ)
          have := hφ u hu0
          simp only [ordP] at this
          rw [hco_poly, toKKσ_polyB, G5.ordK_polyB C.n hnK F _ hπK0 ξ η, if_neg hη, hm] at this
          exact (WithTop.coe_injective this).symm
        rw [h1]
        have := (G5.ordInt_ge_iff v hu0 1).2 (by rw [pow_one]; exact huv)
        exact_mod_cast this
    have h2 := heq u hu0
    have h3 : 1 ≤ G5.ordInt v u := by
      have := (G5.ordInt_ge_iff v hu0 1).2 (by rw [pow_one]; exact huv); exact_mod_cast this
    nlinarith
  -- conclusion
  set a : Risch.GC.K.OC C := ⟨z, mem_OC_of_inRK C hz⟩
  have ha0 : a ≠ 0 := fun h => hz0 (congrArg Subtype.val h)
  have hcoa : co a = b := inR_uniqueK C hf (hco a) hz
  have hval : -(WithZero.log (Risch.GC.K.Place.val C (.inl v) z)) = G5.ordInt v a := by
    show -(WithZero.log (v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) a))) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap]; rfl
  rw [hval, ← hcoa]
  show ordP (co a) = _
  rw [hφ a ha0, heq a ha0, he, one_mul]

set_option linter.unusedVariables false in
/-- **D-S2 at a finite place.** -/
theorem ordK_bridge_finσ (σ : K →+* PadicAlgCl p) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (ξ η : 𝕂) (hP : OverPlσ σ C f (.inl v) (some (ξ, η)))
    (z : FF C) (b : Fin C.n → Polynomial K) (hz : InRK C z b) (hz0 : z ≠ 0) :
    G5.ordK C.n (toKKσ σ (CPolynomial.toPoly f)) (fun k => toKKσ σ (b k)) (some (ξ, η)) =
      ((-(WithZero.log (Risch.GC.K.Place.val C (.inl v) z)) : ℤ) : WithTop ℤ) :=
  ordK_bridge_finσ_gen C σ f hf gw hgw v ξ η hP z b hz hz0

end Bridge

end Risch.G5.K
