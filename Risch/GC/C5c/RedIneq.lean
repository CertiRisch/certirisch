import Risch.GC.C5c.RedLattice

/-!
# ADR 0065 C5c-3: the inequality `div ā ≤ redDiv(div a)` (§19.21, step 1)

Generic Dedekind counting (`count_le_of_prod_le`): if `Π Iᵢ^{kᵢ} ⊆ J` with all `Iᵢ ≠ 0` and `J ≠ 0`, then every prime
occurs in `J` at most `Σ kᵢ·(its multiplicity in Iᵢ)` times.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open UniqueFactorizationMonoid

section Count

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

lemma normalizedFactors_prod_pow {ι : Type*} (s : Finset ι) (I : ι → Ideal R) (k : ι → ℕ) (hI : ∀ i ∈ s, I i ≠ ⊥) :
    normalizedFactors (∏ i ∈ s, I i ^ k i) = ∑ i ∈ s, k i • normalizedFactors (I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [-Ideal.one_eq_top]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, I i ≠ ⊥ := fun i hi => hI i (Finset.mem_insert_of_mem hi)
    have ha0 : I a ^ k a ≠ 0 := pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact hI a (Finset.mem_insert_self a s))
    have hs0 : ∏ i ∈ s, I i ^ k i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact hs i hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, normalizedFactors_mul ha0 hs0, normalizedFactors_pow, ih hs]

/-- **Counting from a product inclusion.** -/
lemma count_le_of_prod_le {ι : Type*} (s : Finset ι) (I : ι → Ideal R) (k : ι → ℕ) (hI : ∀ i ∈ s, I i ≠ ⊥)
    (J : Ideal R) (hJ : J ≠ ⊥) (h : ∏ i ∈ s, I i ^ k i ≤ J) (Q : Ideal R) :
    Multiset.count Q (normalizedFactors J) ≤ ∑ i ∈ s, k i * Multiset.count Q (normalizedFactors (I i)) := by
  classical
  have h0 : ∏ i ∈ s, I i ^ k i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact hI i hi)
  have hdvd : J ∣ ∏ i ∈ s, I i ^ k i := Ideal.dvd_iff_le.2 h
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (by rwa [Ne, Ideal.zero_eq_bot]) h0).1 hdvd
  have := Multiset.count_le_of_le Q hle
  rw [normalizedFactors_prod_pow s I k hI, Multiset.count_sum'] at this
  simpa only [Multiset.count_nsmul, smul_eq_mul] using this

end Count

/-! ## The affine chart's setup from `checkAccept` and `goodRedC` -/

section Setup

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

lemma m3_eq_of_m {K : Type} [Field K] {c c' : MaxCert K} (h : c.m = c'.m) (i j k : ℕ) : m3 c i j k = m3 c' i j k := by
  simp only [m3, h]

lemma IntP_m3 {c : MaxCert ℚ} (hm : I3 q c.m) (i j k : ℕ) : IntP q (tp (m3 c i j k)) :=
  fun n => coeff_mem_of_PI q (m3_mem q hm i j k) n

/-- **The reduced certificate**: `C̄` is accepted with a certificate whose table is the reduction of `mc`'s. -/
theorem red_cert (hg : goodRedC q C B mc Bi mci δ = true) :
    ∃ mc' : MaxCert (Kbar q), (∃ mci' : MaxCert (Kbar q),
      AC.checkAccept (redCurve q C) (redBasis q B) mc' (redBasis q Bi) mci' δ = true) ∧
      ∀ i j k : ℕ, tp (m3 mc' i j k) = redK q (tp (m3 mc i j k)) := by
  have hI := goodRedC_integral q hg
  unfold goodRedC at hg
  rcases hC : redC q C with _ | C' <;> rcases hB : redB q B with _ | B' <;> rcases hmc : redMC q mc with _ | mc'' <;>
    rcases hBi : redB q Bi with _ | Bi' <;> rcases hmci : redMC q mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at hg
  have hm'' : mc''.m = rc3 q mc.m := by
    have := redMC_m q hmc
    rw [redM3_eq q hI.2.2.2.1] at this
    exact (Option.some.inj this).symm
  refine ⟨CM.mapMC (algebraMap (ZMod q) (Kbar q)) mc'', ⟨CM.mapMC (algebraMap (ZMod q) (Kbar q)) mci', ?_⟩, ?_⟩
  · simp only [redCurve, redBasis, hC, hB, hBi]
    rw [AC.checkAccept_map]; exact hg
  · intro i j k
    rw [CM.m3_map, m3_eq_of_m (c' := rcMC q mc) (by rw [hm'']; rfl), m3_rc, tp_pm_rc]

end Setup

/-! ## The affine inequality -/

section Aff

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

lemma latK_eq_LamK (c : Fin C.n → ℤ[X]) :
    latK q C B c = LamK C Cb (redBasis q B) (fun i => Polynomial.mapRingHom (Int.castRingHom ℚ) (c i)) := by
  unfold latK LamK
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [redK_intCast]

lemma latQ_isIntegral (hA : AC.checkAccept C B mc Bi mci δ = true) (c : Fin C.n → ℤ[X]) :
    IsIntegral ℚ[X] (latQ C B c) := by
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (isIntegral_of_checkMaxAt hmax.1.1 i)

/-- (A) `redIdeal ⊆ spI`. -/
lemma redIdeal_le_spI (hA : AC.checkAccept C B mc Bi mci δ = true) (v : HeightOneSpectrum (K.OC C)) :
    redIdeal q C B (.inl v) ≤ spI q C B Cb (redBasis q B) v.asIdeal := by
  rw [redIdeal, Ideal.span_le]
  rintro u ⟨c, hval, hu⟩
  refine Submodule.subset_span ⟨fun i => Polynomial.mapRingHom (Int.castRingHom ℚ) (c i), fun i => IntP_intCast _,
    ⟨⟨latQ C B c, latQ_isIntegral hA c⟩, ?_, rfl⟩, by rw [hu, latK_eq_LamK]⟩
  exact (v.valuation_lt_one_iff_mem _).1 hval

/-- (C) `factorsFin` at a finite place is the multiplicity. -/
lemma factorsFin_inl_apply {T : Type} [Field T] [DecidableEq T] {D : Curve T} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (K.OC D)) (w : HeightOneSpectrum (K.OC D)) :
    factorsFin D J (.inl w) = Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors J) := by
  classical
  unfold factorsFin
  have hpr : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors J, Q.IsPrime ∧ Q ≠ ⊥ := fun Q hQ => by
    have := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    exact ⟨Ideal.isPrime_of_prime this, this.ne_zero⟩
  generalize UniqueFactorizationMonoid.normalizedFactors J = M at hpr ⊢
  induction M using Multiset.induction_on with
  | empty => simp
  | cons Q M ih =>
    have hQ := hpr Q (Multiset.mem_cons_self Q M)
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih fun Q' hQ' => hpr Q' (Multiset.mem_cons_of_mem hQ'),
      Multiset.count_cons, dif_pos hQ]
    by_cases h : w.asIdeal = Q
    · subst h; rw [if_pos rfl, Finsupp.single_eq_same]; push_cast; ring
    · rw [if_neg h, add_zero]
      have : (Finsupp.single (Sum.inl (⟨Q, hQ.1, hQ.2⟩ : HeightOneSpectrum (K.OC D)) : K.Place D) (1 : ℤ))
          (Sum.inl w) = 0 :=
        Finsupp.single_apply_eq_zero.2 fun h' => absurd (congrArg HeightOneSpectrum.asIdeal (Sum.inl_injective h')) h
      rw [this, zero_add]

/-- (B) `redIdeal` of a finite place is not `0`: a primitive integer polynomial in `x` vanishes there. -/
lemma redIdeal_ne_bot (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (K.OC C)) : redIdeal q C B (.inl v) ≠ ⊥ := by
  classical
  have hn := n_pos_of_acceptF hA
  have hnr : 0 < (redCurve q C).n := by rw [redCurve_n q C hg]; exact hn
  obtain ⟨mc', mci', hA'⟩ := accept_red q C hg
  set μ : ℚ[X] := genUnder v.asIdeal
  have hμ0 : μ ≠ 0 := genUnder_ne_zero v.asIdeal v.ne_bot
  have hμmem : μ ∈ v.asIdeal.under ℚ[X] := by rw [← span_genUnder]; exact Ideal.mem_span_singleton_self _
  obtain ⟨b, hb, hgb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) μ
  set g := IsLocalization.integerNormalization (nonZeroDivisors ℤ) μ
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hgb
    exact smul_ne_zero (by exact_mod_cast hb0) hμ0 hgb.symm
  set f := g.primPart
  have hc0 : g.content ≠ 0 := by rwa [Ne, Polynomial.content_eq_zero_iff]
  have h1 : Polynomial.C (algebraMap ℤ ℚ g.content) * f.map (algebraMap ℤ ℚ) = b • μ := by
    rw [← hgb, ← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart]
  have hcq : algebraMap ℤ ℚ g.content ≠ 0 := by simpa using hc0
  have hprime : (v.asIdeal.under ℚ[X]).IsPrime := Ideal.IsPrime.under ℚ[X] v.asIdeal
  have hfmem : f.map (algebraMap ℤ ℚ) ∈ v.asIdeal.under ℚ[X] := by
    have hbμ : b • μ ∈ v.asIdeal.under ℚ[X] := zsmul_mem hμmem b
    rw [← h1] at hbμ
    refine (hprime.mem_or_mem hbμ).resolve_left fun hC => hprime.ne_top ?_
    exact Ideal.eq_top_of_isUnit_mem _ hC (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hcq))
  have hfprim := Polynomial.isPrimitive_primPart g
  have hfK : Polynomial.mapRingHom (Int.castRingHom (Kbar q)) f ≠ 0 := by
    intro h0
    have hZ : f.map (Int.castRingHom (ZMod q)) = 0 := by
      have : (f.map (Int.castRingHom (ZMod q))).map (algebraMap (ZMod q) (Kbar q)) = 0 := by
        rw [Polynomial.map_map]; convert h0 using 2; ext; simp
      exact Polynomial.map_injective _ (algebraMap (ZMod q) (Kbar q)).injective (by rw [this, Polynomial.map_zero])
    have hdvd : Polynomial.C (q : ℤ) ∣ f := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by
      have := congrArg (Polynomial.coeff · i) hZ
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 this
    have := hfprim (q : ℤ) hdvd
    rw [Int.isUnit_iff] at this
    have hq2 := (Fact.out : q.Prime).two_le
    omega
  let c : Fin C.n → ℤ[X] := fun i => if (i : ℕ) = 0 then f else 0
  have hQ : latQ C B c = algebraMap ℚ[X] (FF C) (f.map (algebraMap ℤ ℚ)) := by
    rw [latQ, Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [c, if_pos rfl, elemR_zero_of_accept hA, mul_one, Polynomial.coe_mapRingHom]; rfl
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [c, if_neg this, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK : latK q C B c = algebraMap (Kbar q)[X] (FF Cb) (Polynomial.mapRingHom (Int.castRingHom (Kbar q)) f) := by
    rw [latK, Finset.sum_eq_single ⟨0, hn⟩]
    · rw [dif_pos hnr]
      simp only [c, if_pos rfl]
      rw [show (⟨0, hnr⟩ : Fin (redCurve q C).n) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, elemR_zero_of_accept hA',
        mul_one]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [c, if_neg this, map_zero, zero_mul, dite_eq_ite, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro hbot
  have hmem : (⟨latK q C B c, by rw [hK]; exact isIntegral_algebraMap⟩ : K.OC Cb) ∈ redIdeal q C B (.inl v) := by
    refine Submodule.subset_span ⟨c, ?_, rfl⟩
    rw [hQ]
    change v.valuation (FF C) _ < 1
    rw [IsScalarTower.algebraMap_apply ℚ[X] (K.OC C) (FF C)]
    exact (v.valuation_lt_one_iff_mem _).2 hfmem
  rw [hbot, Ideal.mem_bot] at hmem
  have := congrArg Subtype.val hmem
  simp only [ZeroMemClass.coe_zero] at this
  rw [hK] at this
  exact hfK ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (Kbar q)[X] (FF Cb))).1 this)

lemma prod_pow_mono {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι) (I J : ι → Ideal R) (k : ι → ℕ)
    (h : ∀ i ∈ s, I i ≤ J i) : ∏ i ∈ s, I i ^ k i ≤ ∏ i ∈ s, J i ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (Ideal.pow_right_mono (h a (Finset.mem_insert_self a s)) _)
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma prod_le_prod {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι) (I J : ι → Ideal R)
    (h : ∀ i ∈ s, I i ≤ J i) : ∏ i ∈ s, I i ≤ ∏ i ∈ s, J i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The divisor of an integral element is effective on the finite places. -/
lemma divOf_inl_nonneg {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] {a : K.OC D} (ha0 : (a : FF D) ≠ 0)
    (v : HeightOneSpectrum (K.OC D)) : 0 ≤ divOf D (a : FF D) ha0 (.inl v) := by
  have h := val_divOf ha0 (.inl v)
  have hle : K.Place.val D (.inl v) (a : FF D) ≤ 1 := v.valuation_le_one a
  rw [h, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  omega

/-- `Π v^{ord_v a} ⊆ a·O` over any finite set of places containing the zeros of `a`. -/
lemma prod_le_span {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] {a : K.OC D} (ha0 : (a : FF D) ≠ 0)
    (T : Finset (HeightOneSpectrum (K.OC D))) (hT : ∀ v, v ∉ T → divOf D (a : FF D) ha0 (.inl v) = 0) :
    ∏ v ∈ T, v.asIdeal ^ (divOf D (a : FF D) ha0 (.inl v)).toNat ≤ Ideal.span {a} := by
  intro y hy
  have hyv : ∀ v ∈ T, y ∈ v.asIdeal ^ (divOf D (a : FF D) ha0 (.inl v)).toNat := fun v hv =>
    (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hy
  have hval : ∀ v : HeightOneSpectrum (K.OC D), v.valuation (FF D) ((y : FF D) / a) ≤ 1 := fun v => by
    have hva := val_divOf ha0 (.inl v)
    change v.valuation (FF D) (a : FF D) = _ at hva
    have hk := divOf_inl_nonneg ha0 v
    rw [map_div₀, hva]
    by_cases hv : v ∈ T
    · have h1 := (v.intValuation_le_pow_iff_mem y _).2 (hyv v hv)
      rw [Int.toNat_of_nonneg hk] at h1
      change v.valuation (FF D) (algebraMap (K.OC D) (FF D) y) / _ ≤ 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, div_le_one₀ (zero_lt_iff.2 WithZero.exp_ne_zero)]
      exact h1
    · rw [hT v hv, neg_zero, WithZero.exp_zero, div_one]
      exact v.valuation_le_one y
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF D) _ hval
  rw [Ideal.mem_span_singleton']
  refine ⟨z, Subtype.ext ?_⟩
  change (z : FF D) * (a : FF D) = y
  have : (z : FF D) = (y : FF D) / a := hz
  rw [this, div_mul_cancel₀ _ ha0]

/-- **The affine inequality** (§19.21, step 1): `ord_{w̄}(ā) ≤ redDiv(div a)(w̄)` at every finite place `w̄` of `C̄`,
for `a` in the lattice with `ā ≠ 0`. -/
theorem div_le_redDiv_aff (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    {a : K.OC C} (ha0 : (a : FF C) ≠ 0) {u : Fin C.n → ℚ[X]} (hu : ∀ i, IntP q (u i))
    (hua : (a : FF C) = LamF C B u) {a' : K.OC Cb} (ha' : (a' : FF Cb) = LamK C Cb (redBasis q B) u)
    (ha'0 : (a' : FF Cb) ≠ 0) (w : HeightOneSpectrum (K.OC Cb)) :
    divOf Cb (a' : FF Cb) ha'0 (.inl w) ≤ redDiv q C B Bi (divOf C (a : FF C) ha0) (.inl w) := by
  classical
  obtain ⟨mc', ⟨mci', hA'⟩, hm⟩ := red_cert q hg
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  have hmax' := accept_checkMax hA'
  simp only [checkMax, Bool.and_eq_true] at hmax'
  have hf := KR.checkMaxAt_basis hmax.1.1
  have hf' := KR.checkMaxAt_basis hmax'.1.1
  have hn := redCurve_n q C hg
  have hI := IntP_m3 q (goodRedC_integral q hg).2.2.2.1
  have hnC := n_pos_of_acceptF hA
  have h1 : ∃ v : Fin C.n → ℚ[X], (∀ i, IntP q (v i)) ∧ LamF C B v = 1 ∧ LamK C Cb (redBasis q B) v = 1 := by
    refine ⟨fun i => if (i : ℕ) = 0 then 1 else 0, fun i => by
      dsimp only
      split_ifs
      · intro k; rw [Polynomial.coeff_one]; split_ifs
        · exact (Zq q).one_mem
        · exact (Zq q).zero_mem
      · exact IntP_zero, ?_, ?_⟩
    · rw [LamF, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
        rw [if_neg (fun h => hi (Fin.ext h)), map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos rfl, map_one, one_mul, elemR_zero_of_accept hA]
    · rw [LamK_eq hn, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
        rw [if_neg (fun h => hi (Fin.ext h)), redK_zero, map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos rfl, show redK q 1 = 1 by simpa using redK_intCast (q := q) 1, map_one, one_mul]
      exact elemR_zero_of_accept hA'
  have hspan : ∀ y : K.OC C, (y : FF C) ∈ Submodule.span ℚ[X] (Set.range (B.elemR C)) := fun y => by
    have := KR.span_eq_integralClosure_red' C B mc (accept_checkMax hA)
    rw [OrderBasis.spanR] at this
    rw [this]; exact y.2
  set E := divOf C (a : FF C) ha0
  set T : Finset (HeightOneSpectrum (K.OC C)) := E.support.preimage Sum.inl Sum.inl_injective.injOn
  set k : HeightOneSpectrum (K.OC C) → ℕ := fun v => (E (.inl v)).toNat
  have hT : ∀ v, v ∉ T → E (.inl v) = 0 := fun v hv => by
    by_contra h; exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
  -- the inclusion
  have hincl : ∏ v ∈ T, redIdeal q C B (.inl v) ^ k v ≤ Ideal.span {a'} := by
    calc ∏ v ∈ T, redIdeal q C B (.inl v) ^ k v
        ≤ ∏ v ∈ T, spI q C B Cb (redBasis q B) v.asIdeal ^ k v :=
          prod_pow_mono T _ _ k fun v _ => redIdeal_le_spI q hA v
      _ ≤ ∏ v ∈ T, spI q C B Cb (redBasis q B) (v.asIdeal ^ k v) :=
          prod_le_prod T _ _ fun v _ => spI_pow hf hf' hn hm hI h1 _ _
      _ ≤ spI q C B Cb (redBasis q B) (∏ v ∈ T, v.asIdeal ^ k v) := spI_prod hf hf' hn hm hI h1 _ _
      _ ≤ spI q C B Cb (redBasis q B) (Ideal.span {a}) := spI_mono (prod_le_span ha0 T hT)
      _ ≤ Ideal.span {a'} := spI_span_le hf hf' hn hm hI hspan hu
          (fun h0 => ha'0 (by rw [ha', h0])) a hua a' ha'
  have ha'n : a' ≠ 0 := fun h => ha'0 (by rw [h]; rfl)
  have hcount := count_le_of_prod_le T (fun v => redIdeal q C B (.inl v)) k
    (fun v _ => redIdeal_ne_bot q hA hg v) (Ideal.span {a'})
    (by rwa [Ne, Ideal.span_singleton_eq_bot]) hincl w.asIdeal
  -- the two sides
  have hL : divOf Cb (a' : FF Cb) ha'0 (.inl w) =
      (Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a'})) : ℤ) := by
    rw [divOf_apply]
    change -WithZero.log (w.valuation (FF Cb) (algebraMap (K.OC Cb) (FF Cb) a')) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, Risch.G5.intValuation_eq_count w ha'n, WithZero.log_exp, neg_neg]
  have hR : redDiv q C B Bi E (.inl w) =
      ∑ v ∈ T, (k v : ℤ) * Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdeal q C B (.inl v))) := by
    rw [redDiv, Finsupp.sum_apply, Finsupp.sum]
    rw [← Finset.sum_preimage Sum.inl E.support Sum.inl_injective.injOn]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul]
      have hkv : E (.inl v) = (k v : ℤ) := (Int.toNat_of_nonneg (divOf_inl_nonneg ha0 v)).symm
      rw [hkv]
      congr 1
      simp only [redPlace, Finsupp.add_apply, factorsFin_inl_apply]
      split_ifs
      · rw [Finsupp.coe_zero, Pi.zero_apply, add_zero]
      · rw [factorsInf_inl, add_zero]
    · rintro P - hP
      rcases P with v | w'
      · exact absurd ⟨v, rfl⟩ hP
      · rw [Finsupp.smul_apply, redPlace_inr_inl, smul_zero]
  rw [hL, hR]
  exact_mod_cast hcount

end Aff

end Risch.GC.C5c
