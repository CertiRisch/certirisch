import Risch.GC.C5c.RedIneq
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedLattice

/-!
# ADR 0065 C5c-3: the inequality `div ā ≤ redDivK(div a)` (§19.21, step 1)

Generic Dedekind counting (`count_le_of_prod_le`): if `Π Iᵢ^{kᵢ} ⊆ J` with all `Iᵢ ≠ 0` and `J ≠ 0`, then every prime
occurs in `J` at most `Σ kᵢ·(its multiplicity in Iᵢ)` times.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open UniqueFactorizationMonoid

/-! ## The affine chart's setup from `checkAccept` and `goodRedCK` -/

section Setup

open CompPoly Risch Risch.GC Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
  {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

lemma IntP_m3 {c : MaxCert K} (hm : I3 qR c.m) (i j k : ℕ) : IntP hR (tp (m3 c i j k)) :=
  fun n => coeff_mem_of_PI qR (m3_mem qR hm i j k) n

include hR in
/-- **The reduced certificate**: `C̄` is accepted with a certificate whose table is the reduction of `mc`'s. -/
theorem red_cert (hg : goodRedCK R C B mc Bi mci δ = true) :
    ∃ mc' : MaxCert (Kbar R.p), (∃ mci' : MaxCert (Kbar R.p),
      AC.checkAccept (redCurveK R C) (redBasisK R B) mc' (redBasisK R Bi) mci' δ = true) ∧
      ∀ i j k : ℕ, tp (m3 mc' i j k) = redK R (tp (m3 mc i j k)) := by
  have hI := goodRedC_integral hR hg
  unfold goodRedCK at hg
  rcases hC : redCK R C with _ | C' <;> rcases hB : redBK R B with _ | B' <;> rcases hmc : redMCK R mc with _ | mc'' <;>
    rcases hBi : redBK R Bi with _ | Bi' <;> rcases hmci : redMCK R mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at hg
  have hm'' : mc''.m = rc3 qR mc.m := by
    have := redMCK_m hmc
    rw [redM3K_eq_G hR, redM3_eq qR hI.2.2.2.1] at this
    exact (Option.some.inj this).symm
  refine ⟨CM.mapMC (algebraMap (ZMod R.p) (Kbar R.p)) mc'', ⟨CM.mapMC (algebraMap (ZMod R.p) (Kbar R.p)) mci', ?_⟩, ?_⟩
  · simp only [redCurveK, redBasisK, hC, hB, hBi]
    rw [AC.checkAccept_map]; exact hg
  · intro i j k
    rw [CM.m3_map, m3_eq_of_m (c' := rcMC qR mc) (by rw [hm'']; rfl), m3_rc, tp_pm_rc]

end Setup

/-! ## The affine inequality -/

section Aff

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
  {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

local notation "Cb" => redCurveK R C

lemma latK_eq_LamK (c : Fin C.n → K[X]) : latKK R C B c = LamK C Cb (redBasisK R B) c := rfl

lemma latQ_isIntegral (hA : AC.checkAccept C B mc Bi mci δ = true) (c : Fin C.n → K[X]) :
    IsIntegral K[X] (latQK C B c) := by
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (isIntegral_of_checkMaxAt hmax.1.1 i)

/-- (A) `redIdealK ⊆ spI`. -/
lemma redIdeal_le_spI (hA : AC.checkAccept C B mc Bi mci δ = true) (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    redIdealK R C B (.inl v) ≤ spI hR C B Cb (redBasisK R B) v.asIdeal := by
  rw [redIdealK, Ideal.span_le]
  rintro u ⟨c, hint, hval, hu⟩
  refine Submodule.subset_span ⟨c, fun i k => (isInt_iff_ZS hR _).1 (hint i k),
    ⟨⟨latQK C B c, latQ_isIntegral hA c⟩, ?_, rfl⟩, by rw [hu, latK_eq_LamK]⟩
  exact (v.valuation_lt_one_iff_mem _).1 hval

/-- A nonzero polynomial over `K` has a nonzero scalar multiple with `R`-integral coefficients and nonzero
reduction (the `S`-content made a unit; over ℚ this was the primitive part over `ℤ`). -/
lemma exists_unit_content (μ : K[X]) (hμ : μ ≠ 0) :
    ∃ u : K, u ≠ 0 ∧ IntP hR (Polynomial.C u * μ) ∧ redK R (Polynomial.C u * μ) ≠ 0 := by
  classical
  have hsupp : μ.support.Nonempty := Polynomial.support_nonempty.2 hμ
  obtain ⟨j, hj, hjmax⟩ := μ.support.exists_max_image (fun i => ‖σ (μ.coeff i)‖) hsupp
  have hj0 : μ.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  have hy0 : σ (μ.coeff j) ≠ 0 := (map_ne_zero σ).2 hj0
  have hp0 : (R.p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : R.p.Prime).ne_zero
  set v := (σ (μ.coeff j)).valuation
  have hp1 : (0 : ℝ) < R.p := by linarith [one_lt_p (R := R)]
  have hpv : ‖σ ((R.p : K) ^ (-v))‖ = (R.p : ℝ) ^ v := by
    rw [map_zpow₀, norm_zpow, map_natCast, Padic.norm_p, inv_zpow', neg_neg]
  have hnj : ‖σ (μ.coeff j)‖ = (R.p : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hy0
  have hnorm1 : ‖σ ((Polynomial.C ((R.p : K) ^ (-v)) * μ).coeff j)‖ = 1 := by
    rw [Polynomial.coeff_C_mul, map_mul, norm_mul, hpv, hnj, ← zpow_add₀ hp1.ne', add_neg_cancel, zpow_zero]
  refine ⟨(R.p : K) ^ (-v), zpow_ne_zero _ hp0, ?_, ?_⟩
  · intro k
    rw [Polynomial.coeff_C_mul, mem_ZS, map_mul, norm_mul, hpv]
    by_cases hk : k ∈ μ.support
    · calc (R.p : ℝ) ^ v * ‖σ (μ.coeff k)‖ ≤ (R.p : ℝ) ^ v * ‖σ (μ.coeff j)‖ :=
            mul_le_mul_of_nonneg_left (hjmax k hk) (zpow_nonneg hp1.le _)
        _ = 1 := by rw [hnj, ← zpow_add₀ hp1.ne', add_neg_cancel, zpow_zero]
    · rw [Polynomial.notMem_support_iff.1 hk, map_zero, norm_zero, mul_zero]; exact zero_le_one
  · intro h0
    have hc := congrArg (Polynomial.coeff · j) h0
    simp only [redK, Polynomial.coeff_zero] at hc
    rw [coeff_resKbar hR, map_eq_zero_iff _ (algebraMap (ZMod R.p) (Kbar R.p)).injective] at hc
    have hmem : (Polynomial.C ((R.p : K) ^ (-v)) * μ).coeff j ∈ ZS hR := (mem_ZS hR).2 hnorm1.le
    have hlt := (σS_eq_zero_iff hR ⟨_, hmem⟩).1 (by rw [← res_eq_σS hR ⟨_, hmem⟩]; exact hc)
    change ‖σ ((Polynomial.C ((R.p : K) ^ (-v)) * μ).coeff j)‖ < 1 at hlt
    rw [hnorm1] at hlt
    exact lt_irrefl _ hlt

include hR in
/-- (B) `redIdealK` of a finite place is not `0`: a polynomial in `x` with a unit `S`-content vanishes there. -/
lemma redIdeal_ne_bot (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) : redIdealK R C B (.inl v) ≠ ⊥ := by
  classical
  have hn := n_pos_of_acceptF hA
  have hnr : 0 < (redCurveK R C).n := by rw [redCurveK_n R C hg]; exact hn
  obtain ⟨mc', mci', hA'⟩ := accept_red R C hg
  set μ : K[X] := genUnder v.asIdeal
  have hμ0 : μ ≠ 0 := genUnder_ne_zero v.asIdeal v.ne_bot
  have hμmem : μ ∈ v.asIdeal.under K[X] := by rw [← span_genUnder]; exact Ideal.mem_span_singleton_self _
  obtain ⟨u, -, hint, hred⟩ := exists_unit_content hR μ hμ0
  set f := Polynomial.C u * μ
  have hfmem : f ∈ v.asIdeal.under K[X] := Ideal.mul_mem_left _ _ hμmem
  let c : Fin C.n → K[X] := fun i => if (i : ℕ) = 0 then f else 0
  have hQ : latQK C B c = algebraMap K[X] (FF C) f := by
    rw [latQK, Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [c, if_pos rfl, elemR_zero_of_accept hA, mul_one]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [c, if_neg this, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK : latKK R C B c = algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R f) := by
    rw [latKK, Finset.sum_eq_single ⟨0, hn⟩]
    · rw [dif_pos hnr]
      simp only [c, if_pos rfl]
      rw [show (⟨0, hnr⟩ : Fin (redCurveK R C).n) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, elemR_zero_of_accept hA',
        mul_one]; rfl
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      have h0 : resKbar R (0 : K[X]) = 0 := redK_zero hR
      simp only [c, if_neg this, h0, map_zero, zero_mul, dite_eq_ite, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hintK : IntK R c := fun i k => by
    rw [isInt_iff_ZS hR]
    by_cases hi : (i : ℕ) = 0
    · simp only [c, if_pos hi]; exact hint k
    · simp only [c, if_neg hi, Polynomial.coeff_zero]; exact (ZS hR).zero_mem
  intro hbot
  have hmem : (⟨latKK R C B c, by rw [hK]; exact isIntegral_algebraMap⟩ : Risch.GC.K.OC (redCurveK R C)) ∈
      redIdealK R C B (.inl v) := by
    refine Submodule.subset_span ⟨c, hintK, ?_, rfl⟩
    rw [hQ]
    change v.valuation (FF C) _ < 1
    rw [IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C)]
    exact (v.valuation_lt_one_iff_mem _).2 hfmem
  rw [hbot, Ideal.mem_bot] at hmem
  have := congrArg Subtype.val hmem
  simp only [ZeroMemClass.coe_zero] at this
  rw [hK] at this
  exact hred ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (Kbar R.p)[X] (FF (redCurveK R C)))).1 this)

/-- The divisor of an integral element is effective on the finite places. -/
lemma divOf_inl_nonneg {D : Curve K} [Fact (Irreducible D.toPolyK)] {a : Risch.GC.K.OC D} (ha0 : (a : FF D) ≠ 0)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) : 0 ≤ divOf D (a : FF D) ha0 (.inl v) := by
  have h := val_divOf ha0 (.inl v)
  have hle : Risch.GC.K.Place.val D (.inl v) (a : FF D) ≤ 1 := v.valuation_le_one a
  rw [h, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  omega

/-- `Π v^{ord_v a} ⊆ a·O` over any finite set of places containing the zeros of `a`. -/
lemma prod_le_span {D : Curve K} [Fact (Irreducible D.toPolyK)] {a : Risch.GC.K.OC D} (ha0 : (a : FF D) ≠ 0)
    (T : Finset (HeightOneSpectrum (Risch.GC.K.OC D))) (hT : ∀ v, v ∉ T → divOf D (a : FF D) ha0 (.inl v) = 0) :
    ∏ v ∈ T, v.asIdeal ^ (divOf D (a : FF D) ha0 (.inl v)).toNat ≤ Ideal.span {a} := by
  intro y hy
  have hyv : ∀ v ∈ T, y ∈ v.asIdeal ^ (divOf D (a : FF D) ha0 (.inl v)).toNat := fun v hv =>
    (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hy
  have hval : ∀ v : HeightOneSpectrum (Risch.GC.K.OC D), v.valuation (FF D) ((y : FF D) / a) ≤ 1 := fun v => by
    have hva := val_divOf ha0 (.inl v)
    change v.valuation (FF D) (a : FF D) = _ at hva
    have hk := divOf_inl_nonneg ha0 v
    rw [map_div₀, hva]
    by_cases hv : v ∈ T
    · have h1 := (v.intValuation_le_pow_iff_mem y _).2 (hyv v hv)
      rw [Int.toNat_of_nonneg hk] at h1
      change v.valuation (FF D) (algebraMap (Risch.GC.K.OC D) (FF D) y) / _ ≤ 1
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

include hR in
/-- **The affine inequality** (§19.21, step 1): `ord_{w̄}(ā) ≤ redDivK(div a)(w̄)` at every finite place `w̄` of `C̄`,
for `a` in the lattice with `ā ≠ 0`. -/
theorem div_le_redDiv_aff (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    {a : Risch.GC.K.OC C} (ha0 : (a : FF C) ≠ 0) {u : Fin C.n → K[X]} (hu : ∀ i, IntP hR (u i))
    (hua : (a : FF C) = LamF C B u) {a' : Risch.GC.K.OC Cb} (ha' : (a' : FF Cb) = LamK C Cb (redBasisK R B) u)
    (ha'0 : (a' : FF Cb) ≠ 0) (w : HeightOneSpectrum (Risch.GC.K.OC Cb)) :
    divOf Cb (a' : FF Cb) ha'0 (.inl w) ≤ redDivK R C B Bi (divOf C (a : FF C) ha0) (.inl w) := by
  classical
  obtain ⟨mc', ⟨mci', hA'⟩, hm⟩ := red_cert hR hg
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  have hmax' := accept_checkMax hA'
  simp only [checkMax, Bool.and_eq_true] at hmax'
  have hf := KR.checkMaxAt_basis hmax.1.1
  have hf' := KR.checkMaxAt_basis hmax'.1.1
  have hn := redCurveK_n R C hg
  have hI := IntP_m3 hR (goodRedC_integral hR hg).2.2.2.1
  have hnC := n_pos_of_acceptF hA
  have h1 : ∃ v : Fin C.n → K[X], (∀ i, IntP hR (v i)) ∧ LamF C B v = 1 ∧ LamK C Cb (redBasisK R B) v = 1 := by
    refine ⟨fun i => if (i : ℕ) = 0 then 1 else 0, fun i => by
      dsimp only
      split_ifs
      · intro k; rw [Polynomial.coeff_one]; split_ifs
        · exact (ZS hR).one_mem
        · exact (ZS hR).zero_mem
      · exact IntP_zero, ?_, ?_⟩
    · rw [LamF, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
        rw [if_neg (fun h => hi (Fin.ext h)), map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos rfl, map_one, one_mul, elemR_zero_of_accept hA]
    · rw [LamK_eq hn, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
        rw [if_neg (fun h => hi (Fin.ext h)), redK_zero hR, map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos rfl, show redK R 1 = 1 by simpa using redK_intCast hR 1, map_one, one_mul]
      exact elemR_zero_of_accept hA'
  have hspan : ∀ y : Risch.GC.K.OC C, (y : FF C) ∈ Submodule.span K[X] (Set.range (B.elemR C)) := fun y => by
    have := KR.span_eq_integralClosure_red' C B mc (accept_checkMax hA)
    rw [OrderBasis.spanR] at this
    rw [this]; exact y.2
  set E := divOf C (a : FF C) ha0
  set T : Finset (HeightOneSpectrum (Risch.GC.K.OC C)) := E.support.preimage Sum.inl Sum.inl_injective.injOn
  set k : HeightOneSpectrum (Risch.GC.K.OC C) → ℕ := fun v => (E (.inl v)).toNat
  have hT : ∀ v, v ∉ T → E (.inl v) = 0 := fun v hv => by
    by_contra h; exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
  -- the inclusion
  have hincl : ∏ v ∈ T, redIdealK R C B (.inl v) ^ k v ≤ Ideal.span {a'} := by
    calc ∏ v ∈ T, redIdealK R C B (.inl v) ^ k v
        ≤ ∏ v ∈ T, spI hR C B Cb (redBasisK R B) v.asIdeal ^ k v :=
          prod_pow_mono T _ _ k fun v _ => redIdeal_le_spI hR hA v
      _ ≤ ∏ v ∈ T, spI hR C B Cb (redBasisK R B) (v.asIdeal ^ k v) :=
          prod_le_prod T _ _ fun v _ => spI_pow hf hf' hn hm hI h1 _ _
      _ ≤ spI hR C B Cb (redBasisK R B) (∏ v ∈ T, v.asIdeal ^ k v) := spI_prod hf hf' hn hm hI h1 _ _
      _ ≤ spI hR C B Cb (redBasisK R B) (Ideal.span {a}) := spI_mono (prod_le_span ha0 T hT)
      _ ≤ Ideal.span {a'} := spI_span_le hf hf' hn hm hI hspan hu
          (fun h0 => ha'0 (by rw [ha', h0])) a hua a' ha'
  have ha'n : a' ≠ 0 := fun h => ha'0 (by rw [h]; rfl)
  have hcount := count_le_of_prod_le T (fun v => redIdealK R C B (.inl v)) k
    (fun v _ => redIdeal_ne_bot hR hA hg v) (Ideal.span {a'})
    (by rwa [Ne, Ideal.span_singleton_eq_bot]) hincl w.asIdeal
  -- the two sides
  have hL : divOf Cb (a' : FF Cb) ha'0 (.inl w) =
      (Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a'})) : ℤ) := by
    rw [divOf_apply]
    change -WithZero.log (w.valuation (FF Cb) (algebraMap (Risch.GC.K.OC Cb) (FF Cb) a')) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, Risch.G5.intValuation_eq_count w ha'n, WithZero.log_exp, neg_neg]
  have hRd : redDivK R C B Bi E (.inl w) =
      ∑ v ∈ T, (k v : ℤ) * Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdealK R C B (.inl v))) := by
    rw [redDivK, Finsupp.sum_apply, Finsupp.sum]
    rw [← Finset.sum_preimage Sum.inl E.support Sum.inl_injective.injOn]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul]
      have hkv : E (.inl v) = (k v : ℤ) := (Int.toNat_of_nonneg (divOf_inl_nonneg ha0 v)).symm
      rw [hkv]
      congr 1
      simp only [redPlaceK, Finsupp.add_apply, factorsFin_inl_apply]
      split_ifs
      · rw [Finsupp.coe_zero, Pi.zero_apply, add_zero]
      · rw [factorsInf_inl, add_zero]
    · rintro P - hP
      rcases P with v | w'
      · exact absurd ⟨v, rfl⟩ hP
      · rw [Finsupp.smul_apply, redPlace_inr_inl, smul_zero]
  rw [hL, hRd]
  exact_mod_cast hcount

end Aff

end Risch.GC.C5c.OverK
