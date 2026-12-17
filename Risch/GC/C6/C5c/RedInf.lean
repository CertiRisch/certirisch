import Risch.GC.C5c.RedInf
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5c.RedIneq
import Risch.GC.C6.C5b.Defs
import Risch.GC.C5c.RedCorr

/-!
# ADR 0065 C5c-3, S2: the inequality in the chart at infinity (§19.24)

Setup: the reduced certificate at infinity (`red_cert_inf`: the table and the `one` vector of `mci` reduce to those of
the reduced certificate), and the unit of the lattice `⊕ ℤ_(p)[t]·Biⱼ` (`one_inf`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Setup

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

lemma redMC_one {c : MaxCert K} {c' : MaxCert (ZMod R.p)} (h : redMCK R c = some c') : redLK R c.one = some c'.one := by
  unfold redMCK at h
  repeat (first | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h) | (rw [Option.bind_eq_bind] at h))
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  assumption

lemma redMC_w {c : MaxCert K} {c' : MaxCert (ZMod R.p)} (h : redMCK R c = some c') : redPK R c.w = some c'.w := by
  unfold redMCK at h
  repeat (first | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h) | (rw [Option.bind_eq_bind] at h))
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  assumption

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}

/-- **The reduced certificate at infinity.** -/
theorem red_cert_inf (hg : goodRedCK R C B mc Bi mci δ = true) :
    ∃ mc' mci' : MaxCert (Kbar R.p),
      AC.checkAccept (redCurveK R C) (redBasisK R B) mc' (redBasisK R Bi) mci' δ = true ∧
      (∀ i j k : ℕ, tp (m3 mci' i j k) = redK R (tp (m3 mci i j k))) ∧
      (∀ j, tp (lget mci'.one j) = redK R (tp (lget mci.one j))) ∧ IL qR mci.one ∧
      tp mci'.w = redK R (tp mci.w) ∧ IntP hR (tp mci.w) := by
  have hI := goodRedC_integral hR hg
  unfold goodRedCK at hg
  rcases hC : redCK R C with _ | C' <;> rcases hB : redBK R B with _ | B' <;> rcases hmc : redMCK R mc with _ | mc'' <;>
    rcases hBi : redBK R Bi with _ | Bi' <;> rcases hmci : redMCK R mci with _ | mci'' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at hg
  have hm'' : mci''.m = rc3 qR mci.m := by
    have := redMCK_m hmci
    rw [redM3K_eq_G hR, redM3_eq qR hI.2.2.2.2.1] at this
    exact (Option.some.inj this).symm
  have hone := redMC_one hmci
  have hIone : IL qR mci.one := IL_of_redLG qR (by rw [← redLK_eq_G hR]; exact hone)
  have hone'' : mci''.one = rcL qR mci.one := by
    rw [redLK_eq_G hR, redL_eq qR hIone] at hone; exact (Option.some.inj hone).symm
  have hw := redMC_w hmci
  have hIw : mci.w ∈ PI qR := mem_PI_of_redPG qR (by rw [← redPK_eq_G hR]; exact hw)
  have hw'' : mci''.w = rc qR mci.w := by
    rw [redPK_eq_G hR, redP_eq qR hIw] at hw; exact (Option.some.inj hw).symm
  refine ⟨CM.mapMC (algebraMap (ZMod R.p) (Kbar R.p)) mc'', CM.mapMC (algebraMap (ZMod R.p) (Kbar R.p)) mci'', ?_, ?_, ?_,
    hIone, ?_, fun k => coeff_mem_of_PI qR hIw k⟩
  · simp only [redCurveK, redBasisK, hC, hB, hBi]
    rw [AC.checkAccept_map]; exact hg
  · intro i j k
    rw [CM.m3_map, m3_eq_of_m (c' := rcMC qR mci) (by rw [hm'']; rfl), m3_rc, tp_pm_rc]
  · intro j
    rw [show (CM.mapMC (algebraMap (ZMod R.p) (Kbar R.p)) mci'').one = CM.LM (algebraMap (ZMod R.p) (Kbar R.p)) mci''.one
      from rfl, CM.lget_LM, hone'', Risch.GC.C6.lget_rcL, tp_pm_rc]
  · rw [show (CM.mapMC (algebraMap (ZMod R.p) (Kbar R.p)) mci'').w = CM.pm (algebraMap (ZMod R.p) (Kbar R.p)) mci''.w from rfl,
      hw'', tp_pm_rc]

end Setup

/-! ## The unit of a lattice, from the certificate's `one` -/

section One

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} {hR : R.Realizes σ}
  {D : Curve K} [Nontrivial (FF D)] {B : OrderBasis K} {c : MaxCert K}
  {D' : Curve (Kbar R.p)} [Nontrivial (FF D')] {B' : OrderBasis (Kbar R.p)} {c' : MaxCert (Kbar R.p)}

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

/-- `1 = LamF (one)` and `1 = LamK (one)`. -/
theorem one_lattice (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hone : ∀ j, tp (lget c'.one j) = redK R (tp (lget c.one j))) (hI : IL qR c.one) :
    ∃ v : Fin D.n → K[X], (∀ i, IntP hR (v i)) ∧ LamF D B v = 1 ∧ LamK D D' B' v = 1 := by
  refine ⟨fun j => tp (lget c.one j), fun j k => ?_, ?_, ?_⟩
  · have hmem : lget c.one j ∈ PI qR := by
      unfold lget
      rw [List.getD_eq_getElem?_getD]
      cases h : c.one[(j : ℕ)]? with
      | none => exact (PI qR).zero_mem
      | some a => exact hI a (List.mem_of_getElem? h)
    exact coeff_mem_of_PI qR hmem k
  · have h1 := hf.order.one
    rw [sum_range_eq_fin] at h1
    rw [h1, LamF]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← KR.bv_eq_elem hf]
    rfl
  · have h1 := hf'.order.one
    rw [sum_range_eq_fin] at h1
    rw [LamK_eq hn, h1, ← (finCongr hn.symm).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← KR.bv_eq_elem hf', ← hone]
    rfl

end One

/-! ## An `R`-integral polynomial in a prime -/

/-- A nonzero prime of `K[x]` contains a polynomial with `R`-integral coefficients and nonzero reduction. -/
lemma exists_primitive_mem {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ) (J : Ideal K[X]) [hJ : J.IsPrime] (hJ0 : J ≠ ⊥) :
    ∃ f : K[X], IntP hR f ∧ f ∈ J ∧ redK R f ≠ 0 := by
  obtain ⟨μ, hμmem, hμ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨u, -, hint, hred⟩ := exists_unit_content hR μ hμ0
  exact ⟨_, hint, J.mul_mem_left _ hμmem, hred⟩

section Loc

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} {hR : R.Realizes σ}
  {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]
  {B : OrderBasis K} {c : MaxCert K}
  {D' : Curve (Kbar R.p)} [Fact (Irreducible D'.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF D')]
  {B' : OrderBasis (Kbar R.p)} {c' : MaxCert (Kbar R.p)}

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

lemma spI_span_le_loc (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK R (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k)))
    (hloc : checkMaxAt D B c = true) (hp : c.p = pXK) (hw : IntP hR (tp c.w))
    {u : Fin D.n → K[X]} (hu : ∀ i, IntP hR (u i)) (hK : LamK D D' B' u ≠ 0)
    (a : Risch.GC.K.OC D) (ha : (a : FF D) = LamF D B u) (a' : Risch.GC.K.OC D') (ha' : (a' : FF D') = LamK D D' B' u)
    (s' : Risch.GC.K.OC D') (hs' : (s' : FF D') = algebraMap (Kbar R.p)[X] (FF D') (redK R (tp c.w))) :
    Ideal.span {s'} * spI hR D B D' B' (Ideal.span {a}) ≤ Ideal.span {a'} := by
  rw [spI, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, rfl, g, ⟨v, hv, ⟨y, hy, hyv⟩, hgv⟩, rfl⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  -- `s·b` lies in the span of `B`
  obtain ⟨hsb, -⟩ := AC.local_mem hloc hp (b : FF D) b.2
  have hsv : ∀ i, IntP hR ((fun i => tp c.w * v i) i) := fun i => hw.mul (hv i)
  have hab : LamF D B u * (algebraMap K[X] (FF D) (tp c.w) * b) = LamF D B (fun i => tp c.w * v i) := by
    rw [LamF_smul, ← hyv, Subalgebra.coe_mul, ← ha]; ring
  obtain ⟨y', hy', -, hK'⟩ := div_lattice hf hf' hn hm hI hu hsv hK hsb hab
  rw [SetLike.mem_coe, Ideal.mem_span_singleton']
  refine ⟨⟨LamK D D' B' y', LamK_isIntegral hf' hn y'⟩, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hs', hgv, ha', ← LamK_C_mul hn _ hw v hv, hK', mul_comm]

end Loc

/-! ## The inequality at `t̄ = 0` -/

section S2

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
  {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

local notation "Cb" => redCurveK R C
local notation "tI" => algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X

lemma latKi_eq_LamK (c : Fin C.atInf.n → K[X]) :
    latKKi R C Bi c = LamK C.atInf (Cb).atInf (redBasisK R Bi) c := rfl

lemma latQi_isIntegral (hA : AC.checkAccept C B mc Bi mci δ = true) (c : Fin C.atInf.n → K[X]) :
    IsIntegral K[X] (latQKi C Bi c) :=
  IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA) i)

variable (C) in
open Classical in
/-- The place of `C` at a prime of `OC C.atInf`. -/
noncomputable def placeOf (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf)) : Risch.GC.K.Place C :=
  if ht : tI ∈ Q.asIdeal then .inr ⟨Q, ht⟩ else .inl (finOfInf C Q ht)

lemma val_placeOf (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf)) (z : FF C) :
    Risch.GC.K.Place.val C (placeOf C Q) z = Q.valuation (FF C.atInf) (Risch.GC.K.phiInf C z) := by
  unfold placeOf
  split_ifs with ht
  · rfl
  · exact val_finOfInf Q ht z

lemma placeOf_injective : Function.Injective (placeOf C) := fun Q Q' h =>
  HOS_eq_of_val fun w => by
    rw [← (Risch.GC.K.phiInf C).apply_symm_apply w, ← val_placeOf, ← val_placeOf, h]

/-- Every place of `C` other than those with `x = 0` is `placeOf` of a prime of `OC C.atInf`. -/
lemma exists_placeOf (P : Risch.GC.K.Place C)
    (hP : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), P = .inl v → algebraMap K[X] (Risch.GC.K.OC C) X ∉ v.asIdeal) :
    ∃ Q, placeOf C Q = P := by
  rcases P with v | w
  · have hx := hP v rfl
    refine ⟨infOfFin C v hx, ?_⟩
    unfold placeOf
    rw [dif_neg (t_not_mem_infOfFin v hx), finOfInf_infOfFin]
  · refine ⟨w.1, ?_⟩
    unfold placeOf
    rw [dif_pos w.2]
    rfl

lemma redIdealInf_le_spI (hA : AC.checkAccept C B mc Bi mci δ = true) (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf)) :
    redIdealInfK R C Bi (placeOf C Q) ≤ spI hR C.atInf Bi (Cb).atInf (redBasisK R Bi) Q.asIdeal := by
  rw [redIdealInfK, Ideal.span_le]
  rintro u ⟨c, hint, hval, hu⟩
  refine Submodule.subset_span ⟨c, fun i k => (isInt_iff_ZS hR _).1 (hint i k),
    ⟨⟨latQKi C Bi c, latQi_isIntegral hA c⟩, ?_, rfl⟩, by rw [hu, latKi_eq_LamK]⟩
  rw [val_placeOf, RingEquiv.apply_symm_apply] at hval
  exact (Q.valuation_lt_one_iff_mem _).1 hval

include hR in
lemma redIdealInf_ne_bot (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf)) : redIdealInfK R C Bi (placeOf C Q) ≠ ⊥ := by
  classical
  have hn : 0 < C.atInf.n := by rw [atInf_n]; exact n_pos_of_acceptF hA
  have hnr : 0 < (Cb).atInf.n := by rw [atInf_n, redCurveK_n R C hg]; exact n_pos_of_acceptF hA
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf hR hg
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  have hJ : (Q.asIdeal.under K[X]).IsPrime := Ideal.IsPrime.under K[X] Q.asIdeal
  obtain ⟨f, hfI, hfJ, hfK⟩ := exists_primitive_mem hR (Q.asIdeal.under K[X]) (Ideal.under_ne_bot K[X] Q.ne_bot)
  let c : Fin C.atInf.n → K[X] := fun i => if (i : ℕ) = 0 then f else 0
  have hintK : IntK R c := fun i k => by
    rw [isInt_iff_ZS hR]
    by_cases hi : (i : ℕ) = 0
    · simp only [c, if_pos hi]; exact hfI k
    · simp only [c, if_neg hi, Polynomial.coeff_zero]; exact (ZS hR).zero_mem
  have hQ : latQKi C Bi c = algebraMap K[X] (FF C.atInf) f * Bi.elemR C.atInf ⟨0, hn⟩ := by
    rw [latQKi, Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [c, if_pos rfl]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [c, if_neg this, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK : latKKi R C Bi c = algebraMap (Kbar R.p)[X] (FF (Cb).atInf) (redK R f) *
      (redBasisK R Bi).elemR (Cb).atInf ⟨0, hnr⟩ := by
    rw [latKKi, Finset.sum_eq_single ⟨0, hn⟩]
    · rw [dif_pos hnr]; simp only [c, if_pos rfl]; rfl
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      have h0 : resKbar R (0 : K[X]) = 0 := redK_zero hR
      simp only [c, if_neg this, h0, map_zero, zero_mul, dite_eq_ite, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw0 : (redBasisK R Bi).elemR (Cb).atInf ⟨0, hnr⟩ ≠ 0 := by
    have hli := KR.bv_indepA hf'
    rw [KR.bv_eq_elem hf'] at hli
    exact hli.ne_zero _
  have hK0 : latKKi R C Bi c ≠ 0 := by
    rw [hK]
    exact mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Kbar R.p)[X] (FF (Cb).atInf))).2 hfK) hw0
  intro hbot
  have hKint : IsIntegral (Kbar R.p)[X] (latKKi R C Bi c) := by
    rw [hK]; exact isIntegral_algebraMap.mul (isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA') _)
  have hmem : (⟨latKKi R C Bi c, hKint⟩ : Risch.GC.K.OC (Cb).atInf) ∈ redIdealInfK R C Bi (placeOf C Q) := by
    refine Submodule.subset_span ⟨c, hintK, ?_, rfl⟩
    rw [val_placeOf, RingEquiv.apply_symm_apply]
    have hB0 : IsIntegral K[X] (Bi.elemR C.atInf ⟨0, hn⟩) := isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA) _
    have hfQ : algebraMap K[X] (Risch.GC.K.OC C.atInf) f ∈ Q.asIdeal := hfJ
    have heq : (⟨latQKi C Bi c, latQi_isIntegral hA c⟩ : Risch.GC.K.OC C.atInf) =
        algebraMap K[X] (Risch.GC.K.OC C.atInf) f * ⟨_, hB0⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_mul]; exact hQ)
    have : (⟨latQKi C Bi c, latQi_isIntegral hA c⟩ : Risch.GC.K.OC C.atInf) ∈ Q.asIdeal := by
      rw [heq]; exact Q.asIdeal.mul_mem_right _ hfQ
    have h2 := (Q.valuation_lt_one_iff_mem (K := FF C.atInf) _).2 this
    exact h2
  rw [hbot, Ideal.mem_bot] at hmem
  exact hK0 (congrArg Subtype.val hmem)

lemma redPlace_placeOf_inr (B : OrderBasis K) (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf)) (w : Risch.GC.K.InfPlace Cb) :
    redPlaceK R C B Bi (placeOf C Q) (.inr w) =
      Multiset.count w.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdealInfK R C Bi (placeOf C Q))) := by
  unfold placeOf
  split_ifs with ht
  · exact factorsInf_inr_apply _ w
  · simp only [redPlaceK, Finsupp.add_apply, factorsFin_inr, zero_add, if_neg (x_not_mem_finOfInf Q ht)]
    exact factorsInf_inr_apply _ w

lemma redPlace_inr_of_mem (B : OrderBasis K) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hx : algebraMap K[X] (Risch.GC.K.OC C) X ∈ v.asIdeal) (w : Risch.GC.K.InfPlace Cb) : redPlaceK R C B Bi (.inl v) (.inr w) = 0 := by
  simp only [redPlaceK, if_pos hx, add_zero]
  exact factorsFin_inr _ w

include hR in
/-- **The inequality at `t̄ = 0`** (§19.24, S2): for `u` in the lattice at infinity with `ū ≠ 0`,
`ord_{w̄}(ū) ≤ redDivK(div φ⁻¹u)(w̄)` at every place `w̄` of `C̄` at infinity. -/
theorem div_le_redDiv_inf (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    {u : Risch.GC.K.OC C.atInf} (hu0 : (u : FF C.atInf) ≠ 0) {v : Fin C.atInf.n → K[X]} (hv : ∀ i, IntP hR (v i))
    (huv : (u : FF C.atInf) = LamF C.atInf Bi v) {u' : Risch.GC.K.OC (Cb).atInf}
    (hu' : (u' : FF (Cb).atInf) = LamK C.atInf (Cb).atInf (redBasisK R Bi) v) (hu'0 : (u' : FF (Cb).atInf) ≠ 0)
    (hφ0 : (Risch.GC.K.phiInf C).symm (u : FF C.atInf) ≠ 0) (hφ'0 : (Risch.GC.K.phiInf Cb).symm (u' : FF (Cb).atInf) ≠ 0)
    (w : Risch.GC.K.InfPlace Cb) :
    divOf Cb ((Risch.GC.K.phiInf Cb).symm (u' : FF (Cb).atInf)) hφ'0 (.inr w) ≤
      redDivK R C B Bi (divOf C ((Risch.GC.K.phiInf C).symm (u : FF C.atInf)) hφ0) (.inr w) := by
  classical
  obtain ⟨mc', mci', hA', hm, hone, hIone, hw', hIw⟩ := red_cert_inf hR hg
  have hloc := accept_checkMaxAt_inf hA
  have hloc' := accept_checkMaxAt_inf hA'
  have hf := KR.checkMaxAt_basis hloc
  have hf' := KR.checkMaxAt_basis hloc'
  have hn : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, redCurveK_n R C hg]
  have hI := IntP_m3 hR (goodRedC_integral hR hg).2.2.2.2.1
  have h1 := one_lattice hf hf' hn hone hIone
  have hp := accept_p hA
  have hp' := accept_p hA'
  -- the unit factor `s̄ = w̄(t)`, with `w̄(0) ≠ 0`
  set s' : Risch.GC.K.OC (Cb).atInf := ⟨algebraMap (Kbar R.p)[X] (FF (Cb).atInf) (redK R (tp mci.w)), isIntegral_algebraMap⟩
  have hw0 : (redK R (tp mci.w)).coeff 0 ≠ 0 := by
    rw [← hw']; exact (AC.local_mem hloc' hp' 0 isIntegral_zero).2
  have hs'w : s' ∉ w.1.asIdeal := by
    rw [← w.1.valuation_lt_one_iff_mem (K := FF (Cb).atInf), not_lt]
    exact (val_unit_inf w _ hw0).ge
  have hs'0 : s' ≠ 0 := fun h => hs'w (h ▸ w.1.asIdeal.zero_mem)
  set E := divOf C ((Risch.GC.K.phiInf C).symm (u : FF C.atInf)) hφ0
  have hun : u ≠ 0 := fun h => hu0 (by rw [h]; rfl)
  have hEQ : ∀ Q, E (placeOf C Q) =
      (Multiset.count Q.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u})) : ℤ) := fun Q => by
    rw [divOf_apply, val_placeOf, RingEquiv.apply_symm_apply]
    change -WithZero.log (Q.valuation (FF C.atInf) (algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf) u)) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, Risch.G5.intValuation_eq_count Q hun, WithZero.log_exp, neg_neg]
  set k : HeightOneSpectrum (Risch.GC.K.OC C.atInf) → ℕ := fun Q => (E (placeOf C Q)).toNat
  have hkQ : ∀ Q, (k Q : ℤ) = E (placeOf C Q) := fun Q => by
    simp only [k]; rw [Int.toNat_of_nonneg (by rw [hEQ]; positivity)]
  have hkval : ∀ Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf), Q.intValuation u = WithZero.exp (-(k Q : ℤ)) := fun Q => by
    rw [hkQ, hEQ, Risch.G5.intValuation_eq_count Q hun]
  set T : Finset (HeightOneSpectrum (Risch.GC.K.OC C.atInf)) := E.support.preimage (placeOf C) placeOf_injective.injOn
  have hT : ∀ Q, Q ∉ T → k Q = 0 := fun Q hQ => by
    have : E (placeOf C Q) = 0 := by
      by_contra h; exact hQ (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
    simp only [k, this, Int.toNat_zero]
  -- the inclusion
  have hincl : Ideal.span {s'} * ∏ Q ∈ T, redIdealInfK R C Bi (placeOf C Q) ^ k Q ≤ Ideal.span {u'} := by
    refine (Ideal.mul_mono_right ?_).trans (spI_span_le_loc hf hf' hn hm hI hloc hp hIw hv
      (fun h0 => hu'0 (by rw [hu', h0])) u huv u' hu' s' rfl)
    calc ∏ Q ∈ T, redIdealInfK R C Bi (placeOf C Q) ^ k Q
        ≤ ∏ Q ∈ T, spI hR C.atInf Bi (Cb).atInf (redBasisK R Bi) Q.asIdeal ^ k Q :=
          prod_pow_mono T _ _ k fun Q _ => redIdealInf_le_spI hR hA Q
      _ ≤ ∏ Q ∈ T, spI hR C.atInf Bi (Cb).atInf (redBasisK R Bi) (Q.asIdeal ^ k Q) :=
          prod_le_prod T _ _ fun Q _ => spI_pow hf hf' hn hm hI h1 _ _
      _ ≤ spI hR C.atInf Bi (Cb).atInf (redBasisK R Bi) (∏ Q ∈ T, Q.asIdeal ^ k Q) := spI_prod hf hf' hn hm hI h1 _ _
      _ ≤ spI hR C.atInf Bi (Cb).atInf (redBasisK R Bi) (Ideal.span {u}) :=
          spI_mono (prod_le_span_gen (L := FF C.atInf) hun T k hkval hT)
  have hu'n : u' ≠ 0 := fun h => hu'0 (by rw [h]; rfl)
  have hcount := count_le_of_mul_prod_le T (fun Q => redIdealInfK R C Bi (placeOf C Q)) k
    (fun Q _ => redIdealInf_ne_bot hR hA hg Q) s' hs'0 (Ideal.span {u'})
    (by rwa [Ne, Ideal.span_singleton_eq_bot]) hincl w.1.asIdeal hs'w
  -- the two sides
  have hL : divOf Cb ((Risch.GC.K.phiInf Cb).symm (u' : FF (Cb).atInf)) hφ'0 (.inr w) =
      (Multiset.count w.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u'})) : ℤ) := by
    rw [divOf_apply]
    change -WithZero.log (w.1.valuation (FF (Cb).atInf) (Risch.GC.K.phiInf Cb ((Risch.GC.K.phiInf Cb).symm (u' : FF (Cb).atInf)))) = _
    rw [RingEquiv.apply_symm_apply]
    change -WithZero.log (w.1.valuation (FF (Cb).atInf) (algebraMap (Risch.GC.K.OC (Cb).atInf) (FF (Cb).atInf) u')) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, Risch.G5.intValuation_eq_count w.1 hu'n, WithZero.log_exp, neg_neg]
  have hRd : redDivK R C B Bi E (.inr w) = ∑ Q ∈ T, (k Q : ℤ) *
      Multiset.count w.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdealInfK R C Bi (placeOf C Q))) := by
    rw [redDivK, Finsupp.sum_apply, Finsupp.sum]
    rw [← Finset.sum_preimage (placeOf C) E.support placeOf_injective.injOn]
    · refine Finset.sum_congr rfl fun Q _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul, ← hkQ, redPlace_placeOf_inr]
    · rintro P - hP
      rw [Finsupp.smul_apply]
      rcases P with v' | w'
      · by_cases hx : algebraMap K[X] (Risch.GC.K.OC C) X ∈ v'.asIdeal
        · rw [redPlace_inr_of_mem B v' hx, smul_zero]
        · exact absurd (exists_placeOf (.inl v') fun v'' h => by
            cases h; exact hx) hP
      · exact absurd (exists_placeOf (.inr w') fun v'' h => by cases h) hP
  rw [hL, hRd]
  exact_mod_cast hcount

end S2

end Risch.GC.C5c.OverK
