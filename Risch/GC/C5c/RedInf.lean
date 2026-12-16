import Risch.GC.C5c.RedCorr

/-!
# ADR 0065 C5c-3, S2: the inequality in the chart at infinity (§19.24)

Setup: the reduced certificate at infinity (`red_cert_inf`: the table and the `one` vector of `mci` reduce to those of
the reduced certificate), and the unit of the lattice `⊕ ℤ_(p)[t]·Biⱼ` (`one_inf`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Setup

variable (q : ℕ) [Fact q.Prime]

lemma redMC_one {c : MaxCert ℚ} {c' : MaxCert (ZMod q)} (h : redMC q c = some c') : redL q c.one = some c'.one := by
  unfold redMC at h
  repeat (first | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h) | (rw [Option.bind_eq_bind] at h))
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  assumption

lemma redMC_w {c : MaxCert ℚ} {c' : MaxCert (ZMod q)} (h : redMC q c = some c') : redP q c.w = some c'.w := by
  unfold redMC at h
  repeat (first | (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h) | (rw [Option.bind_eq_bind] at h))
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  assumption

lemma lget_rcL (l : List (Poly ℚ)) (j : ℕ) : lget (rcL q l) j = rc q (lget l j) := by
  simp only [lget, rcL, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp [rc_zero]

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

/-- **The reduced certificate at infinity.** -/
theorem red_cert_inf (hg : goodRedC q C B mc Bi mci δ = true) :
    ∃ mc' mci' : MaxCert (Kbar q),
      AC.checkAccept (redCurve q C) (redBasis q B) mc' (redBasis q Bi) mci' δ = true ∧
      (∀ i j k : ℕ, tp (m3 mci' i j k) = redK q (tp (m3 mci i j k))) ∧
      (∀ j, tp (lget mci'.one j) = redK q (tp (lget mci.one j))) ∧ IL q mci.one ∧
      tp mci'.w = redK q (tp mci.w) ∧ IntP q (tp mci.w) := by
  have hI := goodRedC_integral q hg
  unfold goodRedC at hg
  rcases hC : redC q C with _ | C' <;> rcases hB : redB q B with _ | B' <;> rcases hmc : redMC q mc with _ | mc'' <;>
    rcases hBi : redB q Bi with _ | Bi' <;> rcases hmci : redMC q mci with _ | mci'' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at hg
  have hm'' : mci''.m = rc3 q mci.m := by
    have := redMC_m q hmci
    rw [redM3_eq q hI.2.2.2.2.1] at this
    exact (Option.some.inj this).symm
  have hone := redMC_one q hmci
  have hIone : IL q mci.one := IL_of_redL q hone
  have hone'' : mci''.one = rcL q mci.one := by
    rw [redL_eq q hIone] at hone; exact (Option.some.inj hone).symm
  have hw := redMC_w q hmci
  have hIw : mci.w ∈ PI q := mem_PI_of_redP q hw
  have hw'' : mci''.w = rc q mci.w := by rw [redP_eq q hIw] at hw; exact (Option.some.inj hw).symm
  refine ⟨CM.mapMC (algebraMap (ZMod q) (Kbar q)) mc'', CM.mapMC (algebraMap (ZMod q) (Kbar q)) mci'', ?_, ?_, ?_,
    hIone, ?_, fun k => coeff_mem_of_PI q hIw k⟩
  · simp only [redCurve, redBasis, hC, hB, hBi]
    rw [AC.checkAccept_map]; exact hg
  · intro i j k
    rw [CM.m3_map, m3_eq_of_m (c' := rcMC q mci) (by rw [hm'']; rfl), m3_rc, tp_pm_rc]
  · intro j
    rw [show (CM.mapMC (algebraMap (ZMod q) (Kbar q)) mci'').one = CM.LM (algebraMap (ZMod q) (Kbar q)) mci''.one
      from rfl, CM.lget_LM, hone'', lget_rcL, tp_pm_rc]
  · rw [show (CM.mapMC (algebraMap (ZMod q) (Kbar q)) mci'').w = CM.pm (algebraMap (ZMod q) (Kbar q)) mci''.w from rfl,
      hw'', tp_pm_rc]

end Setup

/-! ## The unit of a lattice, from the certificate's `one` -/

section One

variable {q : ℕ} [Fact q.Prime]
  {D : Curve ℚ} [Nontrivial (FF D)] {B : OrderBasis ℚ} {c : MaxCert ℚ}
  {D' : Curve (Kbar q)} [Nontrivial (FF D')] {B' : OrderBasis (Kbar q)} {c' : MaxCert (Kbar q)}

lemma sum_range_eq_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range n, f j = ∑ j : Fin n, f j := (Fin.sum_univ_eq_sum_range f n).symm

/-- `1 = LamF (one)` and `1 = LamK (one)`. -/
theorem one_lattice (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hone : ∀ j, tp (lget c'.one j) = redK q (tp (lget c.one j))) (hI : IL q c.one) :
    ∃ v : Fin D.n → ℚ[X], (∀ i, IntP q (v i)) ∧ LamF D B v = 1 ∧ LamK D D' B' v = 1 := by
  refine ⟨fun j => tp (lget c.one j), fun j k => ?_, ?_, ?_⟩
  · have hmem : lget c.one j ∈ PI q := by
      unfold lget
      rw [List.getD_eq_getElem?_getD]
      cases h : c.one[(j : ℕ)]? with
      | none => exact (PI q).zero_mem
      | some a => exact hI a (List.mem_of_getElem? h)
    exact coeff_mem_of_PI q hmem k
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

/-! ## A primitive integer polynomial in a prime -/

lemma exists_primitive_mem (q : ℕ) [Fact q.Prime] (J : Ideal ℚ[X]) [hJ : J.IsPrime] (hJ0 : J ≠ ⊥) :
    ∃ f : ℤ[X], f.map (algebraMap ℤ ℚ) ∈ J ∧ Polynomial.mapRingHom (Int.castRingHom (Kbar q)) f ≠ 0 := by
  classical
  obtain ⟨μ, hμmem, hμ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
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
  refine ⟨f, ?_, ?_⟩
  · have hbμ : b • μ ∈ J := zsmul_mem hμmem b
    rw [← h1] at hbμ
    refine (hJ.mem_or_mem hbμ).resolve_left fun hC => hJ.ne_top ?_
    exact Ideal.eq_top_of_isUnit_mem _ hC (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hcq))
  · intro h0
    have hZ : f.map (Int.castRingHom (ZMod q)) = 0 := by
      have : (f.map (Int.castRingHom (ZMod q))).map (algebraMap (ZMod q) (Kbar q)) = 0 := by
        rw [Polynomial.map_map]; convert h0 using 2; ext; simp
      exact Polynomial.map_injective _ (algebraMap (ZMod q) (Kbar q)).injective (by rw [this, Polynomial.map_zero])
    have hdvd : Polynomial.C (q : ℤ) ∣ f := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by
      have := congrArg (Polynomial.coeff · i) hZ
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 this
    have := Polynomial.isPrimitive_primPart g (q : ℤ) hdvd
    rw [Int.isUnit_iff] at this
    have hq2 := (Fact.out : q.Prime).two_le
    omega

/-- **`Π v^{k_v} ⊆ a·R`** in any Dedekind domain, when `k_v` is the order of `a` at `v` and vanishes off `T`. -/
lemma prod_le_span_gen {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
    {a : R} (ha0 : a ≠ 0) (T : Finset (HeightOneSpectrum R)) (k : HeightOneSpectrum R → ℕ)
    (hk : ∀ v, v.intValuation a = WithZero.exp (-(k v : ℤ))) (hT : ∀ v, v ∉ T → k v = 0) :
    ∏ v ∈ T, v.asIdeal ^ k v ≤ Ideal.span {a} := by
  intro y hy
  have hyv : ∀ v ∈ T, y ∈ v.asIdeal ^ k v := fun v hv => (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hy
  have haL : algebraMap R L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).2 ha0
  have hval : ∀ v : HeightOneSpectrum R, v.valuation L (algebraMap R L y / algebraMap R L a) ≤ 1 := fun v => by
    rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, hk,
      div_le_one₀ (zero_lt_iff.2 WithZero.exp_ne_zero)]
    by_cases hv : v ∈ T
    · exact (v.intValuation_le_pow_iff_mem y _).2 (hyv v hv)
    · rw [hT v hv, Nat.cast_zero, neg_zero, WithZero.exp_zero]; exact v.intValuation_le_one y
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L _ hval
  rw [Ideal.mem_span_singleton']
  refine ⟨z, IsFractionRing.injective R L ?_⟩
  rw [map_mul, hz, div_mul_cancel₀ _ haL]

/-! ## `s̄·sp(a·O) ⊆ ā·Ō` with a basis maximal only at `t` -/

section Loc

variable {q : ℕ} [Fact q.Prime]
  {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc ℚ) (FF D)]
  {B : OrderBasis ℚ} {c : MaxCert ℚ}
  {D' : Curve (Kbar q)} [Fact (Irreducible D'.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF D')]
  {B' : OrderBasis (Kbar q)} {c' : MaxCert (Kbar q)}

lemma spI_span_le_loc (hf : KR.BasisFacts D B c) (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n)
    (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k)))
    (hloc : checkMaxAt D B c = true) (hp : c.p = pXK) (hw : IntP q (tp c.w))
    {u : Fin D.n → ℚ[X]} (hu : ∀ i, IntP q (u i)) (hK : LamK D D' B' u ≠ 0)
    (a : K.OC D) (ha : (a : FF D) = LamF D B u) (a' : K.OC D') (ha' : (a' : FF D') = LamK D D' B' u)
    (s' : K.OC D') (hs' : (s' : FF D') = algebraMap (Kbar q)[X] (FF D') (redK q (tp c.w))) :
    Ideal.span {s'} * spI q D B D' B' (Ideal.span {a}) ≤ Ideal.span {a'} := by
  rw [spI, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, rfl, g, ⟨v, hv, ⟨y, hy, hyv⟩, hgv⟩, rfl⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  -- `s·b` lies in the span of `B`
  obtain ⟨hsb, -⟩ := AC.local_mem hloc hp (b : FF D) b.2
  have hsv : ∀ i, IntP q ((fun i => tp c.w * v i) i) := fun i => hw.mul (hv i)
  have hab : LamF D B u * (algebraMap ℚ[X] (FF D) (tp c.w) * b) = LamF D B (fun i => tp c.w * v i) := by
    rw [LamF_smul, ← hyv, Subalgebra.coe_mul, ← ha]; ring
  obtain ⟨y', hy', -, hK'⟩ := div_lattice hf hf' hn hm hI hu hsv hK hsb hab
  rw [SetLike.mem_coe, Ideal.mem_span_singleton']
  refine ⟨⟨LamK D D' B' y', LamK_isIntegral hf' hn y'⟩, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hs', hgv, ha', ← LamK_C_mul hn _ hw v hv, hK', mul_comm]

end Loc

/-! ## The inequality at `t̄ = 0` -/

section S2

open Classical in
lemma count_le_of_mul_prod_le {R : Type*} [CommRing R] [IsDedekindDomain R] {ι : Type*} (s : Finset ι)
    (I : ι → Ideal R) (k : ι → ℕ) (hI : ∀ i ∈ s, I i ≠ ⊥) (x : R) (hx : x ≠ 0)
    (J : Ideal R) (hJ : J ≠ ⊥) (h : Ideal.span {x} * ∏ i ∈ s, I i ^ k i ≤ J) (Q : Ideal R) [Q.IsPrime] (hxQ : x ∉ Q) :
    Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors J) ≤
      ∑ i ∈ s, k i * Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (I i)) := by
  have hx0 : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hP : ∏ i ∈ s, I i ^ k i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact hI i hi)
  have hdvd : J ∣ Ideal.span {x} * ∏ i ∈ s, I i ^ k i := Ideal.dvd_iff_le.2 h
  have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (by rwa [Ne, Ideal.zero_eq_bot])
    (mul_ne_zero (by rwa [Ne, Ideal.zero_eq_bot]) hP)).1 hdvd
  have := Multiset.count_le_of_le Q hle
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ne, Ideal.zero_eq_bot]) hP, Multiset.count_add,
    normalizedFactors_prod_pow s I k hI, Multiset.count_sum'] at this
  have hx0' : Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    have hdv : Q ∣ Ideal.span {x} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    exact hxQ ((Ideal.dvd_iff_le.1 hdv) (Ideal.mem_span_singleton_self x))
  rw [hx0', zero_add] at this
  simpa only [Multiset.count_nsmul, smul_eq_mul] using this

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C
local notation "tI" => algebraMap (Polynomial ℚ) (K.OC C.atInf) Polynomial.X

lemma latKi_eq_LamK (c : Fin C.atInf.n → ℤ[X]) :
    latKi q C Bi c = LamK C.atInf (Cb).atInf (redBasis q Bi) (fun i => Polynomial.mapRingHom (Int.castRingHom ℚ) (c i)) := by
  unfold latKi LamK
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [redK_intCast]

lemma latQi_isIntegral (hA : AC.checkAccept C B mc Bi mci δ = true) (c : Fin C.atInf.n → ℤ[X]) :
    IsIntegral ℚ[X] (latQi C Bi c) :=
  IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA) i)

variable (C) in
open Classical in
/-- The place of `C` at a prime of `OC C.atInf`. -/
noncomputable def placeOf (Q : HeightOneSpectrum (K.OC C.atInf)) : K.Place C :=
  if ht : tI ∈ Q.asIdeal then .inr ⟨Q, ht⟩ else .inl (finOfInf C Q ht)

lemma val_placeOf (Q : HeightOneSpectrum (K.OC C.atInf)) (z : FF C) :
    K.Place.val C (placeOf C Q) z = Q.valuation (FF C.atInf) (K.phiInf C z) := by
  unfold placeOf
  split_ifs with ht
  · rfl
  · exact val_finOfInf Q ht z

lemma placeOf_injective : Function.Injective (placeOf C) := fun Q Q' h =>
  HOS_eq_of_val fun w => by
    rw [← (K.phiInf C).apply_symm_apply w, ← val_placeOf, ← val_placeOf, h]

/-- Every place of `C` other than those with `x = 0` is `placeOf` of a prime of `OC C.atInf`. -/
lemma exists_placeOf (P : K.Place C)
    (hP : ∀ v : HeightOneSpectrum (K.OC C), P = .inl v → algebraMap ℚ[X] (K.OC C) X ∉ v.asIdeal) :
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

lemma redIdealInf_le_spI (hA : AC.checkAccept C B mc Bi mci δ = true) (Q : HeightOneSpectrum (K.OC C.atInf)) :
    redIdealInf q C Bi (placeOf C Q) ≤ spI q C.atInf Bi (Cb).atInf (redBasis q Bi) Q.asIdeal := by
  rw [redIdealInf, Ideal.span_le]
  rintro u ⟨c, hval, hu⟩
  refine Submodule.subset_span ⟨fun i => Polynomial.mapRingHom (Int.castRingHom ℚ) (c i), fun i => IntP_intCast _,
    ⟨⟨latQi C Bi c, latQi_isIntegral hA c⟩, ?_, rfl⟩, by rw [hu, latKi_eq_LamK]⟩
  rw [val_placeOf, RingEquiv.apply_symm_apply] at hval
  exact (Q.valuation_lt_one_iff_mem _).1 hval

lemma msum_apply {T : Type} [Field T] [DecidableEq T] {D : Curve T} [Fact (Irreducible D.toPolyK)]
    (P : K.Place D) : ∀ M : Multiset (K.Divisor D), M.sum P = (M.map fun f => f P).sum := by
  intro M
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons f M ih => rw [Multiset.sum_cons, Finsupp.add_apply, ih, Multiset.map_cons, Multiset.sum_cons]

lemma factorsInf_inr_apply {T : Type} [Field T] [DecidableEq T] {D : Curve T} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (K.OC D.atInf)) (w : K.InfPlace D) :
    factorsInf D J (.inr w) = Multiset.count w.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors J) := by
  classical
  set F : Ideal (K.OC D.atInf) → K.Divisor D := fun Q =>
    if h : Q.IsPrime ∧ Q ≠ ⊥ ∧ algebraMap (Polynomial T) (K.OC D.atInf) Polynomial.X ∈ Q then
      Finsupp.single (Sum.inr (⟨⟨Q, h.1, h.2.1⟩, h.2.2⟩ : K.InfPlace D)) (1 : ℤ)
    else 0
  have hdef : factorsInf D J = ((UniqueFactorizationMonoid.normalizedFactors J).map F).sum := rfl
  have hF : ∀ Q, Q.IsPrime ∧ Q ≠ ⊥ → F Q (.inr w) = if w.1.asIdeal = Q then 1 else 0 := by
    intro Q hQ
    by_cases h : w.1.asIdeal = Q
    · subst h
      simp only [F, dif_pos (⟨hQ.1, hQ.2, w.2⟩ : _ ∧ _ ∧ _)]
      exact Finsupp.single_eq_same
    · rw [if_neg h]
      simp only [F]
      split_ifs with hQ'
      · exact Finsupp.single_apply_eq_zero.2 fun h' =>
          absurd (congrArg (fun x : K.InfPlace D => x.1.asIdeal) (Sum.inr_injective h')) h
      · rfl
  rw [hdef, msum_apply, Multiset.map_map]
  have hpr : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors J, Q.IsPrime ∧ Q ≠ ⊥ := fun Q hQ => by
    have := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    exact ⟨Ideal.isPrime_of_prime this, this.ne_zero⟩
  generalize UniqueFactorizationMonoid.normalizedFactors J = M at hpr ⊢
  induction M using Multiset.induction_on with
  | empty => simp
  | cons Q M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih fun Q' hQ' => hpr Q' (Multiset.mem_cons_of_mem hQ'),
      Multiset.count_cons, Function.comp_apply, hF Q (hpr Q (Multiset.mem_cons_self Q M))]
    split_ifs <;> push_cast <;> ring

lemma atInf_n {K : Type} [Field K] [DecidableEq K] (D : Curve K) : D.atInf.n = D.n := rfl

lemma redIdealInf_ne_bot (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (Q : HeightOneSpectrum (K.OC C.atInf)) : redIdealInf q C Bi (placeOf C Q) ≠ ⊥ := by
  classical
  have hn : 0 < C.atInf.n := by rw [atInf_n]; exact n_pos_of_acceptF hA
  have hnr : 0 < (Cb).atInf.n := by rw [atInf_n, redCurve_n q C hg]; exact n_pos_of_acceptF hA
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  have hJ : (Q.asIdeal.under ℚ[X]).IsPrime := Ideal.IsPrime.under ℚ[X] Q.asIdeal
  obtain ⟨f, hfJ, hfK⟩ := exists_primitive_mem q (Q.asIdeal.under ℚ[X]) (Ideal.under_ne_bot ℚ[X] Q.ne_bot)
  let c : Fin C.atInf.n → ℤ[X] := fun i => if (i : ℕ) = 0 then f else 0
  have hQ : latQi C Bi c = algebraMap ℚ[X] (FF C.atInf) (f.map (algebraMap ℤ ℚ)) * Bi.elemR C.atInf ⟨0, hn⟩ := by
    rw [latQi, Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [c, if_pos rfl, Polynomial.coe_mapRingHom]; rfl
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [c, if_neg this, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK : latKi q C Bi c = algebraMap (Kbar q)[X] (FF (Cb).atInf) (Polynomial.mapRingHom (Int.castRingHom (Kbar q)) f) *
      (redBasis q Bi).elemR (Cb).atInf ⟨0, hnr⟩ := by
    rw [latKi, Finset.sum_eq_single ⟨0, hn⟩]
    · rw [dif_pos hnr]; simp only [c, if_pos rfl]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [c, if_neg this, map_zero, zero_mul, dite_eq_ite, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw0 : (redBasis q Bi).elemR (Cb).atInf ⟨0, hnr⟩ ≠ 0 := by
    have hli := KR.bv_indepA hf'
    rw [KR.bv_eq_elem hf'] at hli
    exact hli.ne_zero _
  have hK0 : latKi q C Bi c ≠ 0 := by
    rw [hK]
    exact mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Kbar q)[X] (FF (Cb).atInf))).2 hfK) hw0
  intro hbot
  have hKint : IsIntegral (Kbar q)[X] (latKi q C Bi c) := by
    rw [hK]; exact isIntegral_algebraMap.mul (isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA') _)
  have hmem : (⟨latKi q C Bi c, hKint⟩ : K.OC (Cb).atInf) ∈ redIdealInf q C Bi (placeOf C Q) := by
    refine Submodule.subset_span ⟨c, ?_, rfl⟩
    rw [val_placeOf, RingEquiv.apply_symm_apply]
    have hB0 : IsIntegral ℚ[X] (Bi.elemR C.atInf ⟨0, hn⟩) := isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA) _
    have hfQ : algebraMap ℚ[X] (K.OC C.atInf) (f.map (algebraMap ℤ ℚ)) ∈ Q.asIdeal := hfJ
    have heq : (⟨latQi C Bi c, latQi_isIntegral hA c⟩ : K.OC C.atInf) =
        algebraMap ℚ[X] (K.OC C.atInf) (f.map (algebraMap ℤ ℚ)) * ⟨_, hB0⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_mul]; exact hQ)
    have : (⟨latQi C Bi c, latQi_isIntegral hA c⟩ : K.OC C.atInf) ∈ Q.asIdeal := by
      rw [heq]; exact Q.asIdeal.mul_mem_right _ hfQ
    have h2 := (Q.valuation_lt_one_iff_mem (K := FF C.atInf) _).2 this
    exact h2
  rw [hbot, Ideal.mem_bot] at hmem
  exact hK0 (congrArg Subtype.val hmem)

lemma redPlace_placeOf_inr (B : OrderBasis ℚ) (Q : HeightOneSpectrum (K.OC C.atInf)) (w : K.InfPlace Cb) :
    redPlace q C B Bi (placeOf C Q) (.inr w) =
      Multiset.count w.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdealInf q C Bi (placeOf C Q))) := by
  unfold placeOf
  split_ifs with ht
  · exact factorsInf_inr_apply _ w
  · simp only [redPlace, Finsupp.add_apply, factorsFin_inr, zero_add, if_neg (x_not_mem_finOfInf Q ht)]
    exact factorsInf_inr_apply _ w

lemma redPlace_inr_of_mem (B : OrderBasis ℚ) (v : HeightOneSpectrum (K.OC C))
    (hx : algebraMap ℚ[X] (K.OC C) X ∈ v.asIdeal) (w : K.InfPlace Cb) : redPlace q C B Bi (.inl v) (.inr w) = 0 := by
  simp only [redPlace, if_pos hx, add_zero]
  exact factorsFin_inr _ w

/-- **The inequality at `t̄ = 0`** (§19.24, S2): for `u` in the lattice at infinity with `ū ≠ 0`,
`ord_{w̄}(ū) ≤ redDiv(div φ⁻¹u)(w̄)` at every place `w̄` of `C̄` at infinity. -/
theorem div_le_redDiv_inf (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    {u : K.OC C.atInf} (hu0 : (u : FF C.atInf) ≠ 0) {v : Fin C.atInf.n → ℚ[X]} (hv : ∀ i, IntP q (v i))
    (huv : (u : FF C.atInf) = LamF C.atInf Bi v) {u' : K.OC (Cb).atInf}
    (hu' : (u' : FF (Cb).atInf) = LamK C.atInf (Cb).atInf (redBasis q Bi) v) (hu'0 : (u' : FF (Cb).atInf) ≠ 0)
    (hφ0 : (K.phiInf C).symm (u : FF C.atInf) ≠ 0) (hφ'0 : (K.phiInf Cb).symm (u' : FF (Cb).atInf) ≠ 0)
    (w : K.InfPlace Cb) :
    divOf Cb ((K.phiInf Cb).symm (u' : FF (Cb).atInf)) hφ'0 (.inr w) ≤
      redDiv q C B Bi (divOf C ((K.phiInf C).symm (u : FF C.atInf)) hφ0) (.inr w) := by
  classical
  obtain ⟨mc', mci', hA', hm, hone, hIone, hw', hIw⟩ := red_cert_inf q hg
  have hloc := accept_checkMaxAt_inf hA
  have hloc' := accept_checkMaxAt_inf hA'
  have hf := KR.checkMaxAt_basis hloc
  have hf' := KR.checkMaxAt_basis hloc'
  have hn : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, redCurve_n q C hg]
  have hI := IntP_m3 q (goodRedC_integral q hg).2.2.2.2.1
  have h1 := one_lattice hf hf' hn hone hIone
  have hp := accept_p hA
  have hp' := accept_p hA'
  -- the unit factor `s̄ = w̄(t)`, with `w̄(0) ≠ 0`
  set s' : K.OC (Cb).atInf := ⟨algebraMap (Kbar q)[X] (FF (Cb).atInf) (redK q (tp mci.w)), isIntegral_algebraMap⟩
  have hw0 : (redK q (tp mci.w)).coeff 0 ≠ 0 := by
    rw [← hw']; exact (AC.local_mem hloc' hp' 0 isIntegral_zero).2
  have hs'w : s' ∉ w.1.asIdeal := by
    rw [← w.1.valuation_lt_one_iff_mem (K := FF (Cb).atInf), not_lt]
    exact (val_unit_inf w _ hw0).ge
  have hs'0 : s' ≠ 0 := fun h => hs'w (h ▸ w.1.asIdeal.zero_mem)
  set E := divOf C ((K.phiInf C).symm (u : FF C.atInf)) hφ0
  have hun : u ≠ 0 := fun h => hu0 (by rw [h]; rfl)
  have hEQ : ∀ Q, E (placeOf C Q) =
      (Multiset.count Q.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u})) : ℤ) := fun Q => by
    rw [divOf_apply, val_placeOf, RingEquiv.apply_symm_apply]
    change -WithZero.log (Q.valuation (FF C.atInf) (algebraMap (K.OC C.atInf) (FF C.atInf) u)) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, Risch.G5.intValuation_eq_count Q hun, WithZero.log_exp, neg_neg]
  set k : HeightOneSpectrum (K.OC C.atInf) → ℕ := fun Q => (E (placeOf C Q)).toNat
  have hkQ : ∀ Q, (k Q : ℤ) = E (placeOf C Q) := fun Q => by
    simp only [k]; rw [Int.toNat_of_nonneg (by rw [hEQ]; positivity)]
  have hkval : ∀ Q : HeightOneSpectrum (K.OC C.atInf), Q.intValuation u = WithZero.exp (-(k Q : ℤ)) := fun Q => by
    rw [hkQ, hEQ, Risch.G5.intValuation_eq_count Q hun]
  set T : Finset (HeightOneSpectrum (K.OC C.atInf)) := E.support.preimage (placeOf C) placeOf_injective.injOn
  have hT : ∀ Q, Q ∉ T → k Q = 0 := fun Q hQ => by
    have : E (placeOf C Q) = 0 := by
      by_contra h; exact hQ (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
    simp only [k, this, Int.toNat_zero]
  -- the inclusion
  have hincl : Ideal.span {s'} * ∏ Q ∈ T, redIdealInf q C Bi (placeOf C Q) ^ k Q ≤ Ideal.span {u'} := by
    refine (Ideal.mul_mono_right ?_).trans (spI_span_le_loc hf hf' hn hm hI hloc hp hIw hv
      (fun h0 => hu'0 (by rw [hu', h0])) u huv u' hu' s' rfl)
    calc ∏ Q ∈ T, redIdealInf q C Bi (placeOf C Q) ^ k Q
        ≤ ∏ Q ∈ T, spI q C.atInf Bi (Cb).atInf (redBasis q Bi) Q.asIdeal ^ k Q :=
          prod_pow_mono T _ _ k fun Q _ => redIdealInf_le_spI q hA Q
      _ ≤ ∏ Q ∈ T, spI q C.atInf Bi (Cb).atInf (redBasis q Bi) (Q.asIdeal ^ k Q) :=
          prod_le_prod T _ _ fun Q _ => spI_pow hf hf' hn hm hI h1 _ _
      _ ≤ spI q C.atInf Bi (Cb).atInf (redBasis q Bi) (∏ Q ∈ T, Q.asIdeal ^ k Q) := spI_prod hf hf' hn hm hI h1 _ _
      _ ≤ spI q C.atInf Bi (Cb).atInf (redBasis q Bi) (Ideal.span {u}) :=
          spI_mono (prod_le_span_gen (L := FF C.atInf) hun T k hkval hT)
  have hu'n : u' ≠ 0 := fun h => hu'0 (by rw [h]; rfl)
  have hcount := count_le_of_mul_prod_le T (fun Q => redIdealInf q C Bi (placeOf C Q)) k
    (fun Q _ => redIdealInf_ne_bot q hA hg Q) s' hs'0 (Ideal.span {u'})
    (by rwa [Ne, Ideal.span_singleton_eq_bot]) hincl w.1.asIdeal hs'w
  -- the two sides
  have hL : divOf Cb ((K.phiInf Cb).symm (u' : FF (Cb).atInf)) hφ'0 (.inr w) =
      (Multiset.count w.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u'})) : ℤ) := by
    rw [divOf_apply]
    change -WithZero.log (w.1.valuation (FF (Cb).atInf) (K.phiInf Cb ((K.phiInf Cb).symm (u' : FF (Cb).atInf)))) = _
    rw [RingEquiv.apply_symm_apply]
    change -WithZero.log (w.1.valuation (FF (Cb).atInf) (algebraMap (K.OC (Cb).atInf) (FF (Cb).atInf) u')) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap, Risch.G5.intValuation_eq_count w.1 hu'n, WithZero.log_exp, neg_neg]
  have hR : redDiv q C B Bi E (.inr w) = ∑ Q ∈ T, (k Q : ℤ) *
      Multiset.count w.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdealInf q C Bi (placeOf C Q))) := by
    rw [redDiv, Finsupp.sum_apply, Finsupp.sum]
    rw [← Finset.sum_preimage (placeOf C) E.support placeOf_injective.injOn]
    · refine Finset.sum_congr rfl fun Q _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul, ← hkQ, redPlace_placeOf_inr]
    · rintro P - hP
      rw [Finsupp.smul_apply]
      rcases P with v' | w'
      · by_cases hx : algebraMap ℚ[X] (K.OC C) X ∈ v'.asIdeal
        · rw [redPlace_inr_of_mem q B v' hx, smul_zero]
        · exact absurd (exists_placeOf (.inl v') fun v'' h => by
            cases h; exact hx) hP
      · exact absurd (exists_placeOf (.inr w') fun v'' h => by cases h) hP
  rw [hL, hR]
  exact_mod_cast hcount

end S2

end Risch.GC.C5c
