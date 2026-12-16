import Risch.GC.C5c.RiemannDiv

/-!
# ADR 0065 C5c-2, L1b part 2: the divisor of an element; the divisor of `q ∈ F[x]` has degree 0 (§19.7)

`divOf a` puts `−log v_P(a)` (the order of `a`) at every place `P`; its support is finite (`a = b/s` with `b, s ∈
OC`). For `q ∈ F[x]`: at a finite place the order is the multiplicity of the place in `q·OC`; at a place `w` at
infinity it is `−deg q · e_w` (`φ(q) = t^{−deg q}·rev(q)(t)` and `rev(q)(0) ≠ 0`). So `div q = (zeros) − deg q·(x)_∞`,
and `deg div q = [FF : F(x)]·deg q − n·deg q`, which is `0` on an accepted curve (`deg_divOf_poly`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Polynomial UniqueFactorizationMonoid

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

local notation "A" => Polynomial F

/-! ## The divisor of an element -/

lemma phiInf_ne_zero {a : FF C} (ha : a ≠ 0) : K.phiInf C a ≠ 0 :=
  (map_ne_zero_iff _ (K.phiInf C).injective).2 ha

lemma val_ne_zero (P : K.Place C) {a : FF C} (ha : a ≠ 0) : K.Place.val C P a ≠ 0 := by
  rcases P with v | w
  · exact (Valuation.ne_zero_iff _).2 ha
  · exact (Valuation.ne_zero_iff _).2 (phiInf_ne_zero ha)

lemma finite_val_ne_one {a : FF C} (ha : a ≠ 0) : {P : K.Place C | K.Place.val C P a ≠ 1}.Finite := by
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (K.OC C)) a
  have hb : b ≠ 0 := by rintro rfl; exact ha (by simp)
  have hs : (s : K.OC C) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  refine ((((finite_setOf_mem hb).union (finite_setOf_mem hs)).image Sum.inl).union
    (Set.finite_range Sum.inr)).subset ?_
  rintro (v | w) hP
  · left
    refine ⟨v, ?_, rfl⟩
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hn
    apply hP
    change v.valuation (FF C) (IsLocalization.mk' (FF C) b s) = 1
    rw [IsFractionRing.mk'_eq_div, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, (v.intValuation_eq_one_iff).2 hn.1,
      (v.intValuation_eq_one_iff).2 hn.2, div_one]
  · right; exact ⟨w, rfl⟩

variable (C) in
/-- The divisor of `a ≠ 0`: `ord_P a = −log v_P(a)` at every place. -/
noncomputable def divOf (a : FF C) (ha : a ≠ 0) : K.Divisor C :=
  Finsupp.ofSupportFinite (fun P => -WithZero.log (K.Place.val C P a))
    ((finite_val_ne_one ha).subset fun P hP h1 => hP (by simp only [h1, WithZero.log_one, neg_zero]))

lemma divOf_apply {a : FF C} (ha : a ≠ 0) (P : K.Place C) :
    divOf C a ha P = -WithZero.log (K.Place.val C P a) := rfl

lemma val_divOf {a : FF C} (ha : a ≠ 0) (P : K.Place C) :
    K.Place.val C P a = WithZero.exp (-(divOf C a ha P)) := by
  rw [divOf_apply, neg_neg, WithZero.exp_log (val_ne_zero P ha)]

/-! ## Degrees -/

lemma deg_sub (D₁ D₂ : K.Divisor C) : Divisor.deg C (D₁ - D₂) = Divisor.deg C D₁ - Divisor.deg C D₂ := by
  have := deg_add (D₁ - D₂) D₂
  rw [sub_add_cancel] at this
  omega

lemma deg_multiset_sum (M : Multiset (K.Divisor C)) : Divisor.deg C M.sum = (M.map (Divisor.deg C)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [deg_zero]
  | cons D M ih => rw [Multiset.sum_cons, deg_add, ih, Multiset.map_cons, Multiset.sum_cons]

lemma deg_zsmul (k : ℤ) (D : K.Divisor C) : Divisor.deg C (k • D) = k * Divisor.deg C D := by
  unfold Divisor.deg
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [smul_eq_mul]; ring

lemma deg_nsmul (m : ℕ) (D : K.Divisor C) : Divisor.deg C (m • D) = m * Divisor.deg C D := by
  rw [← natCast_zsmul, deg_zsmul]

/-! ## A polynomial at infinity -/

/-- `algebraMap F[x] S p = p(algebraMap X)`. -/
lemma algebraMap_eq_eval₂ (S : Type*) [CommRing S] [Algebra A S] [Algebra F S] [IsScalarTower F A S] (p : A) :
    algebraMap A S p = eval₂ (algebraMap F S) (algebraMap A S X) p :=
  (eval₂_algebraMap_X p (IsScalarTower.toAlgHom F A S)).symm

/-- `φ(q(x)) = q(1/t)`. -/
lemma phi_poly_eq (q : A) :
    K.phiInf C (algebraMap A (FF C) q) = eval₂ (algebraMap F (FF C.atInf)) (xF C.atInf)⁻¹ q := by
  have h := Polynomial.hom_eval₂ q (algebraMap F (FF C)) (K.phiInf C : FF C →+* FF C.atInf) (xF C)
  simp only [RingHom.coe_coe] at h
  rw [algebraMap_eq_eval₂ (FF C) q, ← xF_eq_algebraMap (C := C), h, K.phiInf_xF]
  congr 1
  ext c
  exact K.phiInf_const C c

/-- A polynomial with nonzero constant term is a unit at every place at infinity. -/
lemma val_unit_inf (w : K.InfPlace C) (r : A) (hr : r.coeff 0 ≠ 0) :
    w.1.valuation (FF C.atInf) (algebraMap A (FF C.atInf) r) = 1 := by
  rw [IsScalarTower.algebraMap_apply A (K.OC C.atInf) (FF C.atInf), HeightOneSpectrum.valuation_of_algebraMap,
    w.1.intValuation_eq_one_iff]
  intro hmem
  obtain ⟨s, hs⟩ : X ∣ r - Polynomial.C (r.coeff 0) := Polynomial.X_dvd_sub_C
  have hc : algebraMap A (K.OC C.atInf) (Polynomial.C (r.coeff 0)) ∈ w.1.asIdeal := by
    have : Polynomial.C (r.coeff 0) = r - X * s := by rw [← hs]; ring
    rw [this, map_sub, map_mul]
    exact sub_mem hmem (Ideal.mul_mem_right _ _ w.2)
  have hu : IsUnit (algebraMap A (K.OC C.atInf) (Polynomial.C (r.coeff 0))) :=
    (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hr)).map _
  exact w.1.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hc hu)

/-- `ord_w q = −deg q · e_w` at a place at infinity. -/
lemma val_phi_poly (w : K.InfPlace C) {q : A} (hq : q ≠ 0) :
    w.1.valuation (FF C.atInf) (K.phiInf C (algebraMap A (FF C) q)) =
      WithZero.exp ((q.natDegree : ℤ) * eInf C w) := by
  have hT : xF C.atInf ≠ 0 := xF_atInf_ne_zero C
  let _ : Invertible (xF C.atInf)⁻¹ := invertibleOfNonzero (inv_ne_zero hT)
  have h := eval₂_reverse_mul_pow (algebraMap F (FF C.atInf)) (xF C.atInf)⁻¹ q
  rw [invOf_eq_inv, inv_inv] at h
  have hr : eval₂ (algebraMap F (FF C.atInf)) (xF C.atInf) q.reverse = algebraMap A (FF C.atInf) q.reverse := by
    rw [algebraMap_eq_eval₂ (FF C.atInf), ← xF_atInf_eq C]
  rw [phi_poly_eq, ← h, hr, map_mul, map_pow, map_inv₀, val_xF_atInf,
    val_unit_inf w _ (by rw [Polynomial.coeff_zero_reverse]; exact Polynomial.leadingCoeff_ne_zero.2 hq), one_mul,
    ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul]

/-! ## The divisor of `q ∈ F[x]` -/

section Poly

lemma algebraMap_poly_ne_zero {q : A} (hq : q ≠ 0) : algebraMap A (FF C) q ≠ 0 :=
  (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A (FF C))).2 hq

lemma algebraMap_OC_poly_ne_zero {q : A} (hq : q ≠ 0) : algebraMap A (K.OC C) q ≠ 0 :=
  (map_ne_zero_iff _ (K.algebraMap_OC_injective C)).2 hq

variable (C) in
/-- The prime factors of `q·OC`. -/
noncomputable abbrev NFq (q : A) : Multiset (Ideal (K.OC C)) := normalizedFactors (Ideal.span {algebraMap A (K.OC C) q})

lemma mem_NFq {q : A} {P : Ideal (K.OC C)} (hP : P ∈ NFq C q) : P.IsPrime ∧ P ≠ ⊥ := by
  have hpr := prime_of_normalized_factor P hP
  exact ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩

variable (C) in
/-- The prime factors of `q·OC`, as places. -/
noncomputable def zerosq (q : A) : Multiset (HeightOneSpectrum (K.OC C)) :=
  (NFq C q).pmap (fun P h => (⟨P, h.1, h.2⟩ : HeightOneSpectrum (K.OC C))) fun _ hP => mem_NFq hP

lemma zerosq_map {q : A} : (zerosq C q).map HeightOneSpectrum.asIdeal = NFq C q := by
  rw [zerosq, Multiset.map_pmap]
  exact (Multiset.pmap_eq_map _ id _ _).trans (Multiset.map_id _)

lemma count_zerosq {q : A} [DecidableEq (HeightOneSpectrum (K.OC C))] (v : HeightOneSpectrum (K.OC C)) :
    (zerosq C q).count v = (NFq C q).count v.asIdeal := by
  classical
  rw [← zerosq_map, Multiset.count_map_eq_count' _ _ (fun a b h => HeightOneSpectrum.ext_iff.2 h)]

/-- A multiset of finite places, as a divisor. -/
noncomputable def ofFin (M : Multiset (HeightOneSpectrum (K.OC C))) : K.Divisor C :=
  (M.map fun v => Finsupp.single (Sum.inl v : K.Place C) (1 : ℤ)).sum

lemma ofFin_inl [DecidableEq (HeightOneSpectrum (K.OC C))] (M : Multiset (HeightOneSpectrum (K.OC C)))
    (v₀ : HeightOneSpectrum (K.OC C)) : ofFin M (.inl v₀) = M.count v₀ := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp [ofFin]
  | cons v M ih =>
    rw [ofFin, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ← ofFin, ih, Multiset.count_cons,
      Finsupp.single_apply]
    by_cases h : v = v₀
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]

lemma ofFin_inr (M : Multiset (HeightOneSpectrum (K.OC C))) (w : K.InfPlace C) : ofFin M (.inr w) = 0 := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp [ofFin]
  | cons v M ih =>
    rw [ofFin, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ← ofFin, ih, Finsupp.single_apply]
    simp

lemma deg_ofFin (M : Multiset (HeightOneSpectrum (K.OC C))) :
    Divisor.deg C (ofFin M) = (M.map fun v => (Module.finrank F (K.OC C ⧸ v.asIdeal) : ℤ)).sum := by
  rw [ofFin, deg_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun v _ => ?_
  simp only [Function.comp_apply, deg_single, one_mul]
  rfl

/-- `div q = (zeros of q) − deg q · (x)_∞`. -/
lemma divOf_poly {q : A} (hq : q ≠ 0) :
    divOf C (algebraMap A (FF C) q) (algebraMap_poly_ne_zero hq) =
      ofFin (zerosq C q) - (q.natDegree : ℤ) • xInf C := by
  classical
  ext (v | w)
  · rw [divOf_apply, Finsupp.sub_apply, Finsupp.smul_apply, xInf_inl, smul_zero, sub_zero, ofFin_inl,
      count_zerosq]
    change -WithZero.log (v.valuation (FF C) (algebraMap A (FF C) q)) = _
    rw [IsScalarTower.algebraMap_apply A (K.OC C) (FF C), HeightOneSpectrum.valuation_of_algebraMap,
      Risch.G5.intValuation_eq_count v (algebraMap_OC_poly_ne_zero hq), WithZero.log_exp, neg_neg]
  · rw [divOf_apply, Finsupp.sub_apply, Finsupp.smul_apply, xInf_inr, ofFin_inr, zero_sub, smul_eq_mul]
    change -WithZero.log (w.1.valuation (FF C.atInf) (K.phiInf C (algebraMap A (FF C) q))) = _
    rw [val_phi_poly w hq, WithZero.log_exp]

/-- **L1b.** `deg div q = [FF : F(x)]·deg q − n·deg q`. -/
theorem deg_divOf_poly {q : A} (hq : q ≠ 0) :
    Divisor.deg C (divOf C (algebraMap A (FF C) q) (algebraMap_poly_ne_zero hq)) =
      ((Module.finrank (RatFunc F) (FF C) : ℤ) - C.n) * q.natDegree := by
  rw [divOf_poly hq, deg_sub, deg_zsmul, deg_xInf, deg_ofFin]
  have h := sum_finrank_factors (C := C) q hq
  have : ((zerosq C q).map fun v => (Module.finrank F (K.OC C ⧸ v.asIdeal) : ℤ)).sum =
      (((NFq C q).map fun P => Module.finrank F (K.OC C ⧸ P)).sum : ℕ) := by
    rw [Nat.cast_multiset_sum, Multiset.map_map, ← zerosq_map, Multiset.map_map]
    rfl
  rw [this, h]
  push_cast
  ring

end Poly

end Risch.GC.C5c
