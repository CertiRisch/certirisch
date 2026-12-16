import Risch.GC.C5c.RedS9c

/-!
# ADR 0065 C5c-4, L5 (`checkI_of_redDiv`): check (i) from `Ē = d·Ā`

`CheckI` is multiplicative (`CheckI_mul`, `CheckI_pow`, `CheckI_prod`). From `redDiv E = d·Ā` (with `E ≥ 0`), every
place `P` of `E` has `redPlace P = deg P · Ā` (flatness), so `E` is affine and S9b applies to each factor of
`normCoord E c`; the exponents add up to `deg E = d`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

section CheckI

variable {R : DegOnePrime ℚ} [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]}

lemma exists_lift_of_isInt (hR : R.Realizes σ) {u : ℚ[X]} (h : ∀ i, R.isInt (u.coeff i) = true) :
    ∃ u' : (Zq R.p)[X], u = u'.map (Zq R.p).subtype := by
  refine ⟨u.toSubring (Zq R.p) fun a ha => ?_, (Polynomial.map_toSubring _ _ _).symm⟩
  obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
  exact (isInt_iff_Zq hR _).1 (h n)

lemma CheckI_mul (hR : R.Realizes σ) {u w : ℚ[X]} {a : ℚ} {m n : ℕ} (hu : Risch.AlgC.M4.CheckI R u a m)
    (hw : Risch.AlgC.M4.CheckI R w a n) : Risch.AlgC.M4.CheckI R (u * w) a (m + n) := by
  obtain ⟨u', rfl⟩ := exists_lift_of_isInt hR hu.1
  obtain ⟨w', rfl⟩ := exists_lift_of_isInt hR hw.1
  refine ⟨fun i => ?_, ?_⟩
  · rw [← Polynomial.map_mul, Polynomial.coeff_map]; exact (isInt_iff_Zq hR _).2 ((u' * w').coeff i).2
  · rw [← Polynomial.map_mul, resPoly_map hR, Polynomial.map_mul, ← resPoly_map hR, ← resPoly_map hR, hu.2, hw.2,
      pow_add]

lemma CheckI_one (hR : R.Realizes σ) (a : ℚ) : Risch.AlgC.M4.CheckI R 1 a 0 := by
  have h1 : (1 : ℚ[X]) = (1 : (Zq R.p)[X]).map (Zq R.p).subtype := by simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [h1, Polynomial.coeff_map]; exact (isInt_iff_Zq hR _).2 ((1 : (Zq R.p)[X]).coeff i).2
  · rw [h1, resPoly_map hR]; simp

lemma CheckI_pow (hR : R.Realizes σ) {u : ℚ[X]} {a : ℚ} {m : ℕ} (hu : Risch.AlgC.M4.CheckI R u a m) (k : ℕ) :
    Risch.AlgC.M4.CheckI R (u ^ k) a (m * k) := by
  induction k with
  | zero => simpa using CheckI_one hR a
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact CheckI_mul hR ih hu

lemma CheckI_prod (hR : R.Realizes σ) {ι : Type*} (s : Finset ι) (u : ι → ℚ[X]) (a : ℚ) (m : ι → ℕ)
    (h : ∀ i ∈ s, Risch.AlgC.M4.CheckI R (u i) a (m i)) :
    Risch.AlgC.M4.CheckI R (∏ i ∈ s, u i) a (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CheckI_one hR a
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact CheckI_mul hR (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end CheckI

section L5

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

/-- A place of `E` with `redDiv E = d·Ā` reduces to `deg P · Ā`. -/
lemma redPlace_single_of (q : ℕ) [Fact q.Prime]
    [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]
    (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (wA : HeightOneSpectrum (K.OC (redCurve q C))) (hwA1 : placeDeg (redCurve q C) (.inl wA) = 1)
    (E : K.Divisor C) (hE0 : 0 ≤ E) (d : ℕ)
    (hred : redDiv q C B Bi E = (d : ℤ) • Finsupp.single (.inl wA) 1) (P : K.Place C) (hP : 0 < E P) :
    redPlace q C B Bi P = (placeDeg C P : ℤ) • Finsupp.single (.inl wA) 1 := by
  classical
  have hle : ∀ Q, E P * redPlace q C B Bi P Q ≤ redDiv q C B Bi E Q := fun Q => by
    rw [redDiv_apply]
    unfold Finsupp.sum
    exact Finset.single_le_sum (f := fun P' => E P' * redPlace q C B Bi P' Q)
      (fun P' _ => mul_nonneg (hE0 P') (redPlace_nonneg q P' Q)) (Finsupp.mem_support_iff.2 hP.ne')
  have hzero : ∀ Q, Q ≠ .inl wA → redPlace q C B Bi P Q = 0 := fun Q hQ => by
    have h1 := hle Q
    rw [hred, Finsupp.smul_apply, Finsupp.single_eq_of_ne hQ, smul_zero] at h1
    have h2 := redPlace_nonneg q (B := B) (Bi := Bi) P Q
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
    nlinarith
  set k := redPlace q C B Bi P (.inl wA)
  have hform : redPlace q C B Bi P = k • Finsupp.single (.inl wA) 1 := by
    ext Q
    by_cases hQ : Q = .inl wA
    · subst hQ; simp [k]
    · rw [hzero Q hQ, Finsupp.smul_apply, Finsupp.single_eq_of_ne hQ, smul_zero]
  have hdeg := deg_redPlace_eq q hA hg P
  rw [hform, deg_zsmul, deg_single, hwA1, Nat.cast_one, mul_one, mul_one] at hdeg
  rw [hform, hdeg]

/-- **L5 (`checkI_of_redDiv`).** From `redDiv E = d·Ā` with `E ≥ 0`: `E` is affine and check (i) holds for any
`c ∈ O_(p)` with `c̄ − γ̄ ∈ Ā`. -/
theorem checkI_of_redDiv (R : DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ)
    [Fact (Irreducible (redCurve R.p C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]
    (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC R.p C B mc Bi mci δ = true)
    (wA : HeightOneSpectrum (K.OC (redCurve R.p C))) (hwA1 : placeDeg (redCurve R.p C) (.inl wA) = 1)
    (E : K.Divisor C) (hE0 : 0 ≤ E) (d : ℕ)
    (hred : redDiv R.p C B Bi E = (d : ℤ) • Finsupp.single (.inl wA) 1)
    {u : Fin C.n → ℚ[X]} (hu : ∀ i, IntP R.p (u i)) (c : K.OC C) (hc : (c : FF C) = LamF C B u)
    (γ : ℚ) (hγ : pIntK R γ = true)
    (hcγ : ∀ z : K.OC (redCurve R.p C), (z : FF (redCurve R.p C)) = LamK C (redCurve R.p C) (redBasis R.p B) u -
      algebraMap (Kbar R.p)[X] (FF (redCurve R.p C)) (redK R.p (Polynomial.C γ)) → z ∈ wA.asIdeal) :
    (∀ w, E (.inr w) = 0) ∧ Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E c) γ d := by
  classical
  have hsingle := redPlace_single_of R.p hA hg wA hwA1 E hE0 d hred
  have haff : ∀ w, E (.inr w) = 0 := fun w => by
    by_contra hw
    have hpos : 0 < E (.inr w) := lt_of_le_of_ne (hE0 _) (Ne.symm hw)
    have h1 := congrArg (fun F => F (.inl wA)) (hsingle _ hpos)
    simp only [redPlace_inr_inl, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
    have := one_le_placeDeg (C := C) (.inr w)
    omega
  refine ⟨haff, ?_⟩
  -- each factor
  have hfac : ∀ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
      Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.charpolyAt C v c ^ (E (.inl v)).toNat) γ
        (placeDeg C (.inl v) * (E (.inl v)).toNat) := fun v hv => by
    have hpos : 0 < E (.inl v) := by
      rw [Finset.mem_preimage, Finsupp.mem_support_iff] at hv
      exact lt_of_le_of_ne (hE0 _) (Ne.symm hv)
    exact CheckI_pow hR (checkI_charpolyAt R σ hR hA hg v wA (hsingle _ hpos) hu c hc γ hγ hcγ) _
  have hprod := CheckI_prod hR _ _ γ _ hfac
  -- the exponents add up to `d`
  have hdegE : Divisor.deg C E = d := by
    have h1 := deg_redDiv R.p (B := B) (Bi := Bi) E
    rw [hred, deg_zsmul, deg_single, hwA1, Nat.cast_one, mul_one, mul_one] at h1
    rw [h1]
    show E.sum (fun P m => m * (placeDeg C P : ℤ)) = _
    exact Finsupp.sum_congr fun P _ => by rw [deg_redPlace_eq R.p hA hg P]
  have hsum : ((∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
      placeDeg C (.inl v) * (E (.inl v)).toNat : ℕ) : ℤ) = d := by
    rw [← hdegE]
    unfold Divisor.deg Finsupp.sum
    push_cast
    rw [← Finset.sum_preimage (Sum.inl) E.support Sum.inl_injective.injOn (fun P => E P * (placeDeg C P : ℤ))
      (fun P _ hP => by
        rcases P with v | w
        · exact absurd ⟨v, rfl⟩ hP
        · rw [haff w, zero_mul])]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Int.toNat_of_nonneg (hE0 _), mul_comm]
  have hd : (∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
      placeDeg C (.inl v) * (E (.inl v)).toNat) = d := by exact_mod_cast hsum
  rw [hd] at hprod
  exact hprod

end L5

end Risch.GC.C5c
