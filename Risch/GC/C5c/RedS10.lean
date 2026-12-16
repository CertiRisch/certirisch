import Risch.GC.C5c.RedS8

/-!
# ADR 0065 C5c-3: per-place flatness (S7's corollary) and S10 (review L-2)

* `deg_redPlace_eq`: `deg redPlace P = deg P` for every place. The witness divisor `Z = div f + d·x_∞ ∋ P` (or `x_∞`
  for `P` at infinity) has `deg redDiv Z = deg Z` by S6 and S7, and each place obeys S5's inequality.
* `redPlace_eq_single`: a place of degree 1 reduces to a single place.
* `redPlace_rational` (S10): for a degree-1 finite place `A` with `x(A) = x_A` `p`-integral, `redPlace A` is one
  finite place, and `x̄ − x̄_A` vanishes there.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

/-- S7 for a polynomial. -/
lemma redDiv_divOf_poly (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    {f : ℚ[X]} (hfI : IntP q f) (hf : f ≠ 0) (hr : redK q f ≠ 0) :
    redDiv q C B Bi (divOf C (algebraMap ℚ[X] (FF C) f) (algebraMap_poly_ne_zero hf)) =
      divOf Cb (algebraMap (Kbar q)[X] (FF Cb) (redK q f)) (algebraMap_poly_ne_zero hr) := by
  classical
  obtain ⟨hwF, hwK⟩ := LamF_LamK_poly q hA hg f
  have hwI : ∀ i : Fin C.n, IntP q (if (i : ℕ) = 0 then f else 0) := fun i => by
    split_ifs
    · exact hfI
    · exact IntP_zero
  have hw0 : LamF C B (fun i : Fin C.n => if (i : ℕ) = 0 then f else 0) ≠ 0 := by
    rw [hwF]; exact algebraMap_poly_ne_zero hf
  have hwK0 : LamK C Cb (redBasis q B) (fun i : Fin C.n => if (i : ℕ) = 0 then f else 0) ≠ 0 := by
    rw [hwK]; exact algebraMap_poly_ne_zero hr
  have h := redDiv_divOf_LamF q hA hg hwI hw0 hwK0
  have e1 : divOf C (algebraMap ℚ[X] (FF C) f) (algebraMap_poly_ne_zero hf) =
      divOf C (LamF C B (fun i : Fin C.n => if (i : ℕ) = 0 then f else 0)) hw0 :=
    divOf_eq _ fun P => by rw [← hwF]; exact val_divOf hw0 P
  have e2 : divOf Cb (algebraMap (Kbar q)[X] (FF Cb) (redK q f)) (algebraMap_poly_ne_zero hr) =
      divOf Cb (LamK C Cb (redBasis q B) (fun i : Fin C.n => if (i : ℕ) = 0 then f else 0)) hwK0 :=
    divOf_eq _ fun P => by rw [← hwK]; exact val_divOf hwK0 P
  rw [e1, e2, h]

/-- If `deg redDiv E = deg E` for `E ≥ 0`, every place in `E`'s support is flat. -/
lemma flat_of_deg_eq (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    {E : K.Divisor C} (hE : 0 ≤ E) (hd : Divisor.deg Cb (redDiv q C B Bi E) = Divisor.deg C E)
    {P : K.Place C} (hP : 0 < E P) :
    Divisor.deg Cb (redPlace q C B Bi P) = placeDeg C P := by
  classical
  have hle : ∀ P', Divisor.deg Cb (redPlace q C B Bi P') ≤ placeDeg C P' := fun P' => by
    have := deg_redPlace_le q hA hg P'; rwa [deg_single, one_mul] at this
  rw [deg_redDiv] at hd
  unfold Divisor.deg Finsupp.sum at hd
  have hterm := (Finset.sum_eq_sum_iff_of_le (fun P' _ => mul_le_mul_of_nonneg_left (hle P') (hE P'))).1 hd P
    (Finsupp.mem_support_iff.2 hP.ne')
  exact mul_left_cancel₀ hP.ne' hterm

/-- **Flatness.** `deg redPlace P = deg P` for every place `P`. -/
theorem deg_redPlace_eq (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (P : K.Place C) : Divisor.deg Cb (redPlace q C B Bi P) = placeDeg C P := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  rcases P with v | w
  · obtain ⟨f, d, hf, hgb, hfI, hd, hC, -⟩ := exists_witness q hA hg (.inl v)
    set Z := divOf C (algebraMap ℚ[X] (FF C) f) (algebraMap_poly_ne_zero hf) + (d : ℤ) • xInf C
    have hZ0 : 0 ≤ Z := polyZ_nonneg hf hd
    have hZP : 0 < Z (.inl v) := by
      have := hC (.inl v); rw [Finsupp.single_eq_same] at this; omega
    refine flat_of_deg_eq q hA hg hZ0 ?_ hZP
    simp only [Z]
    rw [redDiv_add, redDiv_divOf_poly q hA hg hfI hf hgb, redDiv_zsmul, redDiv_xInf q hA hg, deg_add, deg_add,
      deg_zsmul, deg_zsmul, deg_divOf hA, deg_divOf hA', deg_xInf, deg_xInf, hn]
  · refine flat_of_deg_eq q hA hg xInf_nonneg ?_ (E := xInf C) ?_
    · rw [redDiv_xInf q hA hg, deg_xInf, deg_xInf, hn]
    · rw [xInf_inr]; exact_mod_cast eInf_pos w

/-- A place of degree 1 reduces to a single place. -/
theorem redPlace_eq_single (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    {P : K.Place C} (h1 : placeDeg C P = 1) : ∃ Q : K.Place Cb, redPlace q C B Bi P = Finsupp.single Q 1 := by
  classical
  have hE := redPlace_nonneg q (B := B) (Bi := Bi) P
  have hd := deg_redPlace_eq q hA hg P
  rw [h1] at hd
  set E := redPlace q C B Bi P
  obtain ⟨Q, hQ⟩ : ∃ Q, E Q ≠ 0 := by
    by_contra h; push Not at h
    have : E = 0 := Finsupp.ext h
    rw [this] at hd; unfold Divisor.deg at hd; simp at hd
  have hQ1 : 1 ≤ E Q := by have := hE Q; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
  have hR : 0 ≤ E - Finsupp.single Q 1 := fun Q' => by
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    · have := hE Q'; simpa using this
  have hdR := deg_nonneg hR
  rw [deg_sub, deg_single, hd, one_mul] at hdR
  have hpd := one_le_placeDeg Q
  have hR0 : Divisor.deg Cb (E - Finsupp.single Q 1) = 0 := by
    rw [deg_sub, deg_single, hd, one_mul]; omega
  exact ⟨Q, sub_eq_zero.1 (eq_zero_of_deg_eq_zero hR hR0)⟩

lemma IntP_C {r : ℚ} (hr : r ∈ Zq q) : IntP q (Polynomial.C r) := fun k => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact hr
  · exact (Zq q).zero_mem

lemma coeff_one_sub (r : ℚ) : (X - Polynomial.C r : ℚ[X]).coeff 1 = 1 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]; simp

/-- **S10 (review L-2).** A degree-1 finite place `A` with `p`-integral `x(A) = x_A` reduces to one finite place,
at which `x̄ − x̄_A` vanishes. -/
theorem redPlace_rational (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (K.OC C)) (h1 : placeDeg C (.inl v) = 1) {xA : ℚ} (hxA : xA ∈ Zq q)
    (hmem : algebraMap ℚ[X] (K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal) :
    ∃ w : HeightOneSpectrum (K.OC Cb), redPlace q C B Bi (.inl v) = Finsupp.single (.inl w) 1 ∧
      algebraMap (Kbar q)[X] (K.OC Cb) (redK q (X - Polynomial.C xA)) ∈ w.asIdeal := by
  classical
  obtain ⟨Q, hQ⟩ := redPlace_eq_single q hA hg h1
  set g : ℚ[X] := X - Polynomial.C xA
  have hgI : IntP q g := by
    simp only [g, sub_eq_add_neg]; exact (IntP_X q).add (IntP_C q hxA).neg
  have hcoe : algebraMap ℚ[X] (FF C) g = ((algebraMap ℚ[X] (K.OC C) g : K.OC C) : FF C) :=
    IsScalarTower.algebraMap_apply ℚ[X] (K.OC C) (FF C) g
  have hvan : v.valuation (FF C) (algebraMap ℚ[X] (FF C) g) < 1 := by
    rw [hcoe]
    exact (val_le_exp_neg_one v hmem).trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  rcases Q with w | w
  · refine ⟨w, hQ, ?_⟩
    have hcount : 0 < Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdeal q C B (.inl v))) := by
      have := congrArg (fun E => E (.inl w)) hQ
      simp only [Finsupp.single_eq_same] at this
      rw [redPlace_inl_inl] at this; omega
    have hle : redIdeal q C B (.inl v) ≤ w.asIdeal :=
      Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.count_pos.1 hcount))
    obtain ⟨y, hy, c, hc, hyr⟩ := redIdeal_mem_of_poly q hA hg v hgI hvan
    have hyO : y = algebraMap (Kbar q)[X] (K.OC Cb) (Polynomial.C c * redK q g) := by
      apply Subtype.ext
      rw [hyr]; exact IsScalarTower.algebraMap_apply (Kbar q)[X] (K.OC Cb) (FF Cb) _
    have hyw := hle hy
    rw [hyO, map_mul] at hyw
    refine (w.isPrime.mem_or_mem hyw).resolve_left fun hCw => w.isPrime.ne_top ?_
    refine Ideal.eq_top_of_isUnit_mem _ hCw (IsUnit.map _ ?_)
    exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hc)
  · exfalso
    have hval := congrArg (fun E => E (.inr w)) hQ
    simp only [Finsupp.single_eq_same] at hval
    by_cases hx : algebraMap ℚ[X] (K.OC C) X ∈ v.asIdeal
    · rw [redPlace_inr_of_mem q B v hx] at hval; exact zero_ne_one hval
    obtain ⟨Q', hQ'⟩ := exists_placeOf (.inl v) fun v' h => by cases h; exact hx
    rw [← hQ', redPlace_placeOf_inr] at hval
    have hQv : Q'.valuation (FF C.atInf) (algebraMap ℚ[X] (FF C.atInf) (reflect 1 g)) < 1 := by
      have hdg : g.natDegree ≤ 1 := by simp only [g]; exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      rw [alg_reflect_eq g hdg, map_mul, ← val_placeOf, hQ']
      have ht : Q'.valuation (FF C.atInf) (xF C.atInf ^ 1) ≤ 1 := by
        rw [map_pow, xF_atInf_eq, IsScalarTower.algebraMap_apply ℚ[X] (K.OC C.atInf) (FF C.atInf)]
        exact pow_le_one₀ zero_le (Q'.valuation_le_one _)
      calc Q'.valuation (FF C.atInf) (xF C.atInf ^ 1) * K.Place.val C (.inl v) (algebraMap ℚ[X] (FF C) g)
          ≤ 1 * K.Place.val C (.inl v) (algebraMap ℚ[X] (FF C) g) := by gcongr
        _ < 1 := by rw [one_mul]; exact hvan
    obtain ⟨y, hy, c, hc, hyr⟩ := redIdealInf_mem_of_poly q hA hg Q' (IntP_reflect hgI _) hQv
    have hle := count_le_of_elem q w.1 (redIdealInf_ne_bot q hA hg Q') hy hc hyr
    have hunit : w.1.valuation (FF (Cb).atInf) (algebraMap (Kbar q)[X] (FF (Cb).atInf) (redK q (reflect 1 g))) = 1 := by
      refine val_unit_inf w _ ?_
      rw [redK_reflect, Polynomial.coeff_reflect, coeff_redK]
      simp only [Polynomial.revAt_le (zero_le_one), Nat.sub_zero, g, coeff_one_sub, Rat.cast_one, map_one]
      exact one_ne_zero
    rw [hunit, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
    generalize (Multiset.count w.1.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (redIdealInf q C Bi (placeOf C Q'))) : ℤ) = k at hle hval
    omega

end Risch.GC.C5c
