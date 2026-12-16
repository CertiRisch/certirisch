import Risch.GC.C5c.RedTight

/-!
# ADR 0065 C5c-3, S5: `deg redPlace P ≤ deg P` (§19.24)

For a place `P` of `C`, pick a `p`-integral polynomial `f` with nonzero reduction `ḡ` and `d = deg f`: a primitive
polynomial in `P ∩ ℚ[x]` for `P` finite, `f = 1` with `d = 1` for `P` at infinity. Then
`P ≤ div f + d·x_∞` on `C` and `redPlace P ≤ div ḡ + d·x̄_∞` on `C̄` (part (d)'s elements of `redIdeal`,
`redIdealInf`), so `ℓ` is tight on both (`tight_le`); `ℓ(m·x_∞) = ℓ(m·x̄_∞)`, and part (c) gives
`ℓ(m·x_∞ − P) ≤ ℓ(m·x̄_∞ − redPlace P)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

section Generic

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {D : Curve F} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)]

/-- `reflect_d(g)(t) = t^d·φ(g)`. -/
lemma alg_reflect_eq (g : F[X]) {d : ℕ} (hd : g.natDegree ≤ d) :
    algebraMap F[X] (FF D.atInf) (reflect d g) = xF D.atInf ^ d * K.phiInf D (algebraMap F[X] (FF D) g) := by
  rw [phi_poly_eq, tpow_eval_inv g d hd]

lemma polyZ_inl_ge {g : F[X]} (hg : g ≠ 0) (d : ℕ) (v : HeightOneSpectrum (K.OC D)) {k : ℤ}
    (h : v.valuation (FF D) (algebraMap F[X] (FF D) g) ≤ WithZero.exp (-k)) :
    k ≤ (divOf D (algebraMap F[X] (FF D) g) (algebraMap_poly_ne_zero hg) + (d : ℤ) • xInf D) (.inl v) := by
  rw [Finsupp.add_apply, Finsupp.smul_apply, xInf_inl, smul_zero, add_zero, divOf_apply]
  have hne : K.Place.val D (.inl v) (algebraMap F[X] (FF D) g) ≠ 0 := val_ne_zero _ (algebraMap_poly_ne_zero hg)
  change v.valuation (FF D) (algebraMap F[X] (FF D) g) ≤ _ at h
  have h' : K.Place.val D (.inl v) (algebraMap F[X] (FF D) g) ≤ WithZero.exp (-k) := h
  rw [← WithZero.exp_log hne, WithZero.exp_le_exp] at h'
  omega

lemma polyZ_inr_ge {g : F[X]} (hg : g ≠ 0) {d : ℕ} (hd : g.natDegree ≤ d) (w : K.InfPlace D) {k : ℤ}
    (h : w.1.valuation (FF D.atInf) (algebraMap F[X] (FF D.atInf) (reflect d g)) ≤ WithZero.exp (-k)) :
    k ≤ (divOf D (algebraMap F[X] (FF D) g) (algebraMap_poly_ne_zero hg) + (d : ℤ) • xInf D) (.inr w) := by
  rw [Finsupp.add_apply, Finsupp.smul_apply, xInf_inr, smul_eq_mul]
  have hval := val_divOf (algebraMap_poly_ne_zero hg) (.inr w)
  change w.1.valuation (FF D.atInf) (K.phiInf D (algebraMap F[X] (FF D) g)) = _ at hval
  rw [alg_reflect_eq g hd, map_mul, map_pow, val_xF_atInf, hval, ← WithZero.exp_nsmul, ← WithZero.exp_add,
    WithZero.exp_le_exp] at h
  simp only [nsmul_eq_mul] at h
  linarith

end Generic

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

lemma val_C_mul_red {D : Curve (Kbar q)} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF D)]
    (v : HeightOneSpectrum (K.OC D)) {c : Kbar q} (hc : c ≠ 0) (r : (Kbar q)[X]) :
    v.valuation (FF D) (algebraMap (Kbar q)[X] (FF D) (Polynomial.C c * r)) =
      v.valuation (FF D) (algebraMap (Kbar q)[X] (FF D) r) := by
  rw [map_mul, map_mul, val_C_red q v hc, one_mul]

/-- The count of a prime in a nonzero ideal containing `c·r` is at most the order of `r`. -/
lemma count_le_of_elem {D : Curve (Kbar q)} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar q)) (FF D)] (v : HeightOneSpectrum (K.OC D)) {I : Ideal (K.OC D)}
    (hI : I ≠ ⊥) {y : K.OC D} (hy : y ∈ I) {c : Kbar q} (hc : c ≠ 0) {r : (Kbar q)[X]}
    (hyr : (y : FF D) = algebraMap (Kbar q)[X] (FF D) (Polynomial.C c * r)) :
    v.valuation (FF D) (algebraMap (Kbar q)[X] (FF D) r) ≤
      WithZero.exp (-(Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors I) : ℤ)) := by
  rw [← val_C_mul_red q v hc, ← hyr]
  exact (HeightOneSpectrum.valuation_of_algebraMap (K := FF D) v y).trans_le (intValuation_le_of_mem v hI hy)

lemma redPlace_inl_inl (v : HeightOneSpectrum (K.OC C)) (w : HeightOneSpectrum (K.OC Cb)) :
    redPlace q C B Bi (.inl v) (.inl w) =
      (Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdeal q C B (.inl v))) : ℤ) := by
  classical
  simp only [redPlace, Finsupp.add_apply, factorsFin_inl_apply]
  split_ifs
  · rw [Finsupp.coe_zero, Pi.zero_apply, add_zero]
  · rw [factorsInf_inl, add_zero]

lemma placeOf_inr (w : K.InfPlace C) : placeOf C w.1 = .inr w := by
  unfold placeOf; rw [dif_pos w.2]; rfl

lemma IntP_intPoly (f : ℤ[X]) : IntP q (f.map (algebraMap ℤ ℚ)) := fun k => by
  rw [Polynomial.coeff_map, algebraMap_int_eq, eq_intCast]; exact intCast_mem (Zq q) _

lemma redK_intPoly (f : ℤ[X]) :
    redK q (f.map (algebraMap ℤ ℚ)) = Polynomial.mapRingHom (Int.castRingHom (Kbar q)) f := by
  rw [← redK_intCast (q := q) f, algebraMap_int_eq, Polynomial.coe_mapRingHom]

lemma val_le_exp_neg_one {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] (v : HeightOneSpectrum (K.OC D)) {y : K.OC D}
    (hy : y ∈ v.asIdeal) : v.valuation (FF D) (y : FF D) ≤ WithZero.exp (-1 : ℤ) := by
  refine (HeightOneSpectrum.valuation_of_algebraMap (K := FF D) v y).trans_le ?_
  have := (v.intValuation_le_pow_iff_mem y 1).2 (by rwa [pow_one])
  simpa using this

/-- **The witness polynomial.** -/
lemma exists_witness (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (P : K.Place C) :
    ∃ (f : ℚ[X]) (d : ℕ) (hf : f ≠ 0) (hgb : redK q f ≠ 0), IntP q f ∧ f.natDegree ≤ d ∧
      Finsupp.single P 1 ≤ divOf C (algebraMap ℚ[X] (FF C) f) (algebraMap_poly_ne_zero hf) + (d : ℤ) • xInf C ∧
      redPlace q C B Bi P ≤
        divOf Cb (algebraMap (Kbar q)[X] (FF Cb) (redK q f)) (algebraMap_poly_ne_zero hgb) + (d : ℤ) • xInf Cb := by
  classical
  rcases P with v | w
  · have hμ : genUnder v.asIdeal ∈ v.asIdeal.under ℚ[X] := by
      rw [← span_genUnder]; exact Ideal.mem_span_singleton_self _
    have hJ0 : v.asIdeal.under ℚ[X] ≠ ⊥ := fun h =>
      genUnder_ne_zero v.asIdeal v.ne_bot (by rw [h] at hμ; exact (Submodule.mem_bot _).1 hμ)
    have : (v.asIdeal.under ℚ[X]).IsPrime := Ideal.IsPrime.under ℚ[X] v.asIdeal
    obtain ⟨f, hfJ, hfr⟩ := exists_primitive_mem q (v.asIdeal.under ℚ[X]) hJ0
    set fq := f.map (algebraMap ℤ ℚ)
    have hgb : redK q fq ≠ 0 := by rw [redK_intPoly]; exact hfr
    have hf0 : fq ≠ 0 := fun h => hgb (by rw [h, redK_zero])
    have hI : IntP q fq := IntP_intPoly q f
    have hmem : algebraMap ℚ[X] (K.OC C) fq ∈ v.asIdeal := hfJ
    have hcoe : algebraMap ℚ[X] (FF C) fq = ((algebraMap ℚ[X] (K.OC C) fq : K.OC C) : FF C) :=
      IsScalarTower.algebraMap_apply ℚ[X] (K.OC C) (FF C) fq
    have hle1 : v.valuation (FF C) (algebraMap ℚ[X] (FF C) fq) ≤ WithZero.exp (-1 : ℤ) := by
      rw [hcoe]; exact val_le_exp_neg_one v hmem
    have hvan : v.valuation (FF C) (algebraMap ℚ[X] (FF C) fq) < 1 :=
      hle1.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
    refine ⟨fq, fq.natDegree, hf0, hgb, hI, le_rfl, ?_, ?_⟩
    · intro P'
      by_cases hP : P' = .inl v
      · subst hP; rw [Finsupp.single_eq_same]; exact polyZ_inl_ge hf0 _ v hle1
      · rw [Finsupp.single_apply, if_neg (Ne.symm hP)]; exact polyZ_nonneg hf0 le_rfl P'
    · rintro (w' | w')
      · rw [redPlace_inl_inl]
        obtain ⟨y, hy, c, hc, hyr⟩ := redIdeal_mem_of_poly q hA hg v hI hvan
        exact polyZ_inl_ge hgb _ w' (count_le_of_elem q w' (redIdeal_ne_bot q hA hg v) hy hc hyr)
      · by_cases hx : algebraMap ℚ[X] (K.OC C) X ∈ v.asIdeal
        · rw [redPlace_inr_of_mem q B v hx]
          exact polyZ_nonneg hgb (natDegree_redK_le (q := q) fq) _
        · obtain ⟨Q, hQ⟩ := exists_placeOf (.inl v) fun v' h => by cases h; exact hx
          rw [← hQ, redPlace_placeOf_inr]
          have hQv : Q.valuation (FF C.atInf) (algebraMap ℚ[X] (FF C.atInf) (reflect fq.natDegree fq)) < 1 := by
            rw [alg_reflect_eq fq le_rfl, map_mul, ← val_placeOf, hQ]
            have ht : Q.valuation (FF C.atInf) (xF C.atInf ^ fq.natDegree) ≤ 1 := by
              rw [map_pow, xF_atInf_eq, IsScalarTower.algebraMap_apply ℚ[X] (K.OC C.atInf) (FF C.atInf)]
              exact pow_le_one₀ zero_le (Q.valuation_le_one _)
            calc Q.valuation (FF C.atInf) (xF C.atInf ^ fq.natDegree) * K.Place.val C (.inl v) (algebraMap ℚ[X] (FF C) fq)
                ≤ 1 * K.Place.val C (.inl v) (algebraMap ℚ[X] (FF C) fq) := by gcongr
              _ < 1 := by rw [one_mul]; exact hvan
          obtain ⟨y, hy, c, hc, hyr⟩ := redIdealInf_mem_of_poly q hA hg Q (IntP_reflect hI _) hQv
          rw [redK_reflect] at hyr
          exact polyZ_inr_ge hgb (natDegree_redK_le (q := q) fq) w'
            (count_le_of_elem q w'.1 (redIdealInf_ne_bot q hA hg Q) hy hc hyr)
  · -- `P` at infinity: `f = 1`, `d = 1`
    have h1 : redK q (1 : ℚ[X]) = 1 := by
      have := redK_C_natCast q 1; simpa using this
    have hgb : redK q (1 : ℚ[X]) ≠ 0 := by rw [h1]; exact one_ne_zero
    have hX : reflect 1 (1 : ℚ[X]) = X := by
      rw [show (1 : ℚ[X]) = Polynomial.C 1 * X ^ 0 by simp, Polynomial.reflect_C_mul_X_pow]; simp
    have hXb : reflect 1 (redK q (1 : ℚ[X])) = X := by
      rw [h1, show (1 : (Kbar q)[X]) = Polynomial.C 1 * X ^ 0 by simp, Polynomial.reflect_C_mul_X_pow]; simp
    have htw : algebraMap ℚ[X] (FF C.atInf) X = ((algebraMap ℚ[X] (K.OC C.atInf) X : K.OC C.atInf) : FF C.atInf) :=
      IsScalarTower.algebraMap_apply ℚ[X] (K.OC C.atInf) (FF C.atInf) X
    have hle1 : w.1.valuation (FF C.atInf) (algebraMap ℚ[X] (FF C.atInf) (reflect 1 (1 : ℚ[X]))) ≤
        WithZero.exp (-1 : ℤ) := by
      rw [hX, htw]; exact val_le_exp_neg_one w.1 w.2
    refine ⟨1, 1, one_ne_zero, hgb, by simpa using IntP_C_natCast q 1, by simp, ?_, ?_⟩
    · intro P'
      by_cases hP : P' = .inr w
      · subst hP; rw [Finsupp.single_eq_same]
        exact polyZ_inr_ge one_ne_zero (by simp) w hle1
      · rw [Finsupp.single_apply, if_neg (Ne.symm hP)]; exact polyZ_nonneg one_ne_zero (by simp) P'
    · rintro (w' | w')
      · rw [redPlace_inr_inl]; exact polyZ_nonneg hgb (by rw [h1]; simp) _
      · rw [← placeOf_inr w, redPlace_placeOf_inr]
        have hQv : w.1.valuation (FF C.atInf) (algebraMap ℚ[X] (FF C.atInf) (reflect 1 (1 : ℚ[X]))) < 1 :=
          hle1.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
        have hI1 : IntP q (reflect 1 (1 : ℚ[X])) := IntP_reflect (by simpa using IntP_C_natCast q 1) _
        obtain ⟨y, hy, c, hc, hyr⟩ := redIdealInf_mem_of_poly q hA hg w.1 hI1 hQv
        rw [redK_reflect] at hyr
        exact polyZ_inr_ge hgb (by rw [h1]; simp) w'
          (count_le_of_elem q w'.1 (redIdealInf_ne_bot q hA hg w.1) hy hc hyr)

lemma exists_delta_bound (δ : List ℤ) (n : ℕ) : ∃ N : ℕ, ∀ j : Fin n, δ.getD j 0 ≤ N :=
  ⟨∑ j : Fin n, (δ.getD j 0).toNat, fun j => by
    have := Finset.single_le_sum (f := fun j : Fin n => ((δ.getD j 0).toNat : ℤ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    push_cast
    exact (Int.self_le_toNat _).trans this⟩

lemma single_one_nonneg (P : K.Place C) : 0 ≤ Finsupp.single P (1 : ℤ) := fun P' => by
  classical
  rw [Finsupp.single_apply]; split_ifs <;> simp

/-- **S5.** `deg redPlace P ≤ deg P` for every place `P` of `C`. -/
theorem deg_redPlace_le (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (P : K.Place C) :
    Divisor.deg Cb (redPlace q C B Bi P) ≤ Divisor.deg C (Finsupp.single P (1 : ℤ)) := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  obtain ⟨f, d, hf, hgb, -, hd, hC, hCb⟩ := exists_witness q hA hg P
  obtain ⟨N, hN⟩ := exists_delta_bound δ C.n
  have hmd : d + N - d = N := by omega
  have hm1 : ∀ j : Fin C.n, δ.getD j 0 ≤ ((d + N - d : ℕ) : ℤ) + 1 := fun j => by rw [hmd]; linarith [hN j]
  have hm1b : ∀ j : Fin (Cb).n, δ.getD j 0 ≤ ((d + N - d : ℕ) : ℤ) + 1 := fun j => hm1 (finCongr hn j)
  have hm2 : ∀ j : Fin C.n, δ.getD j 0 ≤ ((d + N : ℕ) : ℤ) := fun j => by have := hN j; push_cast; omega
  have tC := tight_le hA hf (Nat.le_add_right d N) hm1 (single_one_nonneg P) hC
  have tCb := tight_le hA' hgb (Nat.le_add_right d N) hm1b (redPlace_nonneg q P) hCb
  have hsum : ∀ n : ℕ, ∑ j : Fin n, δ.getD j 0 = ∑ j ∈ Finset.range n, δ.getD j 0 := fun n =>
    Fin.sum_univ_eq_sum_range (fun j => δ.getD j 0) n
  have hEq : (Module.finrank ℚ (K.LSub C ((d + N) • xInf C)) : ℤ) =
      Module.finrank (Kbar q) (K.LSub Cb ((d + N) • xInf Cb)) := by
    rw [ell_xInf_eq hA (d + N) (fun j => (hm2 j).trans (by omega)),
      ell_xInf_eq hA' (d + N) (fun j => (hm2 (finCongr hn j)).trans (by omega)), hsum, hsum, hn]
  have hle := ell_le_of_red q hA hg (d + N) (_ - Finsupp.single P 1) (sub_le_self _ (single_one_nonneg P))
    ((d + N) • xInf Cb - redPlace q C B Bi P) (fun e he hfe => red_mem_LSpace q hA hg (d + N) hm2 P he hfe)
  have hle' : (Module.finrank ℚ (K.LSub C ((d + N) • xInf C - Finsupp.single P 1)) : ℤ) ≤
      Module.finrank (Kbar q) (K.LSub Cb ((d + N) • xInf Cb - redPlace q C B Bi P)) := by exact_mod_cast hle
  linarith

end Risch.GC.C5c
