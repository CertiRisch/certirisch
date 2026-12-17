import Risch.GC.C5c.RedS10
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedS8

/-!
# ADR 0065 C5c-3: per-place flatness (S7's corollary) and S10 (review L-2)

* `deg_redPlace_eq hR`: `deg redPlaceK P = deg P` for every place. The witness divisor `Z = div f + d·x_∞ ∋ P` (or `x_∞`
  for `P` at infinity) has `deg redDivK Z = deg Z` by S6 and S7, and each place obeys S5's inequality.
* `redPlace_eq_single hR`: a place of degree 1 reduces to a single place.
* `redPlace_rational hR` (S10): for a degree-1 finite place `A` with `x(A) = x_A` `p`-integral, `redPlaceK A` is one
  finite place, and `x̄ − x̄_A` vanishes there.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
  {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

local notation "Cb" => redCurveK R C

/-- S7 for a polynomial. -/
lemma redDiv_divOf_poly (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    {f : K[X]} (hfI : IntP hR f) (hf : f ≠ 0) (hr : redK R f ≠ 0) :
    redDivK R C B Bi (divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf)) =
      divOf Cb (algebraMap (Kbar R.p)[X] (FF Cb) (redK R f)) (algebraMap_poly_ne_zero hr) := by
  classical
  obtain ⟨hwF, hwK⟩ := LamF_LamK_poly hR hA hg f
  have hwI : ∀ i : Fin C.n, IntP hR (if (i : ℕ) = 0 then f else 0) := fun i => by
    split_ifs
    · exact hfI
    · exact IntP_zero
  have hw0 : LamF C B (fun i : Fin C.n => if (i : ℕ) = 0 then f else 0) ≠ 0 := by
    rw [hwF]; exact algebraMap_poly_ne_zero hf
  have hwK0 : LamK C Cb (redBasisK R B) (fun i : Fin C.n => if (i : ℕ) = 0 then f else 0) ≠ 0 := by
    rw [hwK]; exact algebraMap_poly_ne_zero hr
  have h := redDiv_divOf_LamF hR hA hg hwI hw0 hwK0
  have e1 : divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) =
      divOf C (LamF C B (fun i : Fin C.n => if (i : ℕ) = 0 then f else 0)) hw0 :=
    divOf_eq _ fun P => by rw [← hwF]; exact val_divOf hw0 P
  have e2 : divOf Cb (algebraMap (Kbar R.p)[X] (FF Cb) (redK R f)) (algebraMap_poly_ne_zero hr) =
      divOf Cb (LamK C Cb (redBasisK R B) (fun i : Fin C.n => if (i : ℕ) = 0 then f else 0)) hwK0 :=
    divOf_eq _ fun P => by rw [← hwK]; exact val_divOf hwK0 P
  rw [e1, e2, h]

include hR in
/-- If `deg redDivK E = deg E` for `E ≥ 0`, every place in `E`'s support is flat. -/
lemma flat_of_deg_eq (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    {E : Risch.GC.K.Divisor C} (hE : 0 ≤ E) (hd : Divisor.deg Cb (redDivK R C B Bi E) = Divisor.deg C E)
    {P : Risch.GC.K.Place C} (hP : 0 < E P) :
    Divisor.deg Cb (redPlaceK R C B Bi P) = placeDeg C P := by
  classical
  have hle : ∀ P', Divisor.deg Cb (redPlaceK R C B Bi P') ≤ placeDeg C P' := fun P' => by
    have := deg_redPlace_le hR hA hg P'; rwa [deg_single, one_mul] at this
  rw [deg_redDiv] at hd
  unfold Divisor.deg Finsupp.sum at hd
  have hterm := (Finset.sum_eq_sum_iff_of_le (fun P' _ => mul_le_mul_of_nonneg_left (hle P') (hE P'))).1 hd P
    (Finsupp.mem_support_iff.2 hP.ne')
  exact mul_left_cancel₀ hP.ne' hterm

include hR in
/-- **Flatness.** `deg redPlaceK P = deg P` for every place `P`. -/
theorem deg_redPlace_eq (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (P : Risch.GC.K.Place C) : Divisor.deg Cb (redPlaceK R C B Bi P) = placeDeg C P := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf hR hg
  have hn := redCurveK_n R C hg
  rcases P with v | w
  · obtain ⟨f, d, hf, hgb, hfI, hd, hC, -⟩ := exists_witness hR hA hg (.inl v)
    set Z := divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) + (d : ℤ) • xInf C
    have hZ0 : 0 ≤ Z := polyZ_nonneg hf hd
    have hZP : 0 < Z (.inl v) := by
      have := hC (.inl v); rw [Finsupp.single_eq_same] at this; omega
    refine flat_of_deg_eq hR hA hg hZ0 ?_ hZP
    simp only [Z]
    rw [redDiv_add, redDiv_divOf_poly hR hA hg hfI hf hgb, redDiv_zsmul, redDiv_xInf hR hA hg, deg_add, deg_add,
      deg_zsmul, deg_zsmul, deg_divOf hA, deg_divOf hA', deg_xInf, deg_xInf, hn]
  · refine flat_of_deg_eq hR hA hg xInf_nonneg ?_ (E := xInf C) ?_
    · rw [redDiv_xInf hR hA hg, deg_xInf, deg_xInf, hn]
    · rw [xInf_inr]; exact_mod_cast eInf_pos w

include hR in
/-- A place of degree 1 reduces to a single place. -/
theorem redPlace_eq_single (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    {P : Risch.GC.K.Place C} (h1 : placeDeg C P = 1) : ∃ Q : Risch.GC.K.Place Cb, redPlaceK R C B Bi P = Finsupp.single Q 1 := by
  classical
  have hE := redPlace_nonneg (R := R) (C := C) (B := B) (Bi := Bi) P
  have hd := deg_redPlace_eq hR hA hg P
  rw [h1] at hd
  set E := redPlaceK R C B Bi P
  obtain ⟨Q, hQ⟩ : ∃ Q, E Q ≠ 0 := by
    by_contra h; push Not at h
    have : E = 0 := Finsupp.ext h
    rw [this] at hd; unfold Divisor.deg at hd; simp at hd
  have hQ1 : 1 ≤ E Q := by have := hE Q; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
  have hRd : 0 ≤ E - Finsupp.single Q 1 := fun Q' => by
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    · have := hE Q'; simpa using this
  have hdR := deg_nonneg hRd
  rw [deg_sub, deg_single, hd, one_mul] at hdR
  have hpd := one_le_placeDeg Q
  have hR0 : Divisor.deg Cb (E - Finsupp.single Q 1) = 0 := by
    rw [deg_sub, deg_single, hd, one_mul]; omega
  exact ⟨Q, sub_eq_zero.1 (eq_zero_of_deg_eq_zero hRd hR0)⟩

lemma IntP_C {r : K} (hr : r ∈ ZS hR) : IntP hR (Polynomial.C r) := fun k => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact hr
  · exact (ZS hR).zero_mem

lemma coeff_one_sub (r : K) : (X - Polynomial.C r : K[X]).coeff 1 = 1 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]; simp

/-- **S10 (review L-2).** A degree-1 finite place `A` with `p`-integral `x(A) = x_A` reduces to one finite place,
at which `x̄ − x̄_A` vanishes. -/
theorem redPlace_rational (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (h1 : placeDeg C (.inl v) = 1) {xA : K} (hxA : xA ∈ ZS hR)
    (hmem : algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal) :
    ∃ w : HeightOneSpectrum (Risch.GC.K.OC Cb), redPlaceK R C B Bi (.inl v) = Finsupp.single (.inl w) 1 ∧
      algebraMap (Kbar R.p)[X] (Risch.GC.K.OC Cb) (redK R (X - Polynomial.C xA)) ∈ w.asIdeal := by
  classical
  obtain ⟨Q, hQ⟩ := redPlace_eq_single hR hA hg h1
  set g : K[X] := X - Polynomial.C xA
  have hgI : IntP hR g := by
    simp only [g, sub_eq_add_neg]; exact (IntP_X hR).add (IntP_C hR hxA).neg
  have hcoe : algebraMap K[X] (FF C) g = ((algebraMap K[X] (Risch.GC.K.OC C) g : Risch.GC.K.OC C) : FF C) :=
    IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C) g
  have hvan : v.valuation (FF C) (algebraMap K[X] (FF C) g) < 1 := by
    rw [hcoe]
    exact (val_le_exp_neg_one v hmem).trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  rcases Q with w | w
  · refine ⟨w, hQ, ?_⟩
    have hcount : 0 < Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdealK R C B (.inl v))) := by
      have := congrArg (fun E => E (.inl w)) hQ
      simp only [Finsupp.single_eq_same] at this
      rw [redPlace_inl_inl] at this; omega
    have hle : redIdealK R C B (.inl v) ≤ w.asIdeal :=
      Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.count_pos.1 hcount))
    obtain ⟨y, hy, c, hc, hyr⟩ := redIdeal_mem_of_poly hR hA hg v hgI hvan
    have hyO : y = algebraMap (Kbar R.p)[X] (Risch.GC.K.OC Cb) (Polynomial.C c * redK R g) := by
      apply Subtype.ext
      rw [hyr]; exact IsScalarTower.algebraMap_apply (Kbar R.p)[X] (Risch.GC.K.OC Cb) (FF Cb) _
    have hyw := hle hy
    rw [hyO, map_mul] at hyw
    refine (w.isPrime.mem_or_mem hyw).resolve_left fun hCw => w.isPrime.ne_top ?_
    refine Ideal.eq_top_of_isUnit_mem _ hCw (IsUnit.map _ ?_)
    exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hc)
  · exfalso
    have hval := congrArg (fun E => E (.inr w)) hQ
    simp only [Finsupp.single_eq_same] at hval
    by_cases hx : algebraMap K[X] (Risch.GC.K.OC C) X ∈ v.asIdeal
    · rw [redPlace_inr_of_mem B v hx] at hval; exact zero_ne_one hval
    obtain ⟨Q', hQ'⟩ := exists_placeOf (.inl v) fun v' h => by cases h; exact hx
    rw [← hQ', redPlace_placeOf_inr] at hval
    have hQv : Q'.valuation (FF C.atInf) (algebraMap K[X] (FF C.atInf) (reflect 1 g)) < 1 := by
      have hdg : g.natDegree ≤ 1 := by simp only [g]; exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      rw [alg_reflect_eq g hdg, map_mul, ← val_placeOf, hQ']
      have ht : Q'.valuation (FF C.atInf) (xF C.atInf ^ 1) ≤ 1 := by
        rw [map_pow, xF_atInf_eq, IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C.atInf) (FF C.atInf)]
        exact pow_le_one₀ zero_le (Q'.valuation_le_one _)
      calc Q'.valuation (FF C.atInf) (xF C.atInf ^ 1) * Risch.GC.K.Place.val C (.inl v) (algebraMap K[X] (FF C) g)
          ≤ 1 * Risch.GC.K.Place.val C (.inl v) (algebraMap K[X] (FF C) g) := by gcongr
        _ < 1 := by rw [one_mul]; exact hvan
    obtain ⟨y, hy, c, hc, hyr⟩ := redIdealInf_mem_of_poly hR hA hg Q' (IntP_reflect hgI _) hQv
    have hle := count_le_of_elem w.1 (redIdealInf_ne_bot hR hA hg Q') hy hc hyr
    have hunit : w.1.valuation (FF (Cb).atInf) (algebraMap (Kbar R.p)[X] (FF (Cb).atInf) (redK R (reflect 1 g))) = 1 := by
      refine val_unit_inf w _ ?_
      rw [redK_reflect hR, Polynomial.coeff_reflect, coeff_redK hR]
      simp only [Polynomial.revAt_le (zero_le_one), Nat.sub_zero, g, coeff_one_sub, res_one hR, map_one]
      exact one_ne_zero
    rw [hunit, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
    generalize (Multiset.count w.1.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (redIdealInfK R C Bi (placeOf C Q'))) : ℤ) = k at hle hval
    omega

end Risch.GC.C5c.OverK
