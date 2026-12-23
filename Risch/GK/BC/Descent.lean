import Risch.GK.BC.PlaceOver
import Risch.AlgC.M2.RB.DivBCK

/-!
# Base change over `φ`: descent of principality (M2-S7, M2-S7K), written once

ADR 0065 §28.53 decision 2 (group 5): M2's `Descent.lean` (`ℚ → K`) and `RB/DescentK.lean` (`K → K'`) are the
same argument; it is written here once, for a finite extension `K'` of `K` (`[Algebra K K']`, `K'` algebraic over
ℚ), on the generic base change `CM.mapC`, `bcMap`, `bcMapInf` (`Risch.GK.BC.BCMap`), with M2's relative divisors
`divBCK`/`LiesOverK` (generic in the fields). The ℚ files re-prove theirs as instances.

* `ds_isAlgebraic`, `ds_val_eq_one`: a function without poles is algebraic over the constants, so has no zeros;
* `dk_rat_span`, `dk_rat_indep`, `dk_ff_span`, `dk_ff_indep`: a `K`-basis of `K'` spans freely;
* `dk_trace_const`, `dk_trace_coord`, `dk_trace_int`, `dk_trace_le`, `dk_comp_bound`: the component bound;
* `dk_exists_over`: every place of `C` has a place over it;
* `dk_principal`, `principal_of_baseChange` (over any `φ`, `K'` finite over ℚ).
-/

namespace Risch.GK.BC

open Polynomial CompPoly Risch.GC IsDedekindDomain
open Risch.AlgC.M2 (divBCK LiesOverK RelMapK relMapK_unique divBCFunK_eq finite_val_ne_one curve_eq_curveMap curveMap)

/-! ### Constants through `bcMap` in the `algebraMap K₀` form -/

section Const

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]

lemma bcMap_constK (c : K₀) : bcMap φ C (algebraMap K₀ (FF C) c) = algebraMap K (FF (CM.mapC φ C)) (φ c) := by
  rw [← const_eq, bcMap_const, const_eq]

lemma bcMapInf_constK (c : K₀) :
    bcMapInf φ C (algebraMap K₀ (FF C.atInf) c) = algebraMap K (FF (CM.mapC φ C).atInf) (φ c) := by
  rw [← const_eq, bcMapInf_const, const_eq]

lemma bcMapInf_algebraMap (r : RatFunc K₀) :
    bcMapInf φ C (algebraMap (RatFunc K₀) (FF C.atInf) r) =
      algebraMap (RatFunc K) (FF (CM.mapC φ C).atInf) (ratBC φ r) :=
  AdjoinRoot.lift_of (eval₂_bcInf_root φ C)

end Const

/-! ### No poles, no zeros (generic in the constants) -/


lemma ds_val_le_one_of_root {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))
    (p : F[X]) (hp : p.Monic) (hc : ∀ i, v (p.coeff i) ≤ 1) (x : F) (hx : p.eval x = 0) :
    v x ≤ 1 := by
  by_contra h
  push Not at h
  set n := p.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h0
    have hc0 : p.coeff 0 = 1 := by
      have := hp.leadingCoeff; rwa [Polynomial.leadingCoeff, ← hn, h0] at this
    rw [Polynomial.eval_eq_sum_range, ← hn, h0, Finset.sum_range_one, pow_zero, mul_one, hc0] at hx
    exact one_ne_zero hx
  rw [Polynomial.eval_eq_sum_range, ← hn, Finset.sum_range_succ, hn, hp.coeff_natDegree, one_mul,
    ← hn] at hx
  have hxn : x ^ n = -∑ i ∈ Finset.range n, p.coeff i * x ^ i := by linear_combination hx
  have hle : v (∑ i ∈ Finset.range n, p.coeff i * x ^ i) ≤ v x ^ (n - 1) :=
    Valuation.map_sum_le _ fun i hi => by
      rw [map_mul, map_pow]
      calc v (p.coeff i) * v x ^ i ≤ 1 * v x ^ (n - 1) :=
            mul_le_mul' (hc i) (pow_le_pow_right₀ h.le (by have := Finset.mem_range.1 hi; omega))
        _ = _ := one_mul _
  have h2 := congrArg v hxn
  rw [Valuation.map_neg, map_pow] at h2
  rw [← h2] at hle
  exact absurd hle (not_le.2 (pow_lt_pow_right₀ h (by omega)))

section NoPoles

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma ds_sig_const (a b : K[X])
    (h : Risch.GC.K.sigG (algebraMap K[X] (RatFunc K) a) = algebraMap K[X] (RatFunc K) b) :
    a.natDegree = 0 := by
  by_contra hm
  have hrev := Risch.GC.K.sigG_rev a a.natDegree le_rfl
  rw [h, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul] at hrev
  have h2 := IsFractionRing.injective K[X] (RatFunc K) hrev
  have h3 := congrArg (fun p => p.coeff 0) h2
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow_mul',
    Finset.sum_ite_eq, Finset.mem_range] at h3
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.succ_pos _)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    Nat.sub_zero] at h3
  exact hm (by rw [Polynomial.leadingCoeff_eq_zero.1 h3, Polynomial.natDegree_zero])

/-- **No poles ⇒ algebraic over `K`**: `z` is integral over `K[x]` and (through `phiInf`) over
`K[1/x]`, so the coefficients of its minimal polynomial over `K(x)` lie in `K[x] ∩ K[1/x] = K`. -/
lemma ds_isAlgebraic (D : Curve K) [Fact (Irreducible D.toPolyK)] (z : FF D)
    (hz : ∀ p : Risch.GC.K.Place D, Risch.GC.K.Place.val D p z ≤ 1) : IsAlgebraic K z := by
  have hzint : IsIntegral K[X] z := by
    obtain ⟨u, hu⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF D) z
      (fun v => hz (.inl v))
    rw [← hu]; exact (mem_integralClosure_iff _ _).1 u.2
  set φ : K[X] →+* FF D.atInf :=
    (Risch.GC.K.phiInf D : FF D →+* FF D.atInf).comp (algebraMap K[X] (FF D)) with hφ
  have hφv : ∀ w : HeightOneSpectrum (Risch.GC.K.OC D.atInf),
      algebraMap K[X] (Risch.GC.K.OC D.atInf) X ∉ w.asIdeal →
      ∀ q : K[X], w.valuation (FF D.atInf) (φ q) ≤ 1 := by
    intro w hX q
    have ht : w.valuation (FF D.atInf) (xF D.atInf) = 1 := by
      rw [xF_eq_algebraMap]
      exact le_antisymm (w.valuation_le_one _)
        (not_lt.1 fun h => hX ((w.valuation_lt_one_iff_mem _).1 h))
    have hφq : φ q = aeval (xF D.atInf)⁻¹ q := by
      rw [hφ, RingHom.comp_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF D)]
      erw [Risch.GC.K.phiInf_algebraMap, Risch.GC.K.sigG_alg]
      rw [← Polynomial.aeval_algebraMap_apply, map_inv₀]
      rfl
    rw [hφq, Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one]
    exact Risch.GC.K.val_le_one_of_isIntegral_rat w isIntegral_algebraMap
  have hzinf : IsIntegral K[X] (Risch.GC.K.phiInf D z) := by
    obtain ⟨u, hu⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF D.atInf)
      (Risch.GC.K.phiInf D z) (fun w => by
        by_cases hX : algebraMap K[X] (Risch.GC.K.OC D.atInf) X ∈ w.asIdeal
        · exact hz (.inr ⟨w, hX⟩)
        · obtain ⟨p, hpm, hp⟩ := hzint
          refine ds_val_le_one_of_root (w.valuation (FF D.atInf)) (p.map φ) (hpm.map φ)
            (fun i => by rw [Polynomial.coeff_map]; exact hφv w hX _) _ ?_
          rw [Polynomial.eval_map, hφ, show (Risch.GC.K.phiInf D) z =
            (Risch.GC.K.phiInf D : FF D →+* FF D.atInf) z from rfl, ← Polynomial.hom_eval₂, hp,
            map_zero])
    rw [← hu]; exact (mem_integralClosure_iff _ _).1 u.2
  have hzF : IsIntegral (RatFunc K) z := hzint.tower_top
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hzint
  have h2 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hzinf
  have hcompat : (algebraMap (RatFunc K) (FF D.atInf)).comp Risch.GC.K.sigK =
      (Risch.GC.K.phiInf D : FF D →+* FF D.atInf).comp (algebraMap (RatFunc K) (FF D)) :=
    RingHom.ext fun r => (Risch.GC.K.phiInf_algebraMap D r).symm
  have h3 : minpoly (RatFunc K) (Risch.GC.K.phiInf D z) =
      (minpoly (RatFunc K) z).map Risch.GC.K.sigK := by
    symm
    refine minpoly.eq_of_irreducible_of_monic ?_ ?_ ((minpoly.monic hzF).map _)
    · have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv (Risch.GC.K.sigE (K := K)))).2
        (minpoly.irreducible hzF)
      rwa [Polynomial.mapEquiv_apply, Risch.GC.K.sigE_coe] at this
    · rw [aeval_def, eval₂_map, hcompat, show (Risch.GC.K.phiInf D) z =
        (Risch.GC.K.phiInf D : FF D →+* FF D.atInf) z from rfl, ← Polynomial.hom_eval₂,
        ← aeval_def, minpoly.aeval, map_zero]
  have hcoef : ∀ i, ∃ c : K, (minpoly (RatFunc K) z).coeff i = algebraMap K (RatFunc K) c := by
    intro i
    have ha : (minpoly (RatFunc K) z).coeff i =
        algebraMap K[X] (RatFunc K) ((minpoly K[X] z).coeff i) := by
      rw [h1, Polynomial.coeff_map]
    have hb : Risch.GC.K.sigK ((minpoly (RatFunc K) z).coeff i) =
        algebraMap K[X] (RatFunc K) ((minpoly K[X] (Risch.GC.K.phiInf D z)).coeff i) := by
      rw [← Polynomial.coeff_map, ← h3, h2, Polynomial.coeff_map]
    rw [ha] at hb
    have hdeg := ds_sig_const _ _ hb
    refine ⟨((minpoly K[X] z).coeff i).coeff 0, ?_⟩
    rw [ha, Polynomial.eq_C_of_natDegree_eq_zero hdeg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C, Polynomial.coeff_C_zero]
  have hlift : minpoly (RatFunc K) z ∈ Polynomial.lifts (algebraMap K (RatFunc K)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨c, hc⟩ := hcoef n; exact ⟨c, hc.symm⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero hzF hq.symm
  · rw [← Polynomial.aeval_map_algebraMap (RatFunc K) z q, hq, minpoly.aeval]

/-- A nonzero function without poles has no zeros. -/
lemma ds_val_eq_one (D : Curve K) [Fact (Irreducible D.toPolyK)] (z : FF D) (hz0 : z ≠ 0)
    (hz : ∀ p : Risch.GC.K.Place D, Risch.GC.K.Place.val D p z ≤ 1) (p : Risch.GC.K.Place D) :
    Risch.GC.K.Place.val D p z = 1 := by
  have halg := (ds_isAlgebraic D z hz).inv
  have h1 := Risch.GC.K.Place.val_le_one_of_isAlgebraic D p halg
  rw [Risch.GC.K.Place.val_inv] at h1
  have hx0 : Risch.GC.K.Place.val D p z ≠ 0 := by
    cases p with
    | inl v => exact (Valuation.ne_zero_iff _).2 hz0
    | inr v => exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hz0)
  refine le_antisymm (hz p) ?_
  calc (1 : WithZero (Multiplicative ℤ))
      = Risch.GC.K.Place.val D p z * (Risch.GC.K.Place.val D p z)⁻¹ := (mul_inv_cancel₀ hx0).symm
    _ ≤ Risch.GC.K.Place.val D p z * 1 := mul_le_mul' le_rfl h1
    _ = _ := mul_one _

end NoPoles


lemma ds_val_divK {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K)
    [Fact (Irreducible D.toPolyK)] (Q : Risch.GC.K.Place D) (x y : FF D) :
    Risch.GC.K.Place.val D Q (x / y) = Risch.GC.K.Place.val D Q x / Risch.GC.K.Place.val D Q y := by
  cases Q <;> simp only [Risch.GC.K.Place.val, map_div₀]

lemma ds_val_ne_zeroK {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K)
    [Fact (Irreducible D.toPolyK)] (Q : Risch.GC.K.Place D) {x : FF D} (hx : x ≠ 0) :
    Risch.GC.K.Place.val D Q x ≠ 0 := by
  cases Q with
  | inl v => exact (Valuation.ne_zero_iff _).2 hx
  | inr v => exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx)


set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section RatK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] [Algebra K K']
variable {J : Type} [Fintype J] [DecidableEq J] (e : Module.Basis J K K')

/-- `K'[X]` is integral over `K[X]` (`K'` integral over `K`). -/
lemma dk_polyIntegral (hK : Algebra.IsIntegral K K') :
    letI : Algebra K[X] K'[X] := (mapRingHom (algebraMap K K')).toAlgebra
    Algebra.IsIntegral K[X] K'[X] := by
  letI : Algebra K[X] K'[X] := (mapRingHom (algebraMap K K')).toAlgebra
  have hC : ∀ k : K', IsIntegral K[X] (Polynomial.C k) := by
    intro k
    have hk : IsIntegral K k := Algebra.IsIntegral.isIntegral k
    exact IsIntegral.map_of_comp_eq (Polynomial.C : K →+* K[X]) (Polynomial.C : K' →+* K'[X])
      (RingHom.ext fun a => by
        simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, coe_mapRingHom, Polynomial.map_C])
      hk
  have hX : IsIntegral K[X] (X : K'[X]) := by
    have h := isIntegral_algebraMap (R := K[X]) (A := K'[X]) (x := X)
    rwa [RingHom.algebraMap_toAlgebra, coe_mapRingHom, Polynomial.map_X] at h
  exact ⟨fun p => by
    induction p using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact hp.add hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact h.mul hX⟩

/-- A nonzero `q ∈ K'[X]` divides some nonzero `c ∈ K[X]`. -/
lemma dk_dvd_base (hK : Algebra.IsIntegral K K') (q : K'[X]) (hq : q ≠ 0) :
    ∃ c : K[X], c ≠ 0 ∧ q ∣ c.map (algebraMap K K') := by
  letI : Algebra K[X] K'[X] := (mapRingHom (algebraMap K K')).toAlgebra
  haveI := dk_polyIntegral hK
  have hne := Ideal.under_ne_bot_of_integral_mem hq (Ideal.mem_span_singleton_self q)
    (Algebra.IsIntegral.isIntegral (R := K[X]) q)
  obtain ⟨c, hc, hc0⟩ := (Ideal.under K[X] (Ideal.span {q})).ne_bot_iff.mp hne
  refine ⟨c, hc0, ?_⟩
  rw [Ideal.mem_under, Ideal.mem_span_singleton] at hc
  exact hc

/-- Coordinates of a polynomial over `K'` in a `K`-basis. -/
noncomputable def dk_polyCoord (p : K'[X]) (j : J) : K[X] :=
  ∑ m ∈ p.support, Polynomial.C (e.repr (p.coeff m) j) * X ^ m

lemma dk_polyCoord_coeff (p : K'[X]) (j : J) (m : ℕ) :
    (dk_polyCoord e p j).coeff m = e.repr (p.coeff m) j := by
  simp only [dk_polyCoord, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq p.support m]
  split_ifs with hm
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hm, map_zero]; rfl

lemma dk_polyCoord_sum (p : K'[X]) :
    p = ∑ j, Polynomial.C (e j) * (dk_polyCoord e p j).map (algebraMap K K') := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, dk_polyCoord_coeff]
  conv_lhs => rw [← e.sum_repr (p.coeff m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm]

/-- **`K'(x)` is spanned by `K'` over `K(x)`.** -/
lemma dk_rat_span (hK : Algebra.IsIntegral K K') (r : RatFunc K') :
    ∃ s : J → RatFunc K, r = ∑ j, algebraMap K' (RatFunc K') (e j) * ratBC (algebraMap K K') (s j) := by
  obtain ⟨c, hc0, q', hq'⟩ := dk_dvd_base hK r.denom (RatFunc.denom_ne_zero r)
  have hcK : c.map (algebraMap K K') ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K K').injective).2 hc0
  refine ⟨fun j => algebraMap K[X] (RatFunc K) (dk_polyCoord e (r.num * q') j) /
    algebraMap K[X] (RatFunc K) c, ?_⟩
  simp only [map_div₀, ratBC_algebraMap]
  have : ∀ j, algebraMap K' (RatFunc K') (e j) *
      (algebraMap K'[X] (RatFunc K') ((dk_polyCoord e (r.num * q') j).map (algebraMap K K')) /
        algebraMap K'[X] (RatFunc K') (c.map (algebraMap K K'))) =
      algebraMap K'[X] (RatFunc K') (Polynomial.C (e j) *
        (dk_polyCoord e (r.num * q') j).map (algebraMap K K')) /
        algebraMap K'[X] (RatFunc K') (c.map (algebraMap K K')) := fun j => by
    rw [map_mul, mul_div_assoc, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  simp_rw [this, ← Finset.sum_div, ← map_sum, ← dk_polyCoord_sum]
  have hq0 : q' ≠ 0 := by rintro rfl; rw [mul_zero] at hq'; exact hcK hq'
  rw [hq', map_mul, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hq0),
    RatFunc.num_div_denom]

/-- **`K'` is linearly independent over `K(x)`** in `K'(x)`. -/
lemma dk_rat_indep (s : J → RatFunc K)
    (h : ∑ j, algebraMap K' (RatFunc K') (e j) * ratBC (algebraMap K K') (s j) = 0) :
    ∀ j, s j = 0 := by
  classical
  set c : K[X] := ∏ j, (s j).denom with hc
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => RatFunc.denom_ne_zero _
  have hP : ∀ j, ∃ P : K[X], s j * algebraMap K[X] (RatFunc K) c = algebraMap K[X] (RatFunc K) P := by
    intro j
    refine ⟨(s j).num * ∏ i ∈ Finset.univ.erase j, (s i).denom, ?_⟩
    rw [hc, ← Finset.mul_prod_erase Finset.univ (fun i => (s i).denom) (Finset.mem_univ j),
      map_mul, map_mul, ← mul_assoc]
    congr 1
    have hd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (s j))
    nth_rewrite 1 [← RatFunc.num_div_denom (s j)]
    rw [div_mul_cancel₀ _ hd]
  choose P hP using hP
  have hsum : algebraMap K'[X] (RatFunc K')
      (∑ j, Polynomial.C (e j) * (P j).map (algebraMap K K')) = 0 := by
    have := congrArg (· * ratBC (algebraMap K K') (algebraMap K[X] (RatFunc K) c)) h
    simp only [zero_mul, Finset.sum_mul] at this
    rw [← this, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← map_mul, hP, ratBC_algebraMap, map_mul, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
  rw [map_eq_zero_iff _ (IsFractionRing.injective K'[X] (RatFunc K'))] at hsum
  have hPz : ∀ j, P j = 0 := by
    intro j
    ext m
    have hm := congrArg (fun p => p.coeff m) hsum
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_zero] at hm
    have hli := Fintype.linearIndependent_iff.1 e.linearIndependent (fun i => (P i).coeff m)
      (by
        rw [← hm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, mul_comm])
    rw [hli j, Polynomial.coeff_zero]
  intro j
  have := hP j
  rw [hPz j, map_zero] at this
  have hcne : algebraMap K[X] (RatFunc K) c ≠ 0 := RatFunc.algebraMap_ne_zero hc0
  exact (mul_eq_zero.1 this).resolve_right hcne

end RatK

section TraceGenK

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']
variable {J : Type} [Fintype J] [DecidableEq J] (e : Module.Basis J K K')
variable {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra F E] (κ : K' →+* E)
  (hκ : ∀ q : K, κ (algebraMap K K' q) = algebraMap F E (algebraMap K F q))
  (hli : LinearIndependent F (fun j => κ (e j)))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => κ (e j)))

omit hli hsp in
include hκ in
lemma dk_kappa_smul (q : K) (x : K') : κ (q • x) = algebraMap F E (algebraMap K F q) * κ x := by
  rw [Algebra.smul_def, map_mul, hκ]

include hκ hli hsp in
/-- The trace of a constant: `Tr_{E/F}(κ x) = Tr_{K'/K}(x)`. -/
lemma dk_trace_const (x : K') :
    Algebra.trace F E (κ x) = algebraMap K F (Algebra.trace K K' x) := by
  rw [Algebra.trace_eq_matrix_trace (Module.Basis.mk hli hsp), Algebra.trace_eq_matrix_trace e,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    Module.Basis.mk_apply]
  have h : κ x * κ (e i) =
      ∑ k, (algebraMap K F (e.repr (x * e i) k)) • (Module.Basis.mk hli hsp) k := by
    rw [← map_mul]
    conv_lhs => rw [← e.sum_repr (x * e i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Module.Basis.mk_apply, dk_kappa_smul κ hκ, Algebra.smul_def]
  rw [h, Module.Basis.repr_sum_self]

include hκ hli hsp in
/-- **Coordinates by traces**: against the trace-dual basis. -/
lemma dk_trace_coord [FiniteDimensional K K'] [Algebra.IsSeparable K K'] (c : J → F) (i : J) :
    Algebra.trace F E (κ ((Algebra.traceForm K K').dualBasis (traceForm_nondegenerate K K') e i) *
      ∑ j, κ (e j) * algebraMap F E (c j)) = c i := by
  rw [Finset.mul_sum, map_sum]
  have h : ∀ j, Algebra.trace F E (κ ((Algebra.traceForm K K').dualBasis
      (traceForm_nondegenerate K K') e i) * (κ (e j) * algebraMap F E (c j))) =
      if j = i then c i else 0 := by
    intro j
    rw [← mul_assoc, ← map_mul, mul_comm, ← Algebra.smul_def, LinearMap.map_smul,
      dk_trace_const e κ hκ hli hsp, ← Algebra.traceForm_apply,
      LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul]
    split_ifs with hj
    · subst hj; simp
    · simp
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ i))]

end TraceGenK

section FFK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] [Algebra K K']
variable {J : Type} [Fintype J] [DecidableEq J] (e : Module.Basis J K K')
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {D' : Curve K'} [Fact (Irreducible D'.toPolyK)]
  (ψ : FF C →+* FF D')

lemma dk_psi_mk
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBC (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (g : (RatFunc K)[X]) :
    ψ (AdjoinRoot.mk C.toPolyK g) = AdjoinRoot.mk D'.toPolyK (g.map (ratBC (algebraMap K K'))) := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, aeval_def, aeval_def, Polynomial.hom_eval₂,
    eval₂_map]
  rw [show yF C = AdjoinRoot.root C.toPolyK from rfl,
    show yF D' = AdjoinRoot.root D'.toPolyK from rfl] at hy
  rw [hy]
  congr 1
  exact RingHom.ext fun r => by rw [RingHom.comp_apply, RingHom.comp_apply]; exact hψ r

/-- Every element of `FF D'` is `Σⱼ eⱼ · ψ(cⱼ)`. -/
lemma dk_ff_span (hK : Algebra.IsIntegral K K')
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBC (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (z : FF D') :
    ∃ c : J → FF C, z = ∑ j, algebraMap K' (FF D') (e j) * ψ (c j) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  choose s hs using fun k => dk_rat_span e hK (g.coeff k)
  refine ⟨fun j => AdjoinRoot.mk C.toPolyK
    (∑ k ∈ Finset.range (g.natDegree + 1), Polynomial.C (s k j) * X ^ k), ?_⟩
  simp_rw [dk_psi_mk ψ hψ hy, IsScalarTower.algebraMap_apply K' (RatFunc K') (FF D'),
    AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_mul, ← map_sum]
  congr 1
  ext m
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hm : m ≤ g.natDegree
  · have hm' : m < g.natDegree + 1 := Nat.lt_succ_of_le hm
    rw [hs m]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left_of_eq_true _ _ (eq_true hm')]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hm)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hm (Nat.lt_succ_iff.1 h)))]

/-- The `eⱼ` are linearly independent over `FF C` (through `ψ`). -/
lemma dk_ff_indep
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBC (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBC (algebraMap K K')))
    (c : J → FF C) (h : ∑ j, algebraMap K' (FF D') (e j) * ψ (c j) = 0) : ∀ j, c j = 0 := by
  have hf0 : C.toPolyK ≠ 0 := (Fact.out : Irreducible C.toPolyK).ne_zero
  choose g hg using fun j => AdjoinRoot.mk_surjective (c j)
  have hh : ∀ j, AdjoinRoot.mk C.toPolyK (g j % C.toPolyK) = c j := fun j => by
    rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul,
      sub_zero, hg]
  set G : (RatFunc K')[X] := ∑ j, Polynomial.C (algebraMap K' (RatFunc K') (e j)) *
    (g j % C.toPolyK).map (ratBC (algebraMap K K')) with hGdef
  have hG : AdjoinRoot.mk D'.toPolyK G = 0 := by
    rw [← h, hGdef, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← dk_psi_mk ψ hψ hy, hh, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  have hdegf : D'.toPolyK.degree = C.toPolyK.degree := by
    rw [hpoly]; exact Polynomial.degree_map_eq_of_injective (ratBC (algebraMap K K')).injective _
  have hbot : (⊥ : WithBot ℕ) < C.toPolyK.degree := by
    rw [bot_lt_iff_ne_bot, Ne, Polynomial.degree_eq_bot]; exact hf0
  have hGdeg : G.degree < D'.toPolyK.degree := by
    rw [hdegf]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot).2 fun j _ => ?_)
    have he0 : algebraMap K' (RatFunc K') (e j) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K' (RatFunc K')).injective).2 (e.ne_zero j)
    rw [Polynomial.degree_C_mul he0,
      Polynomial.degree_map_eq_of_injective (ratBC (algebraMap K K')).injective]
    exact Polynomial.degree_mod_lt _ hf0
  have hG0 : G = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.1 hG) hGdeg
  have hcoef : ∀ m j, (g j % C.toPolyK).coeff m = 0 := by
    intro m
    refine dk_rat_indep e (fun j => (g j % C.toPolyK).coeff m) ?_
    have := congrArg (fun p => p.coeff m) hG0
    simp only [hGdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_zero] at this
    exact this
  intro j
  rw [← hh j]
  have : g j % C.toPolyK = 0 := Polynomial.ext fun m => by rw [hcoef m j, Polynomial.coeff_zero]
  rw [this, map_zero]

end FFK

section LocalK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] [Algebra K K'] [FiniteDimensional K K']
variable {J : Type} [Fintype J] [DecidableEq J] (e : Module.Basis J K K')
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {D' : Curve K'} [Fact (Irreducible D'.toPolyK)]
  (ψ : FF C →+* FF D')

lemma dk_hli
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBC (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBC (algebraMap K K'))) :
    letI : Algebra (FF C) (FF D') := ψ.toAlgebra
    LinearIndependent (FF C) (fun j => algebraMap K' (FF D') (e j)) := by
  letI : Algebra (FF C) (FF D') := ψ.toAlgebra
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine dk_ff_indep e ψ hψ hy hpoly g ?_
  rw [← hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm]; rfl

lemma dk_hsp
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBC (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') :
    letI : Algebra (FF C) (FF D') := ψ.toAlgebra
    ⊤ ≤ Submodule.span (FF C) (Set.range fun j => algebraMap K' (FF D') (e j)) := by
  letI : Algebra (FF C) (FF D') := ψ.toAlgebra
  rintro z -
  obtain ⟨c, rfl⟩ := dk_ff_span e ψ (Algebra.IsIntegral.of_finite K K') hψ hy z
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_comm, show ψ (c j) = algebraMap (FF C) (FF D') (c j) from rfl, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The trace of an element integral over `K'[x]` has no pole at a finite place. -/
lemma dk_trace_int
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBC (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBC (algebraMap K K')))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (u : FF D') (huK : IsIntegral K'[X] u) :
    letI : Algebra (FF C) (FF D') := ψ.toAlgebra
    v.valuation (FF C) (Algebra.trace (FF C) (FF D') u) ≤ 1 := by
  letI : Algebra (FF C) (FF D') := ψ.toAlgebra
  haveI : FiniteDimensional (FF C) (FF D') :=
    Module.Finite.of_basis (Module.Basis.mk (dk_hli (Module.finBasis K K') ψ hψ hy hpoly)
      (dk_hsp (Module.finBasis K K') ψ hψ hy))
  have hcomp := un_comp_eq (algebraMap K K') C D' ψ hψ
  let algQD : Algebra K[X] (FF D') :=
    ((algebraMap (FF C) (FF D')).comp (algebraMap K[X] (FF C))).toAlgebra
  let algQK : Algebra K[X] K'[X] := (mapRingHom (algebraMap K K')).toAlgebra
  have htow2 : @IsScalarTower K[X] (FF C) (FF D') _ _ algQD.toSMul :=
    @IsScalarTower.of_algebraMap_eq K[X] (FF C) (FF D') _ _ _ _ _ algQD (fun _ => rfl)
  have htow : @IsScalarTower K[X] K'[X] (FF D') algQK.toSMul _ algQD.toSMul :=
    @IsScalarTower.of_algebraMap_eq K[X] K'[X] (FF D') _ _ _ algQK _ algQD (fun p => by
      have := RingHom.congr_fun hcomp p
      simp only [RingHom.comp_apply, coe_mapRingHom] at this
      exact this.symm)
  have hint : @Algebra.IsIntegral K[X] K'[X] _ _ algQK :=
    dk_polyIntegral (Algebra.IsIntegral.of_finite K K')
  have huQ : @IsIntegral K[X] (FF D') _ _ algQD u :=
    @isIntegral_trans K[X] K'[X] (FF D') _ _ _ _ algQD algQK htow hint u huK
  have htr : IsIntegral K[X] (Algebra.trace (FF C) (FF D') u) :=
    @Algebra.isIntegral_trace K[X] _ (FF C) _ (FF D') _ _ _ algQD htow2 _ u huQ
  have hmem : Algebra.trace (FF C) (FF D') u ∈ Risch.GC.K.OC C := by
    rw [mem_integralClosure_iff]
    exact htr
  exact v.valuation_le_one (K := FF C) (⟨_, hmem⟩ : Risch.GC.K.OC C)

set_option maxHeartbeats 1000000 in
/-- **The trace bound at a place** (the local step; part A's proof, heavier instance search over
`K'`). -/
lemma dk_trace_le (hK' : Algebra.IsAlgebraic ℚ K')
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBC (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBC (algebraMap K K')))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (z : FF D')
    (hz : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C, Q.valuation (FF D') (ψ a) = v.valuation (FF C) a ^ n) →
      Q.valuation (FF D') z ≤ 1) :
    letI : Algebra (FF C) (FF D') := ψ.toAlgebra
    v.valuation (FF C) (Algebra.trace (FF C) (FF D') z) ≤ 1 := by
  classical
  letI : Algebra (FF C) (FF D') := ψ.toAlgebra
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, map_zero]; exact zero_le
  have hfin : {Q : HeightOneSpectrum (Risch.GC.K.OC D') | Q.valuation (FF D') z ≠ 1}.Finite :=
    ((finite_val_ne_one D' hz0).preimage Sum.inl_injective.injOn).subset (fun Q hQ => hQ)
  have hs : ∀ Q : HeightOneSpectrum (Risch.GC.K.OC D'), ∃ s : Risch.GC.K.OC C, s ∉ v.asIdeal ∧
      (1 < Q.valuation (FF D') z →
        Q.valuation (FF D') (ψ (algebraMap (Risch.GC.K.OC C) (FF C) s)) ≤ WithZero.exp (-1)) := by
    intro Q
    by_cases hQ : 1 < Q.valuation (FF D') z
    · obtain ⟨P, n, hn, hmem, hval⟩ := exists_under (algebraMap K K') (isAlgebraic_of_rat _ hK') C D' ψ hψ Q
      have hPv : P ≠ v := by
        rintro rfl
        exact absurd (hz Q n hn hval) (not_le.2 hQ)
      have hle : ¬ P.asIdeal ≤ v.asIdeal := fun hle =>
        hPv (HeightOneSpectrum.ext (P.isMaximal.eq_of_le v.isPrime.ne_top hle))
      obtain ⟨s, hsP, hsv⟩ := Set.not_subset.1 hle
      exact ⟨s, hsv, fun _ => Risch.GC.K.le_exp_neg_one_of_lt_one ((hmem s).1 hsP)⟩
    · exact ⟨1, fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), fun h => absurd h hQ⟩
  choose s hsv hsQ using hs
  set S := hfin.toFinset with hS
  set t : Risch.GC.K.OC C := ∏ Q ∈ S, s Q with ht
  set N : ℕ := ∑ Q ∈ S, (WithZero.log (Q.valuation (FF D') z)).toNat with hN
  clear_value N t S
  have hcomp := un_comp_eq (algebraMap K K') C D' ψ hψ
  have hle1 : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (a : Risch.GC.K.OC C),
      Q.valuation (FF D') (ψ (algebraMap (Risch.GC.K.OC C) (FF C) a)) ≤ 1 := fun Q a =>
    Q.valuation_le_one (K := FF D')
      (⟨_, un_mem (algebraMap K K') C D' ψ hcomp a⟩ : Risch.GC.K.OC D')
  set u := ψ (algebraMap (Risch.GC.K.OC C) (FF C) t) ^ N * z with hu
  clear_value u
  have hu1 : ∀ Q : HeightOneSpectrum (Risch.GC.K.OC D'), Q.valuation (FF D') u ≤ 1 := by
    intro Q
    rw [hu, map_mul, map_pow]
    by_cases hQ : 1 < Q.valuation (FF D') z
    · have hQS : Q ∈ S := by
        rw [hS, Set.Finite.mem_toFinset]; exact ne_of_gt hQ
      have hpt : Q.valuation (FF D') (ψ (algebraMap (Risch.GC.K.OC C) (FF C) t)) ≤
          WithZero.exp (-1) := by
        rw [ht, map_prod, map_prod, map_prod, ← Finset.mul_prod_erase S _ hQS]
        calc _ ≤ WithZero.exp (-1) * 1 :=
              mul_le_mul' (hsQ Q hQ) (Finset.prod_le_one fun Q' _ => hle1 Q (s Q'))
          _ = _ := mul_one _
      have hz0' : Q.valuation (FF D') z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
      have hlog : WithZero.log (Q.valuation (FF D') z) ≤ (N : ℤ) := by
        have h1 : (WithZero.log (Q.valuation (FF D') z)).toNat ≤ N := hN ▸
          Finset.single_le_sum (f := fun Q => (WithZero.log (Q.valuation (FF D') z)).toNat)
            (fun _ _ => Nat.zero_le _) hQS
        omega
      calc Q.valuation (FF D') (ψ (algebraMap (Risch.GC.K.OC C) (FF C) t)) ^ N *
            Q.valuation (FF D') z
          ≤ WithZero.exp (-1) ^ N * WithZero.exp (WithZero.log (Q.valuation (FF D') z)) := by
            rw [WithZero.exp_log hz0']
            exact mul_le_mul' (pow_le_pow_left₀ zero_le hpt N) le_rfl
        _ = WithZero.exp (-(N : ℤ) + WithZero.log (Q.valuation (FF D') z)) := by
            rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; simp
        _ ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    · calc Q.valuation (FF D') (ψ (algebraMap (Risch.GC.K.OC C) (FF C) t)) ^ N *
            Q.valuation (FF D') z
          ≤ 1 * 1 := mul_le_mul' (pow_le_one' (hle1 Q t) N) (not_lt.1 hQ)
        _ = 1 := mul_one 1
  obtain ⟨u', hu'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF D') u hu1
  have huK : IsIntegral K'[X] u := by
    rw [← hu']; exact (mem_integralClosure_iff _ _).1 u'.2
  have h1 := dk_trace_int ψ hψ hy hpoly v u huK
  have hut : u = algebraMap (FF C) (FF D') (algebraMap (Risch.GC.K.OC C) (FF C) t ^ N) * z := by
    rw [hu, map_pow]; rfl
  rw [hut, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, map_mul, map_pow] at h1
  have htv : v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) t) = 1 := by
    refine le_antisymm (v.valuation_le_one t) (not_lt.1 fun hlt => ?_)
    have := (v.valuation_lt_one_iff_mem t).1 hlt
    rw [ht] at this
    obtain ⟨Q, -, hQ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.isPrime)).1 this
    exact hsv Q hQ
  rwa [htv, one_pow, one_mul] at h1

/-- **The component bound** (by traces): if `Σⱼ eⱼ ψ(cⱼ)` has order `≥ n·m` at every place over `v`
(index `n`), every `cⱼ` has order `≥ m` at `v`. -/
lemma dk_comp_bound (hK' : Algebra.IsAlgebraic ℚ K')
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBC (algebraMap K K') r))
    (hy : ψ (yF C) = yF D') (hpoly : D'.toPolyK = C.toPolyK.map (ratBC (algebraMap K K')))
    (hc : ∀ q : K, ψ (algebraMap K (FF C) q) = algebraMap K' (FF D') (algebraMap K K' q))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (m : ℤ) (c : J → FF C)
    (hz : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C, Q.valuation (FF D') (ψ a) = v.valuation (FF C) a ^ n) →
      Q.valuation (FF D') (∑ j, algebraMap K' (FF D') (e j) * ψ (c j)) ≤
        WithZero.exp (-((n : ℤ) * m)))
    (i : J) : v.valuation (FF C) (c i) ≤ WithZero.exp (-m) := by
  letI : Algebra (FF C) (FF D') := ψ.toAlgebra
  haveI : Algebra.IsSeparable K K' := Algebra.IsSeparable.of_integral K K'
  have hli := dk_hli e ψ hψ hy hpoly
  have hsp := dk_hsp e ψ hψ hy
  have hκ : ∀ q : K, algebraMap K' (FF D') (algebraMap K K' q) =
      algebraMap (FF C) (FF D') (algebraMap K (FF C) q) := fun q => (hc q).symm
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer (FF C)
  set d := (Algebra.traceForm K K').dualBasis (traceForm_nondegenerate K K') e i with hd
  set z := ∑ j, algebraMap K' (FF D') (e j) * ψ (c j) with hzdef
  set w := ψ (π ^ (-m)) * (algebraMap K' (FF D') d * z) with hw
  have hhyp : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C, Q.valuation (FF D') (ψ a) = v.valuation (FF C) a ^ n) →
      Q.valuation (FF D') w ≤ 1 := by
    intro Q n hn hrel
    rw [hw, map_mul, map_mul, hrel, map_zpow₀, hπ]
    have h1 : Q.valuation (FF D') (algebraMap K' (FF D') d) ≤ 1 :=
      Risch.GC.K.val_le_one_of_isIntegral_rat Q isIntegral_algebraMap
    have h2 := hz Q n hn hrel
    calc (WithZero.exp (-1 : ℤ) ^ (-m)) ^ n *
          (Q.valuation (FF D') (algebraMap K' (FF D') d) * Q.valuation (FF D') z)
        ≤ (WithZero.exp (-1 : ℤ) ^ (-m)) ^ n * (1 * WithZero.exp (-((n : ℤ) * m))) :=
          mul_le_mul' le_rfl (mul_le_mul' h1 h2)
      _ = 1 := by
          rw [one_mul, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add,
            ← WithZero.exp_zero]
          congr 1
          simp only [smul_eq_mul, nsmul_eq_mul]
          ring
  have hwle := dk_trace_le ψ hK' hψ hy hpoly v w hhyp
  have htr : Algebra.trace (FF C) (FF D') w = π ^ (-m) * c i := by
    have hw' : w = algebraMap (FF C) (FF D') (π ^ (-m)) * (algebraMap K' (FF D') d *
        ∑ j, algebraMap K' (FF D') (e j) * algebraMap (FF C) (FF D') (c j)) := rfl
    rw [hw', ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul,
      dk_trace_coord e (algebraMap K' (FF D')) hκ hli hsp c i]
  change v.valuation (FF C) (Algebra.trace (FF C) (FF D') w) ≤ 1 at hwle
  rw [htr, map_mul, map_zpow₀, hπ, ← WithZero.exp_zsmul] at hwle
  have hm : WithZero.exp ((-m) • (-1 : ℤ)) = WithZero.exp m := by congr 1; simp
  rw [hm] at hwle
  calc v.valuation (FF C) (c i)
      = WithZero.exp (-m) * (WithZero.exp m * v.valuation (FF C) (c i)) := by
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
    _ ≤ WithZero.exp (-m) * 1 := mul_le_mul' le_rfl hwle
    _ = WithZero.exp (-m) := mul_one _

/-- **Every place of `C` has a place of `D'` over it** (`OC D'` integral over `OC C`). -/
lemma dk_exists_over (hK' : Algebra.IsAlgebraic ℚ K')
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D') (ratBC (algebraMap K K') r))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∃ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n ∧
      ∀ a : FF C, Q.valuation (FF D') (ψ a) = v.valuation (FF C) a ^ n := by
  have hcomp := un_comp_eq (algebraMap K K') C D' ψ hψ
  set ψO := un_psiO (algebraMap K K') C D' ψ hcomp with hψO
  letI : Algebra (Risch.GC.K.OC C) (Risch.GC.K.OC D') := ψO.toAlgebra
  let algQO : Algebra K[X] (Risch.GC.K.OC D') :=
    (ψO.comp (algebraMap K[X] (Risch.GC.K.OC C))).toAlgebra
  let algQK : Algebra K[X] K'[X] := (mapRingHom (algebraMap K K')).toAlgebra
  have htow : @IsScalarTower K[X] K'[X] (Risch.GC.K.OC D') algQK.toSMul _ algQO.toSMul :=
    @IsScalarTower.of_algebraMap_eq K[X] K'[X] (Risch.GC.K.OC D') _ _ _ algQK _ algQO (fun p => by
      apply Subtype.ext
      have := RingHom.congr_fun hcomp p
      simp only [RingHom.comp_apply, coe_mapRingHom] at this
      exact this.symm)
  have htow2 : @IsScalarTower K[X] (Risch.GC.K.OC C) (Risch.GC.K.OC D') _ _ algQO.toSMul :=
    @IsScalarTower.of_algebraMap_eq K[X] (Risch.GC.K.OC C) (Risch.GC.K.OC D') _ _ _ _ _ algQO
      (fun _ => rfl)
  have hint : @Algebra.IsIntegral K[X] K'[X] _ _ algQK :=
    dk_polyIntegral (Algebra.IsIntegral.of_finite K K')
  haveI : Algebra.IsIntegral (Risch.GC.K.OC C) (Risch.GC.K.OC D') := ⟨fun u => by
    have huK : IsIntegral K'[X] u := Algebra.IsIntegral.isIntegral (R := K'[X]) u
    have huQ : @IsIntegral K[X] (Risch.GC.K.OC D') _ _ algQO u :=
      @isIntegral_trans K[X] K'[X] (Risch.GC.K.OC D') _ _ _ _ algQO algQK htow hint u huK
    exact @IsIntegral.tower_top K[X] (Risch.GC.K.OC C) (Risch.GC.K.OC D') _ _ _ _ algQO _ htow2 u
      huQ⟩
  have hinj : Function.Injective ψO := by
    intro a b hab
    have h1 := congrArg (fun x : Risch.GC.K.OC D' => (x : FF D')) hab
    exact Subtype.ext (ψ.injective h1)
  obtain ⟨Q, -, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal
    (⊥ : Ideal (Risch.GC.K.OC D')) (by
      intro a ha
      rw [Ideal.mem_under, Ideal.mem_bot] at ha
      rw [show a = 0 from hinj (ha.trans (map_zero ψO).symm)]
      exact zero_mem _)
  have hne : Q ≠ ⊥ := by
    rintro rfl
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    rw [← hQu, Ideal.mem_under, Ideal.mem_bot] at ha
    exact ha0 (hinj (ha.trans (map_zero ψO).symm))
  let Q' : HeightOneSpectrum (Risch.GC.K.OC D') := ⟨Q, hQp, hne⟩
  obtain ⟨P, n, hn, hmem, hval⟩ := exists_under (algebraMap K K') (isAlgebraic_of_rat _ hK') C D' ψ hψ Q'
  have hPv : P = v := by
    refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
    rw [hmem a, ← hQu, Ideal.mem_under]
    exact Q'.valuation_lt_one_iff_mem (K := FF D') (ψO a)
  subst hPv
  exact ⟨Q', n, hn, hval⟩

end LocalK

/-! ### The descent -/

/-- **M2-S7 one level up**, for a finite extension `K'` of `K` (both algebraic over ℚ). -/
theorem dk_principal {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] [Algebra K K'] [FiniteDimensional K K']
    (hK' : Algebra.IsAlgebraic ℚ K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (CM.mapC (algebraMap K K') C).toPolyK)] (D : Risch.GC.K.Divisor C)
    (h : ∃ a, Risch.GC.K.PrincipalRel (CM.mapC (algebraMap K K') C)
      (divBCK (algebraMap K K') C (CM.mapC (algebraMap K K') C) D) 0 a) :
    ∃ a, Risch.GC.K.PrincipalRel C D 0 a := by
  classical
  obtain ⟨b, hb0, hb⟩ := h
  have e := Module.finBasis K K'
  have hrel : RelMapK (algebraMap K K') C (CM.mapC (algebraMap K K') C) (bcMap (algebraMap K K') C) := ⟨bcMap_x (algebraMap K K') C, bcMap_y (algebraMap K K') C, bcMap_constK (algebraMap K K') C⟩
  have hbQ : ∀ Q P (n : ℕ), LiesOverK (algebraMap K K') C (CM.mapC (algebraMap K K') C) Q P n →
      Risch.GC.K.Place.val (CM.mapC (algebraMap K K') C) Q b = WithZero.exp (-((n : ℤ) * D P)) := by
    intro Q P n hl
    rw [hb Q, Finsupp.coe_zero, Pi.zero_apply, zero_sub, divBCK, Finsupp.onFinset_apply,
      divBCFunK_eq (algebraMap K K') C (CM.mapC (algebraMap K K') C) D hl]
  have hψ := bcMap_algebraMap (algebraMap K K') C
  have hy := bcMap_y (algebraMap K K') C
  have hpoly := (toPolyK_mapC (algebraMap K K') C).symm
  have hcK := bcMap_constK (algebraMap K K') C
  obtain ⟨c, hc⟩ := dk_ff_span e (bcMap (algebraMap K K') C) (Algebra.IsIntegral.of_finite K K') hψ hy b
  have hψI := bcMapInf_algebraMap (algebraMap K K') C
  have hyI := bcMapInf_y (algebraMap K K') C
  have hpolyI : (CM.mapC (algebraMap K K') C).atInf.toPolyK = C.atInf.toPolyK.map (ratBC (algebraMap K K')) := by
    rw [atInf_mapC]; exact (toPolyK_mapC (algebraMap K K') C.atInf).symm
  have hcI := bcMapInf_constK (algebraMap K K') C
  have hphi : ∀ z, Risch.GC.K.phiInf (CM.mapC (algebraMap K K') C) (bcMap (algebraMap K K') C z) = bcMapInf (algebraMap K K') C (Risch.GC.K.phiInf C z) :=
    fun z => by
      have hc' := RingHom.congr_fun (phiInf_bcMap (algebraMap K K') C) z
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hc'
      exact hc'
  have hcInf : Risch.GC.K.phiInf (CM.mapC (algebraMap K K') C) b =
      ∑ j, algebraMap K' (FF (CM.mapC (algebraMap K K') C).atInf) (e j) * bcMapInf (algebraMap K K') C (Risch.GC.K.phiInf C (c j)) := by
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Risch.GC.K.phiInf_const, hphi]
  have hXQ : ∀ (w : Risch.GC.K.InfPlace C) (Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC (algebraMap K K') C).atInf))
      (n : ℕ), 1 ≤ n → (∀ a, Q'.valuation (FF (CM.mapC (algebraMap K K') C).atInf) (bcMapInf (algebraMap K K') C a) =
        w.1.valuation (FF C.atInf) a ^ n) →
      algebraMap K'[X] (Risch.GC.K.OC (CM.mapC (algebraMap K K') C).atInf) X ∈ Q'.asIdeal := by
    intro w Q' n hn hrel'
    have hw : w.1.valuation (FF C.atInf) (xF C.atInf) < 1 := by
      rw [xF_eq_algebraMap C.atInf]; exact (w.1.valuation_lt_one_iff_mem _).2 w.2
    have hlt : Q'.valuation (FF (CM.mapC (algebraMap K K') C).atInf) (xF (CM.mapC (algebraMap K K') C).atInf) < 1 := by
      rw [← bcMapInf_x, hrel']; exact pow_lt_one₀ zero_le hw (by omega)
    rw [xF_eq_algebraMap] at hlt
    exact (Q'.valuation_lt_one_iff_mem _).1 hlt
  have hlieI : ∀ (w : Risch.GC.K.InfPlace C) (Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC (algebraMap K K') C).atInf))
      (n : ℕ) (hn : 1 ≤ n) (hrel' : ∀ a, Q'.valuation (FF (CM.mapC (algebraMap K K') C).atInf) (bcMapInf (algebraMap K K') C a) =
        w.1.valuation (FF C.atInf) a ^ n),
      LiesOverK (algebraMap K K') C (CM.mapC (algebraMap K K') C) (.inr ⟨Q', hXQ w Q' n hn hrel'⟩) (.inr w) n := fun w Q' n hn hrel' =>
    ⟨hn, bcMap (algebraMap K K') C, hrel, fun z => by
      simp only [Risch.GC.K.Place.val]
      rw [hphi, hrel']⟩
  -- the component bounds
  have hbound : ∀ P i, Risch.GC.K.Place.val C P (c i) ≤ WithZero.exp (-D P) := by
    intro P i
    rcases P with v | w
    · refine dk_comp_bound e (bcMap (algebraMap K K') C) hK' hψ hy hpoly hcK v (D (.inl v)) c
        (fun Q n hn hrel' => ?_) i
      rw [← hc]
      exact le_of_eq (hbQ (.inl Q) (.inl v) n ⟨hn, bcMap (algebraMap K K') C, hrel, hrel'⟩)
    · refine dk_comp_bound e (bcMapInf (algebraMap K K') C) hK' hψI hyI hpolyI hcI w.1 (D (.inr w))
        (fun j => Risch.GC.K.phiInf C (c j)) (fun Q' n hn hrel' => ?_) i
      rw [← hcInf]
      exact le_of_eq (hbQ _ _ n (hlieI w Q' n hn hrel'))
  obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hb0 (by rw [hc]; exact Finset.sum_eq_zero fun j _ => by rw [hno j, map_zero, mul_zero])
  have hbc0 : bcMap (algebraMap K K') C (c i0) ≠ 0 := (map_ne_zero_iff _ (bcMap (algebraMap K K') C).injective).2 hi0
  have ht0 : bcMap (algebraMap K K') C (c i0) / b ≠ 0 := div_ne_zero hbc0 hb0
  have hpow : ∀ (P : Risch.GC.K.Place C) (n : ℕ),
      WithZero.exp (-D P) ^ n = WithZero.exp (-((n : ℤ) * D P)) := fun P n => by
    rw [← WithZero.exp_nsmul]; congr 1; simp
  have ht1 : ∀ Q, Risch.GC.K.Place.val (CM.mapC (algebraMap K K') C) Q (bcMap (algebraMap K K') C (c i0) / b) ≤ 1 := by
    intro Q
    obtain ⟨P, n, hn, hrel'⟩ := exists_place_over (algebraMap K K') (isAlgebraic_of_rat _ hK') C (bcMap (algebraMap K K') C)
      (bcMap_x (algebraMap K K') C) (bcMap_y (algebraMap K K') C) (bcMap_const (algebraMap K K') C) Q
    rw [ds_val_divK, hrel', hbQ Q P n ⟨hn, bcMap (algebraMap K K') C, hrel, hrel'⟩,
      div_le_one₀ (zero_lt_iff.2 (by simp)), ← hpow]
    exact pow_le_pow_left₀ zero_le (hbound P i0) n
  have ht := ds_val_eq_one _ _ ht0 ht1
  have heqQ : ∀ Q P (n : ℕ), LiesOverK (algebraMap K K') C (CM.mapC (algebraMap K K') C) Q P n →
      Risch.GC.K.Place.val C P (c i0) ^ n = WithZero.exp (-((n : ℤ) * D P)) := by
    intro Q P n hl
    have h1 := ht Q
    obtain ⟨hn, ιF, hF, hv⟩ := hl
    obtain rfl := relMapK_unique hF hrel
    rw [ds_val_divK, div_eq_one_iff_eq (ds_val_ne_zeroK _ Q hb0), hv,
      hbQ Q P n ⟨hn, bcMap (algebraMap K K') C, hrel, hv⟩] at h1
    exact h1
  have hover : ∀ P : Risch.GC.K.Place C, ∃ Q n, LiesOverK (algebraMap K K') C (CM.mapC (algebraMap K K') C) Q P n := by
    intro P
    rcases P with v | w
    · obtain ⟨Q, n, hn, hrel'⟩ := dk_exists_over (bcMap (algebraMap K K') C) hK' hψ v
      exact ⟨.inl Q, n, hn, bcMap (algebraMap K K') C, hrel, hrel'⟩
    · obtain ⟨Q', n, hn, hrel'⟩ := dk_exists_over (bcMapInf (algebraMap K K') C) hK' hψI w.1
      exact ⟨_, n, hlieI w Q' n hn hrel'⟩
  refine ⟨c i0, hi0, fun P => ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  obtain ⟨Q, n, hl⟩ := hover P
  have h1 := heqQ Q P n hl
  refine le_antisymm (hbound P i0) (not_lt.1 fun hlt => ?_)
  have h2 : Risch.GC.K.Place.val C P (c i0) ^ n < WithZero.exp (-D P) ^ n :=
    pow_lt_pow_left₀ hlt zero_le (by have := hl.1; omega)
  rw [h1, hpow] at h2
  exact lt_irrefl _ h2

/-- **Descent of principality along `ι : K →+* K'`** (M2-S7K, M2-S7 at `K = ℚ`). For number fields `K ⊆ K'`
(`ι`, `K'` finite over ℚ) and `C'` the curve with coefficients mapped by `ι`, a `K`-divisor whose base change is
principal over `K'` is principal over `K`. -/
theorem principal_of_baseChange {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K']
    (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] (C' : Curve K')
    [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) (h : ∃ a, Risch.GC.K.PrincipalRel C' (divBCK ι C C' D) 0 a) :
    ∃ a, Risch.GC.K.PrincipalRel C D 0 a := by
  obtain rfl := curve_eq_curveMap ι C C' hC
  letI : Algebra K K' := ι.toAlgebra
  haveI : IsScalarTower ℚ K K' := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, eq_ratCast, eq_ratCast, map_ratCast]
  haveI : FiniteDimensional K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  haveI : Fact (Irreducible (CM.mapC (algebraMap K K') C).toPolyK) := ‹Fact (Irreducible (curveMap ι C).toPolyK)›
  exact dk_principal (Algebra.IsAlgebraic.of_finite ℚ K') C D h

end Risch.GK.BC
