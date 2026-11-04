import Risch.Exp.Spec.DriverDefs
import Risch.Exp.Spec.ExpStepSpec

/-! # P11a item (3): the derivative oracle at an exp level (`derivExp_spec`) -/

/-!
# W2, `derivExp_spec` (proved)
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

set_option linter.unusedSectionVars false



section Core
variable {k : Type*} [Field k] [CharZero k] [Differential k]

omit [CharZero k] in
theorem normal_irr_not_dvd {η p : k[X]} (hp : Irreducible p) (hn : IsNormalPoly η p) :
    ¬ p ∣ Differential.implicitDeriv η p := fun hd =>
  hp.not_isUnit (hn.isUnit_of_dvd' dvd_rfl hd)

/-- If `Δw = h + r` with `h` simple and `r` reduced, then `h` has no pole. -/
theorem simple_denom_isUnit (η : k[X]) {w h r : RatFunc k}
    (he : monomialDerivation (algebraMap k[X] (RatFunc k) η) w = h + r)
    (hs : IsSimpleElt η h) (hr : IsReducedElt η r) : IsUnit h.denom := by
  by_contra hu
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu (RatFunc.denom_ne_zero h)
  have hpn : IsNormalPoly η p := IsNormalPoly.of_dvd hs hpd
  have hn := normal_irr_not_dvd hp hpn
  have hr1 : valuationAt hp r ≤ 1 := (valuation_le_one_iff hp r).mpr fun hd =>
    hn (IsSpecialPoly.of_irreducible_dvd hr (RatFunc.denom_ne_zero r) hp hd)
  obtain ⟨s, hs'⟩ := hpd
  have hps : ¬ p ∣ s := by
    rintro ⟨m, hm⟩
    have h1 : p ∣ Differential.implicitDeriv η h.denom := by
      have e : Differential.implicitDeriv η h.denom =
          p * (p * Differential.implicitDeriv η m + 2 * m * Differential.implicitDeriv η p) := by
        rw [hs', hm, implicitDeriv_mul, implicitDeriv_mul]; ring
      rw [e]; exact dvd_mul_right _ _
    have hcop : IsCoprime h.denom (Differential.implicitDeriv η h.denom) := hs
    exact hp.not_isUnit (hcop.isUnit_of_dvd' (hs' ▸ dvd_mul_right _ _) h1)
  have hh1 : valuationAt hp h ≤ WithZero.exp 1 :=
    ((valuation_of_denom hp (show h.denom = s * p by rw [hs', mul_comm]) hps
      (valuation_algebraMap_self hp) zero_le_one).1 one_pos).le
  have hone : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by norm_num)
  have hW : valuationAt hp (monomialDerivation (algebraMap k[X] (RatFunc k) η) w) ≤
      WithZero.exp 1 := he ▸ (Valuation.map_add _ _ _).trans (max_le hh1 (hr1.trans hone))
  have hw1 := valuation_le_one_of_deriv_le η hp hn hW
  have hd1 := valuation_deriv_le_one hp η hw1
  have hh : valuationAt hp h ≤ 1 := by
    rw [show h = monomialDerivation (algebraMap k[X] (RatFunc k) η) w - r by rw [he]; ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hd1 hr1)
  exact (valuation_le_one_iff hp h).mp hh (hs' ▸ dvd_mul_right _ _)

/-- If `Δw` has no pole away from `t`, then `w`'s denominator is a power of `t`. -/
theorem denom_X_pow_of_deriv (b : k) (hnc : ModelNoNewConstants (C b * X)) {w P : RatFunc k}
    (he : monomialDerivation (algebraMap k[X] (RatFunc k) (C b * X)) w = P)
    (hP : ∀ p : k[X], Irreducible p → ¬ p ∣ X → ¬ p ∣ P.denom) : ∃ j : ℕ, w.denom = X ^ j := by
  have hno : ∀ p : k[X], Irreducible p → ¬ p ∣ X → ¬ p ∣ w.denom := by
    intro p hp hpX
    have hn := not_dvd_implicitDeriv_of_hyperexp b hnc hp hpX
    have hP1 : valuationAt hp P ≤ 1 := (valuation_le_one_iff hp P).mpr (hP p hp hpX)
    have hone : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 1 := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by norm_num)
    exact (valuation_le_one_iff hp w).mp
      (valuation_le_one_of_deriv_le _ hp hn (he ▸ hP1.trans hone))
  have hden0 := RatFunc.denom_ne_zero w
  obtain ⟨u, hu, hnu⟩ := (FiniteMultiplicity.of_not_isUnit irreducible_X.not_isUnit
    hden0).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity X w.denom, ?_⟩
  have huu : IsUnit u := by
    by_contra hnu'
    obtain ⟨p, hp, hpu⟩ := WfDvdMonoid.exists_irreducible_factor hnu'
      (fun h0 => hden0 (by rw [hu, h0, mul_zero]))
    have hpX : ¬ p ∣ X := fun h => hnu ((hp.associated_of_dvd irreducible_X h).symm.dvd.trans hpu)
    exact hno p hp hpX (hu ▸ dvd_mul_of_dvd_right hpu _)
  have hm : u.Monic := by
    have := RatFunc.monic_denom w
    rw [hu] at this
    exact Monic.of_mul_monic_left (monic_X_pow _) this
  conv_lhs => rw [hu, (hm.isUnit_iff).mp huu, mul_one]

end Core


section F
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

theorem deriv_C_mul_X_zpow (η₀ : K) (c : K) (i : ℤ) :
    Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) (Frac.C c * Frac.X ^ i) =
      Frac.C (c′ + (i : K) * η₀ * c) * Frac.X ^ i := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, Frac.derivation_C, Frac.derivation_X_of_C_mul_X]
  simp only [smul_eq_mul, zsmul_eq_mul]
  have hX : (Frac.X : Frac K) ≠ 0 := Frac.X_ne_zero
  rw [map_add, map_mul, map_mul, map_intCast]
  rw [zpow_sub_one₀ hX]
  field_simp
  ring

theorem laurent_deriv (η₀ : K) (U : Finset ℤ) (w : ℤ → K) :
    Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)
      (∑ i ∈ U, Frac.C (w i) * Frac.X ^ i) =
      ∑ i ∈ U, Frac.C ((w i)′ + (i : K) * η₀ * w i) * Frac.X ^ i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => deriv_C_mul_X_zpow η₀ (w i) i

omit [CharZero K] [Differential K] in
theorem laurent_eq_zero (U : Finset ℤ) (e : ℤ → K)
    (h : ∑ i ∈ U, Frac.C (e i) * (Frac.X : Frac K) ^ i = 0) : ∀ i ∈ U, e i = 0 := by
  have h1 : ∑ i ∈ U, RatFunc.C (e i) * (RatFunc.X : RatFunc K) ^ i = 0 := by
    have := congrArg Frac.toRF h
    rw [← Frac.toRFHom_apply, map_sum] at this
    simpa [Frac.toRF_zpow] using this
  set N : ℕ := ∑ i ∈ U, i.natAbs
  have hN : ∀ i ∈ U, 0 ≤ i + N := fun i hi => by
    have := Finset.single_le_sum (f := fun i : ℤ => i.natAbs) (fun _ _ => Nat.zero_le _) hi
    omega
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h2 : algebraMap K[X] (RatFunc K) (∑ i ∈ U, C (e i) * X ^ (i + N).toNat) = 0 := by
    have := congrArg (· * (RatFunc.X : RatFunc K) ^ N) h1
    simp only [zero_mul, Finset.sum_mul] at this
    rw [← this, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, mul_assoc,
      ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hX]
    congr 2
    have := hN i hi
    omega
  have h3 := (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp h2
  intro i₀ hi₀
  have h4 := congrArg (fun q => q.coeff (i₀ + N).toNat) h3
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h4
  rw [Finset.sum_eq_single i₀] at h4
  · simpa using h4
  · intro i hi hne
    have := hN i hi
    have := hN i₀ hi₀
    split_ifs with hh
    · omega
    · rfl
  · intro h; exact absurd hi₀ h

omit [CharZero K] [Differential K] in
theorem laurent_of_den (x : Frac K) (j : ℕ) (h : x.1.den = CompPoly.CPolynomial.X ^ j) :
    ∃ U : Finset ℤ, ∃ w : ℤ → K, x = ∑ i ∈ U, Frac.C (w i) * Frac.X ^ i := by
  set p := x.1.num
  refine ⟨(Finset.range (p.natDegree + 1)).image (fun m : ℕ => (m : ℤ) - j),
    fun i => p.coeff (i + j).toNat, ?_⟩
  rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
  conv_lhs => rw [frac_eq_div x, h, ofP_X_pow, ofP_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_div_assoc, zpow_sub₀ Frac.X_ne_zero, zpow_natCast, zpow_natCast]
  congr 3
  omega

omit [CharZero K] [Differential K] in
theorem laurent_extend (U V : Finset ℤ) (hUV : U ⊆ V) (f : ℤ → K) :
    ∑ i ∈ U, Frac.C (f i) * (Frac.X : Frac K) ^ i =
      ∑ i ∈ V, Frac.C (if i ∈ U then f i else 0) * Frac.X ^ i := by
  rw [← Finset.sum_subset hUV (f := fun i => Frac.C (if i ∈ U then f i else 0) * Frac.X ^ i)
    (fun i _ hi => by simp [hi])]
  exact Finset.sum_congr rfl fun i hi => by simp [hi]
  
theorem coef_of_deriv (η₀ : K) (x : Frac K) (j : ℕ) (hden : x.1.den = CompPoly.CPolynomial.X ^ j)
    (S : Finset ℤ) (a : ℤ → K)
    (hD : Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) x =
      ∑ i ∈ S, Frac.C (a i) * Frac.X ^ i) :
    ∀ i ∈ S, ∃ y : K, y′ + (i : K) * η₀ * y = a i := by
  obtain ⟨U, w, rfl⟩ := laurent_of_den x j hden
  rw [laurent_deriv] at hD
  set V := U ∪ S
  rw [laurent_extend U V Finset.subset_union_left, laurent_extend S V Finset.subset_union_right]
    at hD
  have h0 := sub_eq_zero.mpr hD
  rw [← Finset.sum_sub_distrib] at h0
  simp_rw [← sub_mul, ← map_sub] at h0
  have := laurent_eq_zero V _ h0
  intro i hi
  have hiV : i ∈ V := Finset.mem_union_right _ hi
  have hz := this i hiV
  simp only [hi, ite_true] at hz
  split_ifs at hz with hU
  · exact ⟨w i, sub_eq_zero.mp hz⟩
  · exact ⟨0, by rw [zero_sub, neg_eq_zero] at hz; simp [hz]⟩

end F


section F2
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

omit [CharZero K] [Differential K] in
theorem toPoly_tpX (η₀ : K) :
    CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) = C η₀ * X := by
  rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.X_toPoly]

theorem toRF_derivX (η₀ : K) (f : Frac K) :
    Frac.toRF (Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f) =
      monomialDerivation (algebraMap K[X] (RatFunc K) (C η₀ * X)) (Frac.toRF f) := by
  rw [Frac.toRF_derivation, monomialDerivation_apply, Frac.tpRF, toPoly_tpX]

theorem hermite_den_deg_zero [FastResultant K] (η₀ : K) (f v : Frac K)
    (hv : Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) v = f) :
    (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.1.natDegree = 0 := by
  set tp : Poly K := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
  have hred := (RatFn.hermiteReduceM_isReduced tp f.1).2.1
  have hspec := RatFn.hermiteReduceM_spec tp f.1
  show (RatFn.hermiteReduceM tp f.1).2.1.den.natDegree = 0
  generalize RatFn.hermiteReduceM tp f.1 = ghr at hred hspec ⊢
  obtain ⟨g, h, r⟩ := ghr
  obtain ⟨hf, hs, hr, -⟩ := hspec
  have hf' : Frac.toRF f = monomialDerivation (algebraMap K[X] (RatFunc K) (C η₀ * X))
      g.toRatFunc + h.toRatFunc + r.toRatFunc := by
    rw [← toPoly_tpX]; exact hf
  rw [← hv, toRF_derivX] at hf'
  have he : monomialDerivation (algebraMap K[X] (RatFunc K) (C η₀ * X))
      (Frac.toRF v - g.toRatFunc) = h.toRatFunc + r.toRatFunc := by
    rw [map_sub, hf']; ring
  rw [← toPoly_tpX] at he
  have hu := simple_denom_isUnit _ he hs hr
  rw [denom_toRatFunc_of_isReduced _ hred] at hu
  rw [CompPoly.CPolynomial.natDegree_toPoly]
  exact Polynomial.natDegree_eq_zero_of_isUnit hu

theorem den_X_pow_of_deriv (η₀ : K) (hnc : ModelNoNewConstants (C η₀ * X)) (x : Frac K)
    (S : Finset ℤ) (a : ℤ → K)
    (hD : Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) x =
      ∑ i ∈ S, Frac.C (a i) * Frac.X ^ i) :
    ∃ j : ℕ, x.1.den = CompPoly.CPolynomial.X ^ j := by
  have hD' := congrArg Frac.toRF hD
  rw [toRF_derivX] at hD'
  obtain ⟨j, hj⟩ := denom_X_pow_of_deriv η₀ hnc hD' (fun p hp hpX => by
    rw [← valuation_le_one_iff hp, ← Frac.toRFHom_apply, map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_zpow₀, Frac.toRFHom_apply, Frac.toRFHom_apply, Frac.toRF_C, Frac.toRF_X,
      ← RatFunc.algebraMap_X, Valuation.map_mul, map_zpow₀,
      (valuation_algebraMap_eq_one_iff hp X).mpr hpX, one_zpow, mul_one,
      ← RatFunc.algebraMap_C]
    exact valuation_algebraMap_le_one hp _)
  refine ⟨j, CompPoly.CPolynomial.toPoly_injective ?_⟩
  rw [← (toRF_num_denom x).2, hj, CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]

end F2


section F3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [FastResultant K]
  [Differential K]

theorem sqfree_deg_zero (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (tp : Poly K) (f : Frac K) (Rm : Poly ℚ) (hRm : readMonic (xI tp f).2.2.2 = some Rm)
    (hd : (xI tp f).2.2.1.natDegree = 0) : (sqfreeQ Rm).natDegree = 0 := by
  set R := (xI tp f).2.2.2
  obtain ⟨hR0, -⟩ := xI_R_ne tp f
  have hspec := readMonic_spec hread R Rm hRm
  have hRP : (CompPoly.CPolynomial.toPoly Rm).map (Rat.castHom K) =
      Polynomial.C R.leadingCoeff⁻¹ * CompPoly.CPolynomial.toPoly R := by
    rw [← toPoly_toK, hspec, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
  have hRP0 : CompPoly.CPolynomial.toPoly R ≠ 0 :=
    (CompPoly.CPolynomial.toPoly_eq_zero_iff R).not.mpr hR0
  have hlc : R.leadingCoeff ≠ 0 := by
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hRP0
  have hRmdeg : Rm.natDegree = R.natDegree := by
    have := congrArg Polynomial.natDegree hRP
    rw [Polynomial.natDegree_map_eq_of_injective (Rat.castHom K).injective,
      Polynomial.natDegree_C_mul (inv_ne_zero hlc), ← CompPoly.CPolynomial.natDegree_toPoly,
      ← CompPoly.CPolynomial.natDegree_toPoly] at this
    exact this
  have hRm0' : Rm ≠ 0 := fun h => by
    have hP : (CompPoly.CPolynomial.toPoly Rm) = 0 := by
      rw [h, CompPoly.CPolynomial.toPoly_zero]
    rw [hP, Polynomial.map_zero] at hRP
    exact hRP0 ((mul_eq_zero.mp hRP.symm).resolve_left (by
      rw [Polynomial.C_eq_zero]; exact inv_ne_zero hlc))
  obtain ⟨-, -, -, ⟨c, hc⟩, -⟩ := sqfreeQ_spec Rm hRm0'
  have hRmP0 : (CompPoly.CPolynomial.toPoly Rm) ≠ 0 :=
    (CompPoly.CPolynomial.toPoly_eq_zero_iff Rm).not.mpr hRm0'
  have hle1 : (sqfreeQ Rm).natDegree ≤ Rm.natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly Rm]
    exact Polynomial.natDegree_le_of_dvd ⟨CompPoly.CPolynomial.toPoly c, by
      rw [← CompPoly.CPolynomial.toPoly_mul, ← hc]⟩ hRmP0
  have hR0deg : R.natDegree = 0 := (xI_deg_zero tp f hd).2
  omega

theorem logPartT_empty (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (tp : Poly K) (f : Frac K) (fast : Bool) (Rs : Poly ℚ → List (Poly ℚ))
    (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
    (hd : (xI tp f).2.2.1.natDegree = 0)
    (h : logPartT fast tp Rs (xI tp f).1 (xI tp f).2.1 (xI tp f).2.2.1 (xI tp f).2.2.2 =
      some (logs, roots)) : logs = [] ∧ roots = [] := by
  unfold logPartT at h
  cases hRm : readMonic (xI tp f).2.2.2 with
  | none => rw [hRm] at h; cases h
  | some Rm =>
    rw [hRm] at h
    obtain ⟨-, -, -, h0, hrest⟩ := xI_data hread tp f Rm hRm
    have hr0 : (restQ (sqfreeQ Rm)).natDegree = 0 := by
      by_contra hne; have := hrest (by omega); omega
    have hsd := sqfree_deg_zero hread tp f Rm hRm hd
    have hrts : Poly.fastRationalRoots (sqfreeQ Rm) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro r hr
      have hev := Poly.mem_fastRationalRoots hr
      have hdP : (CompPoly.CPolynomial.toPoly (sqfreeQ Rm)).natDegree = 0 := by
        rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hsd
      apply h0
      rw [CompPoly.CPolynomial.eval_toPoly]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdP, Polynomial.eval_C] at hev ⊢
      exact hev
    simp only [hrts, List.map_nil] at h
    simp only [hr0, ite_true] at h
    cases h
    exact ⟨rfl, rfl⟩

theorem expLogStage_ok_empty (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)}
    {roots : List (RootSumG (Frac K))} {s : Finset ℤ} {a : ℤ → K}
    (h : expLogStage η₀ Rs f = .ok v₀ logs roots s a)
    (hd : (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.1.natDegree = 0) :
    logs = [] ∧ roots = [] := by
  set tp : Poly K := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
  have key : ∀ fast r, expLogTail tp f (Frac.mk (RatFn.hermiteReduceM tp f.1).1)
      (logPartT fast tp Rs (xI tp f).1 (xI tp f).2.1 (xI tp f).2.2.1 (xI tp f).2.2.2) = some r →
      r = .ok v₀ logs roots s a → logs = [] ∧ roots = [] := by
    intro fast r hr hre
    obtain ⟨logs', roots', s', a', he, hl, -, -⟩ := expLogTail_some _ _ _ _ _ hr
    rw [hre] at he
    simp only [LogResE.ok.injEq] at he
    obtain ⟨-, rfl, rfl, -, -⟩ := he
    exact logPartT_empty hread tp f fast Rs _ _ hd hl
  unfold expLogStage at h
  dsimp only at h
  split_ifs at h with hc
  split at h
  · rename_i r hr
    exact key true r hr h
  · split at h
    · rename_i r hr
      exact key false r hr h
    · cases h

end F3


section A
variable {A Q : Type*}

theorem all_some : ∀ {l : List (Ans3 A Q)} {xs : List A}, Ans3.all l = .some xs →
    l = xs.map .some
  | [], xs, h => by simp [Ans3.all] at h; subst h; rfl
  | a :: l, xs, h => by
    cases a <;> cases hl : Ans3.all l <;> simp [Ans3.all, hl] at h
    subst h
    simp [all_some hl]

theorem all_none : ∀ {l : List (Ans3 A Q)}, Ans3.all l = .none → Ans3.none ∈ l
  | [], h => by simp [Ans3.all] at h
  | a :: l, h => by
    cases a <;> cases hl : Ans3.all l <;> simp [Ans3.all, hl] at h ⊢ <;>
      exact all_none hl

theorem all_undec : ∀ {l : List (Ans3 A Q)} {qs : List Q}, Ans3.all l = .undecided qs →
    ∃ qs', Ans3.undecided qs' ∈ l ∧ ∀ q ∈ qs', q ∈ qs
  | [], qs, h => by simp [Ans3.all] at h
  | a :: l, qs, h => by
    cases a <;> cases hl : Ans3.all l <;> simp [Ans3.all, hl] at h
    · obtain ⟨qs', h1, h2⟩ := all_undec hl
      exact ⟨qs', List.mem_cons_of_mem _ h1, fun q hq => h ▸ h2 q hq⟩
    · rename_i q₁ _
      exact ⟨q₁, List.mem_cons_self, fun q hq => h ▸ hq⟩
    · rename_i q₁ q₂
      exact ⟨q₁, List.mem_cons_self, fun q hq => h ▸ List.mem_append_left _ hq⟩

end A

section Inv
variable {A B Q : Type*}

theorem map_eq_some' {f : A → B} {x : Ans3 A Q} {y : B} (h : Ans3.map f x = .some y) :
    ∃ a, x = .some a ∧ y = f a := by
  cases x <;> simp [Ans3.map] at h ⊢; exact h.symm

theorem map_eq_none' {f : A → B} {x : Ans3 A Q} (h : Ans3.map f x = .none) : x = .none := by
  cases x <;> simp [Ans3.map] at h ⊢

theorem map_eq_undec' {f : A → B} {x : Ans3 A Q} {qs : List Q} (h : Ans3.map f x = .undecided qs) :
    x = .undecided qs := by
  cases x <;> simp [Ans3.map] at h ⊢; exact h

end Inv

section Inv2
variable {n : ℕ} {T : Tower n} (st : Step n)

theorem rdeAns_some {o : RdeOutX T} {y : Lvl n} (h : rdeAns st o = .some y) :
    o = .sol y ∨ o = .err := by
  cases o <;> simp [rdeAns] at h ⊢; exact h

theorem rdeAns_none {o : RdeOutX T} (h : rdeAns st o = .none) : o = .no := by
  cases o <;> simp [rdeAns] at h ⊢

theorem rdeAns_undec {o : RdeOutX T} {qs} (h : rdeAns st o = .undecided qs) :
    ∃ qs₀, o = .undecided qs₀ ∧ qs = qs₀.map (PLDQ.lift st) := by
  cases o <;> simp [rdeAns] at h ⊢; exact h.symm

theorem derivAns_some {o : Ans3 (Lvl n) (PLDQ T)} {y : Lvl n} (h : derivAns st o = .some y) :
    o = .some y := by
  cases o <;> simp [derivAns] at h ⊢; exact h

theorem derivAns_none {o : Ans3 (Lvl n) (PLDQ T)} (h : derivAns st o = .none) : o = .none := by
  cases o <;> simp [derivAns] at h ⊢

theorem derivAns_undec {o : Ans3 (Lvl n) (PLDQ T)} {qs} (h : derivAns st o = .undecided qs) :
    ∃ qs₀, o = .undecided qs₀ ∧ qs = qs₀.map (PLDQ.lift st) := by
  cases o <;> simp [derivAns] at h ⊢; exact h.symm

end Inv2

theorem sum_of_map_some {M Q : Type*} [AddCommGroup M] (δ : M →+ M) (G : ℤ → Ans3 M Q)
    (F : ℤ → M) : ∀ (L : List ℤ) (xs : List M), xs.map Ans3.some = L.map G →
      (∀ i ∈ L, ∀ y, G i = .some y → δ y = F i) → δ xs.sum = (L.map F).sum
  | [], xs, h, _ => by
    cases xs with
    | nil => simp
    | cons _ _ => simp at h
  | i :: L, xs, h, hG => by
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.sum_cons, List.map_cons, List.sum_cons, map_add,
        hG i List.mem_cons_self x h.1.symm,
        sum_of_map_some δ G F L xs h.2 (fun j hj => hG j (List.mem_cons_of_mem _ hj))]

theorem derivExp_spec {n : ℕ} (T' : Tower n) (b0 : Lvl n) (hT' : T'.IsLogBelowExp)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (rde : Lvl n → Lvl n → RdeOutX T')
    (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T')) (h1 : RdeSpec T' rde) (h2 : DerivSpec T' deriv) :
    DerivSpec (T'.snoc (.exp b0)) (derivExp T' b0 rde deriv) := by
  intro γ
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hreg0 : IsRegularTower T' := IsRegularTower.of_snoc hreg
  have hDs : ∀ f : Lvl (n + 1), (T'.snoc (.exp b0)).D f =
      Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofL f) :=
    fun f => rfl
  have hnc : ModelNoNewConstants (C (T'.D b0) * X) := by
    have := OracleSpec.hnc_of_regular T' (.exp b0) hreg _ hDs
    rwa [toPoly_tpX] at this
  have hread : ∀ (x : Lvl n) (q : ℚ), ToRat.toRat? x = some q → x = (q : Lvl n) :=
    fun x q h => lvlToRat_sound n x q h
  have hok : ∀ {v₀ logs roots s a}, expLogStage (T'.D b0) (fun R => [R]) (ofL γ) =
      .ok v₀ logs roots s a → logs = [] → roots = [] →
      ofL γ = Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) v₀ +
        ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i := by
    intro v₀ logs roots s a hst hl hr
    subst hl hr
    have h := expLogStage_ok_eq _ _ _ hst
    simp only [List.map_nil, List.sum_nil, add_zero] at h
    exact h
  have fwd : ∀ {v₀ logs roots s a}, expLogStage (T'.D b0) (fun R => [R]) (ofL γ) =
      .ok v₀ logs roots s a → (∃ v : Lvl (n + 1), (T'.snoc (.exp b0)).D v = γ) →
      logs = [] ∧ roots = [] ∧
        ∀ i ∈ insert 0 s, ∃ y : Lvl n, T'.D y + ((i : ℤ) : Lvl n) * T'.D b0 * y = a i := by
    intro v₀ logs roots s a hst ⟨v, hv⟩
    have hv' : Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofL v)
        = ofL γ := hv
    have hd := hermite_den_deg_zero (T'.D b0) (ofL γ) (ofL v) hv'
    obtain ⟨hl, hr⟩ := expLogStage_ok_empty hread _ _ _ hst hd
    have heq := hok hst hl hr
    have hD : Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
        (ofL v - v₀) = ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i := by
      rw [map_sub, hv', heq]; ring
    obtain ⟨j, hj⟩ := den_X_pow_of_deriv _ hnc _ _ _ hD
    exact ⟨hl, hr, coef_of_deriv _ _ j hj _ _ hD⟩
  unfold derivExp
  dsimp only
  generalize hst : expLogStage (T'.D b0) (fun R => [R]) (ofL γ) = st
  rcases st with ⟨v₀, _ | ⟨l, logs⟩, _ | ⟨r, roots⟩, s, a⟩ | _ | _
  all_goals dsimp only
  · set G : ℤ → Ans3 (Frac (Lvl n)) (PLDQ (T'.snoc (.exp b0))) := fun i =>
      Ans3.map (fun v => Frac.C v * Frac.X ^ i)
        (rdeAns (Step.exp b0) (rde (↑i * T'.D b0) (a i))) with hG
    set last : Ans3 (Frac (Lvl n)) (PLDQ (T'.snoc (.exp b0))) :=
      Ans3.map (fun v => Frac.C v) (derivAns (Step.exp b0) (deriv (a 0))) with hlast
    set L := (s.sort fun x1 x2 => x1 ≤ x2) with hL
    have hmem : ∀ x, x ∈ L.map G ++ [last] → (∃ i ∈ s, G i = x) ∨ x = last := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        exact Or.inl ⟨i, (Finset.mem_sort _).mp hi, rfl⟩
      · exact Or.inr (List.mem_singleton.mp h)
    have heq := hok hst rfl rfl
    have h0s := expLogStage_ok_zero _ _ _ hst
    have noex_i : ∀ i ∈ s, (¬ ∃ y : Lvl n, T'.D y + ((i : ℤ) : Lvl n) * T'.D b0 * y = a i) →
        ¬ ∃ v : Lvl (n + 1), (T'.snoc (.exp b0)).D v = γ := fun i hi hn hex =>
      hn ((fwd hst hex).2.2 i (Finset.mem_insert_of_mem hi))
    have noex_0 : (¬ ∃ y : Lvl n, T'.D y = a 0) →
        ¬ ∃ v : Lvl (n + 1), (T'.snoc (.exp b0)).D v = γ := fun hn hex => by
      obtain ⟨y, hy⟩ := (fwd hst hex).2.2 0 (Finset.mem_insert_self _ _)
      exact hn ⟨y, by simpa using hy⟩
    cases hall : Ans3.all (L.map G ++ [last]) with
    | some xs =>
      show (T'.snoc (.exp b0)).D (toL (v₀ + xs.sum)) = γ
      obtain ⟨xs₁, xs₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp (all_some hall).symm
      obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.mp h₂
      set tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X
      have hδ : Frac.derivation tp xs₁.sum =
          (L.map fun i => Frac.C (a i) * Frac.X ^ i).sum :=
        sum_of_map_some (Frac.derivation tp).toLinearMap.toAddMonoidHom G _ L xs₁ h₁
          (fun i _ y hy => by
            obtain ⟨w, hw, rfl⟩ := map_eq_some' hy
            rcases rdeAns_some _ hw with hsol | herr
            · have := (h1 _ _).2.1 w hsol
              show Frac.derivation tp (Frac.C w * Frac.X ^ i) = _
              rw [deriv_C_mul_X_zpow]
              exact congrArg (fun c => Frac.C c * Frac.X ^ i) this
            · exact absurd herr (h1 _ _).1)
      obtain ⟨w, hw, rfl⟩ := map_eq_some' hx.symm
      have hw0 : T'.D w = a 0 := by
        have := h2 (a 0)
        rw [derivAns_some _ hw] at this
        exact this
      have hsum : (L.map fun i => Frac.C (a i) * Frac.X ^ i).sum =
          ∑ i ∈ s, Frac.C (a i) * Frac.X ^ i := by
        rw [hL, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      show Frac.derivation tp (v₀ + (xs₁ ++ [Frac.C w]).sum) = ofL γ
      rw [heq, List.sum_append, List.sum_singleton, map_add, map_add, hδ, Frac.derivation_C,
        Finset.sum_insert h0s, hsum, zpow_zero, mul_one]
      show _ + (_ + Frac.C (T'.D w)) = _
      rw [hw0]
      abel
    | none =>
      show ¬ ∃ v : Lvl (n + 1), (T'.snoc (.exp b0)).D v = γ
      rcases hmem _ (all_none hall) with ⟨i, hi, hGi⟩ | hl
      · exact noex_i i hi ((h1 _ _).2.2.1 (rdeAns_none _ (map_eq_none' hGi)))
      · apply noex_0
        have := h2 (a 0)
        rw [derivAns_none _ (map_eq_none' hl.symm)] at this
        exact this
    | undecided qs =>
      show qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ v : Lvl (n + 1), (T'.snoc (.exp b0)).D v = γ)
      obtain ⟨qs', hm, hsub⟩ := all_undec hall
      have key : ∀ (E : Prop) (qs₀ : List (PLDQ T')), qs' = qs₀.map (PLDQ.lift (.exp b0)) →
          (qs₀ ≠ [] ∧ ((∀ q ∈ qs₀, ¬ q.Holds) → ¬ E)) →
          (¬ E → ¬ ∃ v : Lvl (n + 1), (T'.snoc (.exp b0)).D v = γ) →
          qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ v : Lvl (n + 1), (T'.snoc (.exp b0)).D v = γ) := by
        intro E qs₀ hq hsp hE
        refine ⟨fun hqs => ?_, fun hnot => hE (hsp.2 fun q hq₀ hH => hnot _
          (hsub _ (hq ▸ List.mem_map_of_mem hq₀)) ((PLDQ.lift_holds _ _).mpr hH))⟩
        obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil qs₀ hsp.1
        have := hsub _ (hq ▸ List.mem_map_of_mem hq₀)
        rw [hqs] at this
        simp at this
      rcases hmem _ hm with ⟨i, hi, hGi⟩ | hl
      · obtain ⟨qs₀, hu, hq⟩ := rdeAns_undec _ (map_eq_undec' hGi)
        exact key _ qs₀ hq ((h1 _ _).2.2.2 qs₀ hu) (noex_i i hi)
      · obtain ⟨qs₀, hu, hq⟩ := derivAns_undec _ (map_eq_undec' hl.symm)
        have := h2 (a 0)
        rw [hu] at this
        exact key _ qs₀ hq this noex_0
  · intro hex; exact absurd (fwd hst hex).2.1 (by simp)
  · intro hex; exact absurd (fwd hst hex).1 (by simp)
  · intro hex; exact absurd (fwd hst hex).1 (by simp)
  · rintro ⟨v, hv⟩
    let Cb := AlgebraicClosure ℚ
    let _ : Differential (MO Cb (n + 1)) := ⟨MD Cb (T'.snoc (.exp b0))⟩
    apply expLogStage_no T' hreg0 b0 hreg γ Cb hst
    refine (hasElementaryIntegral_of_eq_deriv (v := emb Cb (n + 1) v) ?_).anyConstants
    show MD Cb (T'.snoc (.exp b0)) (emb Cb (n + 1) v) = _
    rw [← emb_D, hv]
  · exact absurd hst (expLogStage_ne_err T' hT' hreg0 b0 hreg γ)
end Risch.Exp


