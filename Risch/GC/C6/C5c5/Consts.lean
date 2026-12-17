import Risch.GC.C6.C5c5.BranchC
import Risch.GC.R2HOne

/-!
# ADR 0065 C6-7de (C5c-5 over `K`, a copy of `Risch.GC.C5c`'s file), S12: on an accepted curve the constants of `FF C` are `K`

`FF C` carries Mathlib's derivation on `AdjoinRoot` extending `d/dx` (GI-D6's local `Fact Monic` instance, as in C3).
* `ratFunc_const`: `f′ = 0` in `K(x)` gives `f ∈ K` (`f = p/q` coprime: `p′q = pq′` forces `q ∣ q′`, so `q′ = 0`).
* `const_of_deriv_eq_zero`: if `c′ = 0`, the coefficients of `c`'s minimal polynomial over `K(x)` have zero derivative
  (`(aeval c m)′ = aeval c (m′)` has lower degree), so they lie in `K`, `c` is integral over `K`, and C1's
  `const_of_integral` (with `AbsIrr` from `accept_sound`) puts `c` in `K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial Risch.GC Risch.GC.C5b.OverK
open scoped Differential Risch

-- GI-D6's local instance (ADR 0032), as in C3, and the zero derivation of `K` (`C3FF`).
attribute [local instance] zeroDiffK zeroDiffK_fact factMonicK

/-- **The constants of `K(x)` are `K`.** -/
lemma ratFunc_const (f : RatFunc K) (hf : f′ = 0) : ∃ c : K, f = algebraMap K (RatFunc K) c := by
  have hf' : Risch.ratDeriv f = 0 := hf
  set p := f.num
  set q := f.denom
  have hq : q ≠ 0 := f.denom_ne_zero
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hfpq : f = RatFunc.mk p q := by rw [RatFunc.mk_eq_div, RatFunc.num_div_denom]
  rw [hfpq, Risch.ratDeriv_mk p q hq, Risch.ratDerivAux, div_eq_zero_iff] at hf'
  have hnum : derivative p * q - p * derivative q = 0 := by
    rcases hf' with h | h
    · apply hinj; rw [map_sub, map_mul, map_mul, map_zero]; exact h
    · exact absurd h (pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hq))
  have hcop : IsCoprime p q := RatFunc.isCoprime_num_denom f
  have hdq : q ∣ derivative q := by
    have : q ∣ p * derivative q := ⟨derivative p, by linear_combination -hnum⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have hq' : derivative q = 0 := by
    by_contra h
    have h1 := Polynomial.natDegree_le_of_dvd hdq h
    by_cases hd0 : q.natDegree = 0
    · exact h (Polynomial.derivative_of_natDegree_zero hd0)
    · exact absurd h1 (not_le.2 (Polynomial.natDegree_derivative_lt hd0))
  have hp' : derivative p = 0 := by
    rw [hq', mul_zero, sub_zero] at hnum
    exact (mul_eq_zero.1 hnum).resolve_right hq
  have hqC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_derivative_eq_zero hq')
  have hpC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_derivative_eq_zero hp')
  obtain ⟨a, ha⟩ : ∃ a, p = Polynomial.C a := ⟨_, hpC⟩
  obtain ⟨b, hb⟩ : ∃ b, q = Polynomial.C b := ⟨_, hqC⟩
  have hC : ∀ x : K, algebraMap K[X] (RatFunc K) (Polynomial.C x) = algebraMap K (RatFunc K) x := fun x => by
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
  refine ⟨a / b, ?_⟩
  rw [hfpq, RatFunc.mk_eq_div, ha, hb, hC, hC, map_div₀]

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}

/-- **S12 (`const_of_deriv_eq_zero`).** -/
theorem const_of_deriv_eq_zero (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hA : AC.checkAccept C B mc Bi mci δ = true) (c : FF C) (hc : c′ = 0) :
    c ∈ Set.range (algebraMap K (FF C)) := by
  classical
  have hint : IsIntegral (RatFunc K) c := Algebra.IsIntegral.isIntegral c
  set m := minpoly (RatFunc K) c with hm
  have hmon : m.Monic := minpoly.monic hint
  have h0 := Differential.deriv_aeval_eq c m
  rw [minpoly.aeval, hc, mul_zero, add_zero, Derivation.map_zero] at h0
  have hmc : Differential.mapCoeffs m = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero (RatFunc K) c hne h0.symm
    have hlt : (Differential.mapCoeffs m).degree < (m.natDegree : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [Differential.coeff_mapCoeffs]
      rcases (Nat.le_iff_lt_or_eq.1 hk) with hk | hk
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, Derivation.map_zero]
      · rw [← hk, hmon.coeff_natDegree, Derivation.map_one_eq_zero]
    rw [← hm, Polynomial.degree_eq_natDegree hmon.ne_zero] at hle
    exact absurd (hle.trans_lt hlt) (lt_irrefl _)
  have hcoef : ∀ k, m.coeff k ∈ Set.range (algebraMap K (RatFunc K)) := fun k => by
    have := congrArg (fun P => P.coeff k) hmc
    simp only [Differential.coeff_mapCoeffs, Polynomial.coeff_zero] at this
    obtain ⟨q, hq⟩ := ratFunc_const _ this
    exact ⟨q, hq.symm⟩
  have hlifts : m ∈ Polynomial.lifts (algebraMap K (RatFunc K)) :=
    (Polynomial.lifts_iff_coeff_lifts m).2 hcoef
  obtain ⟨g, hg, -, hgm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hmon
  have hintQ : IsIntegral K c := ⟨g, hgm, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap (RatFunc K), hg, minpoly.aeval]⟩
  have hbot := Risch.GC.R2.const_of_integral C (AC.accept_sound C B mc Bi mci δ hA) hn hl c
    hintQ
  obtain ⟨q, hq⟩ := hbot
  exact ⟨q, hq⟩

end Risch.GC.C5c.OverK
