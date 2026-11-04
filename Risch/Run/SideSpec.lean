import Risch.Run.ProducerSpec
import Risch.Run.ToRatSpec

/-!
# Side conditions of the log part (ADR 0005 P10c status 7, Appendix I v2 §5; M-2, M-4)
-/

namespace Risch.Run

open CompPoly Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

/-- **The monic part is read** (Appendix I v2 §5, signed off; M-2, row 5): `monicConstB` makes each
ratio a `T.D` constant, regularity makes it rational, `lvlToRat_ratCast` reads it. -/
theorem readMonic_isSome {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (R : Poly (Lvl n))
    (hR : R ≠ 0) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    monicConstB R = true → (readMonic R).isSome := by
  letI : Differential (Lvl n) := ⟨T.D⟩
  intro hm
  unfold monicConstB at hm
  rw [List.all_eq_true] at hm
  unfold readMonic
  simp only
  rw [if_neg]
  · rfl
  · rw [Bool.not_eq_true, List.any_eq_false]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hconst : T.D (R.coeff i / R.leadingCoeff) = 0 := of_decide_eq_true (hm i hi)
    obtain ⟨q, hq⟩ := hreg _ hconst
    rw [hq]
    show ¬ (lvlToRat n (q : Lvl n)).isNone = true
    rw [lvlToRat_ratCast]
    simp

/-- **Hermite's denominator is monic** (Appendix I v2 §5, signed off): it is reduced. -/
theorem logInputs_den_monic {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [Differential K] (η₀ : K) (f : Frac K) : (logInputs η₀ f).2.2.1.leadingCoeff = 1 := by
  have hred : (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1.IsReduced :=
    RatFn.normalize_isReduced _
  have := hred.1
  simp only [CPolynomial.monic, beq_iff_eq] at this
  exact this

/-- **The converse of `ippEntryX_some`** (Appendix I v2 §6, signed off): a remainder whose image
is a polynomial is entered. -/
theorem ippEntryX_isSome {K L : Type*} [Field K] [DecidableEq K] [Field L] (φ : K →+* L)
    (rem : RatFn K) (h : rm φ rem ∈ (algebraMap L[X] (RatFunc L)).range) :
    (ippEntryX rem).isSome := by
  unfold ippEntryX
  set r := RatFn.normalizeR rem with hr
  have hred : r.IsReduced := by rw [hr, RatFn.normalizeR_eq]; exact RatFn.normalize_isReduced rem
  have hrr : rm φ rem = rm φ r := by
    rw [rm_toRatFunc, rm_toRatFunc, hr, RatFn.normalizeR_eq, RatFn.toRatFunc_normalize]
  obtain ⟨P, hP⟩ := h
  rw [hrr, rm_eq] at hP
  have hd0 : pm φ r.den ≠ 0 := (pm_eq_zero_iff φ _).not.mpr r.den_ne_zero
  rw [eq_div_iff (RatFunc.algebraMap_ne_zero hd0), ← map_mul] at hP
  have hnum : P * pm φ r.den = pm φ r.num := RatFunc.algebraMap_injective L hP
  have hco : IsCoprime (pm φ r.num) (pm φ r.den) :=
    (Polynomial.isCoprime_map φ).mpr (Poly.isCoprime_of_gcdMonic_eq_one hred.2)
  have hu : IsUnit (pm φ r.den) := hco.isUnit_of_dvd' ⟨P, by rw [← hnum, mul_comm]⟩ dvd_rfl
  have hdeg : r.den.natDegree = 0 := by
    rw [← natDegree_pm φ]; exact Polynomial.natDegree_eq_zero_of_isUnit hu
  simp only [hdeg, ite_true, Option.isSome_some]

end Risch.Run
