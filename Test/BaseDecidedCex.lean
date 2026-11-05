import Risch
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Real.Irrational

/-!
# Counterexample: `expLogDerivCore_base_decided` as signed off (P11 draft v5) is false

The statement: for `η α : Lvl 0` with `¬ IsLogDerivRadical η`, `expLogDerivCore Tower.base η α ≠
.undecided`. Here `η = 1/(x² − 2)` is not a radical's logarithmic derivative (`η_not_radical`:
its residues `±1/(2√2)` are irrational; formally the valuation at `p = x² − 2`), yet the oracle
answers `undecided` at `α = 1/x`: Lemma 7.3.1's "failed" exit (`candG`: both polynomial parts are
zero and `lcm(den α, den η) = x·(x² − 2)` is squarefree, so `m` is not forced). (Found with
`elemForm0` at `α = 1`; the rewritten base, `candG` with exact polynomial parts, decides that
input: the polynomial part `1` gives a correct `no`.)

Every caller has `η = Db` (an exp step's `Dθ/θ`), where that exit cannot occur. The revision
(standing authorization; ADR 0005 "P11a status 4") adds `∃ b, η = Tower.base.D b`.
-/

open Risch Risch.Exp Polynomial WithZero
open scoped Differential Risch

namespace Risch.Test.BaseDecidedCex
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

def x : Lvl 0 := Lvl.x 0
def η : Lvl 0 := 1 / (x ^ 2 - 2)

noncomputable def rf (a : Lvl 0) : RatFunc ℚ := Frac.toRF a
lemma rf_injective : Function.Injective rf := Frac.toRF_injective
lemma rf_D (w : Lvl 0) :
    rf (Tower.base.D w) = monomialDerivation (algebraMap ℚ[X] (RatFunc ℚ) 1) (rf w) := by
  have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
      (Frac.toRF w) := Frac.toRF_derivation _ w
  rw [Frac.tpRF_C, map_one] at h1
  rw [map_one]
  exact h1.trans (monomialDerivation_apply _ _).symm

/-- `X² − 2` is irreducible over `ℚ`. -/
lemma irr : Irreducible (X ^ 2 - C 2 : ℚ[X]) := by
  have hdeg : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := by
    rw [natDegree_sub_C, natDegree_X_pow]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [hdeg]; decide
  · intro q hq
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
    have h := irrational_sqrt_two
    apply h.ne_rat |q|
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
    congr 1
    exact_mod_cast hq.symm

/-- **The counterexample's key fact:** `1/(X² − 2)` is not a radical's logarithmic derivative in
`ℚ(X)` (`D = d/dX`). Its residues `±1/(2√2)` are irrational; formally, `ν_p` at `p = X² − 2`. -/
theorem not_radical_rf (n : ℤ) (hn : n ≠ 0) (v : RatFunc ℚ) (hv : v ≠ 0) :
    (n : RatFunc ℚ) * (1 / algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - C 2)) ≠
      monomialDerivation (algebraMap ℚ[X] (RatFunc ℚ) 1) v / v := by
  intro h
  set p : ℚ[X] := X ^ 2 - C 2
  have hp := irr
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hp hv
  have h1 := valuation_logDeriv_sub_le_one hp 1 hv he
  rw [← h] at h1
  have hw : ¬ p ∣ 1 := fun h => hp.not_isUnit (isUnit_of_dvd_one h)
  have key := (valuation_sub_logDeriv_le_one_iff hp 1 (C (n : ℚ)) (p * 1) 1 rfl hw (e : ℚ)).mp
    (by
      convert h1 using 3
      · rw [map_intCast, mul_one]; simp [div_eq_mul_inv]
      · rw [map_intCast])
  have h1 := key
  have hD : Differential.implicitDeriv (1 : ℚ[X]) (p * 1) = 2 * X := by
    rw [Risch.Rde.implicitDeriv_of_isDdt ⟨rfl, fun c => (Risch.instFactRatDerivZero).out c⟩, mul_one]
    simp [p]; ring
  rw [hD] at h1
  have hne : C (n : ℚ) - C (e : ℚ) * (2 * X) ≠ 0 := by
    intro h0
    have := congrArg (fun q => q.coeff 0) h0
    simp at this
    exact hn this
  have hle := natDegree_le_of_dvd h1 hne
  have hdeg : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := by rw [natDegree_sub_C, natDegree_X_pow]
  have hdeg2 : (C (n : ℚ) - C (e : ℚ) * (2 * X)).natDegree ≤ 1 := by
    refine (natDegree_sub_le_of_le (m := 0) (n := 1) (by simp) ?_).trans (by simp)
    calc (C (e : ℚ) * (2 * X)).natDegree ≤ 0 + 1 := natDegree_mul_le_of_le (natDegree_C _).le
            (natDegree_mul_le_of_le (by simp) natDegree_X_le)
        _ = 1 := by norm_num
  omega
lemma rf_x : rf x = RatFunc.X := Frac.toRF_X
lemma rf_mul (a b : Lvl 0) : rf (a * b) = rf a * rf b := Frac.toRF_mul a b
lemma rf_div (a b : Lvl 0) : rf (a / b) = rf a / rf b := Frac.toRF_div a b
lemma rf_one : rf (1 : Lvl 0) = 1 := Frac.toRF_one
lemma rf_zero : rf (0 : Lvl 0) = 0 := Frac.toRF_zero
lemma rf_sub (a b : Lvl 0) : rf (a - b) = rf a - rf b := Frac.toRF_sub a b
lemma rf_int (m : ℤ) : rf (m : Lvl 0) = (m : RatFunc ℚ) := Frac.toRF_intCast m
lemma rf_nat (m : ℕ) : rf (m : Lvl 0) = (m : RatFunc ℚ) := Frac.toRF_natCast m
lemma rf_pow (a : Lvl 0) (n : ℕ) : rf (a ^ n) = rf a ^ n := Frac.toRF_npow a n

lemma rf_η : rf η = 1 / algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - C 2) := by
  have h2 : (2 : Lvl 0) = ((2 : ℕ) : Lvl 0) := by norm_num
  rw [η, rf_div, rf_one, rf_sub, rf_pow, rf_x, h2, rf_nat]
  simp [RatFunc.algebraMap_X, map_sub, map_pow]

/-- **`η = 1/(x² − 2)` is regular** (`¬ IsLogDerivRadical η`), the hypothesis of the signed-off
`expLogDerivCore_base_decided`. -/
theorem η_not_radical : ¬ IsLogDerivRadical η := by
  rintro ⟨n, v, hn, hv, h⟩
  have hv' : rf v ≠ 0 := fun h0 => hv (rf_injective (h0.trans rf_zero.symm))
  apply not_radical_rf n hn (rf v) hv'
  have h2 := congrArg rf h
  rw [rf_mul, rf_int, rf_η] at h2
  rw [h2, Differential.logDeriv, rf_div]
  congr 1
  exact rf_D v

/-- But the oracle answers `undecided` at `α = 1/x`, so `expLogDerivCore_base_decided` is false as
stated. -/
def isUndec : ExpLogDerivAns (Lvl 0) → Bool | .undecided => true | _ => false
#guard isUndec (expLogDerivCore Tower.base η (1 / x))

#print axioms η_not_radical
end Risch.Test.BaseDecidedCex
