import Risch

/-!
# P11a provenance definitions: sanity tests (ADR 0005 P11.15)

* `prefix`, `stepAt`: computed on concrete towers (`rfl`), including below the top.
* `IsLogBelowExp`: two towers that are, two that are **not** (a log step above an exp step, at the
  top and below it), and log towers are.
* `askAt` / `PLDQ.Holds`: at `ℚ(x)(eˣ)` (`η = Dx = 1`), `α = −1` **holds** (`m = −1`), and
  `α = 1/2` does **not** (`1/2 − m` is a nonzero constant, never a log-derivative in `ℚ(x)`).
* `PLDQ.lift` keeps the question and its truth (`lift_holds`), checked on a lifted copy.
-/

namespace Risch.Test.Question

open Risch Polynomial
open scoped Differential

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def Texp : Tower 1 := T0.snoc (.exp x)
def Tlog : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((_root_.map_ne_zero _).mpr (Lvl.x_ne_zero 0)))
def Tle : Tower 2 := Tlog.snoc (.exp (Lvl.up x))
def Tee : Tower 2 := Texp.snoc (.exp (Lvl.up (x ^ 2)))

example : Texp.prefix 0 (by omega) = T0 := rfl
example : Tle.prefix 1 (by omega) = Tlog := rfl
example : Texp.stepAt 0 (by omega) = .exp x := rfl
example : Tel.stepAt 0 (by omega) = .exp x := rfl
example : Tle.stepAt 1 (by omega) = .exp (Lvl.up x) := rfl

example : Tle.IsLogBelowExp := trivial
example : Tee.IsLogBelowExp := trivial
example : ¬ Tel.IsLogBelowExp := id
example : ¬ (Tel.snoc (.exp (Lvl.up (Lvl.up x)))).IsLogBelowExp := id
example : Tlog.IsLogBelowExp := Tower.isLogBelowExp_of_isLogTower _ trivial

/-- `D x = 1` at level 0 (through `toRF`). -/
lemma toRF_D (w : Lvl 0) : Frac.toRF (T0.D w) = (Frac.toRF w)′ := by
  have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
      (Frac.toRF w) := Frac.toRF_derivation _ w
  rw [Frac.tpRF_C, map_one] at h1
  refine h1.trans ?_
  rw [← monomialDerivation_apply, monomialDerivation_one]
  rfl

lemma rf_mul (a b : Lvl 0) : Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b := Frac.toRF_mul a b
lemma rf_add (a b : Lvl 0) : Frac.toRF (a + b) = Frac.toRF a + Frac.toRF b := Frac.toRF_add a b
lemma rf_div (a b : Lvl 0) : Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b := Frac.toRF_div a b
lemma rf_one : Frac.toRF (1 : Lvl 0) = 1 := Frac.toRF_one
lemma rf_sub (a b : Lvl 0) : Frac.toRF (a - b) = Frac.toRF a - Frac.toRF b := Frac.toRF_sub a b
lemma rf_int (m : ℤ) : Frac.toRF (m : Lvl 0) = (m : RatFunc ℚ) := Frac.toRF_intCast m
lemma rf_nat (m : ℕ) : Frac.toRF (m : Lvl 0) = (m : RatFunc ℚ) := Frac.toRF_natCast m
lemma rf_two : Frac.toRF (2 : Lvl 0) = 2 := by
  rw [show (2 : Lvl 0) = ((2 : ℕ) : Lvl 0) by norm_num, rf_nat]; norm_num


lemma D_x : T0.D x = 1 := by
  apply Frac.toRF_injective
  rw [toRF_D]; erw [Frac.toRF_X, Frac.toRF_one]; exact deriv_X

/-- **Positive:** `α = −1` holds at `ℚ(x)(eˣ)` (`−1 = (−1)·1 + D1/1`). -/
theorem holds_neg_one : (askAt T0 x (-1) .degreeBound 0).Holds := by
  rw [askAt_holds]
  exact ⟨-1, 1, one_ne_zero, by rw [D_x, Derivation.map_one_eq_zero]; simp⟩

/-- **Negative:** `α = 1/2` does not hold: `1/2 − m` is a nonzero constant, and a nonzero
polynomial is never a logarithmic derivative in `ℚ(x)`. -/
theorem not_holds_half : ¬ (askAt T0 x (1 / 2) .degreeBound 0).Holds := by
  rw [askAt_holds]
  let _ : Differential (Lvl 0) := ⟨T0.D⟩
  rintro ⟨m, z, hz, he⟩
  have hne : C ((1 : ℚ) / 2 - m) ≠ 0 := by
    rw [Ne, C_eq_zero]; intro h
    have h1 : (2 : ℚ) * m = 1 := by linarith
    have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast h1
    omega
  apply logDeriv_ne_algebraMap_polynomial (Frac.toRF z) hne
  have h1 : T0.D z / z = 1 / 2 - (m : Lvl 0) := by
    have he' : (1 / 2 : Lvl 0) = (m : Lvl 0) * T0.D x + T0.D z / z := he
    rw [D_x] at he'; rw [he']; ring
  have h2 := congrArg Frac.toRF h1
  rw [rf_div, toRF_D] at h2
  rw [rf_sub, rf_div, rf_one, rf_two, rf_int] at h2
  rw [Differential.logDeriv, h2, RatFunc.algebraMap_C, map_sub]
  simp

/-- **`lift` keeps the question and its truth** (on `Tee`, one exp step higher). -/
theorem lift_keeps : ((askAt T0 x (-1) .degreeBound 0).lift (.exp (Lvl.up (x ^ 2)))).Holds :=
  (PLDQ.lift_holds _ _).mpr holds_neg_one

theorem lift_keeps_neg : ¬ ((askAt T0 x (1 / 2) .degreeBound 0).lift (.exp (Lvl.up (x ^ 2)))).Holds :=
  fun h => not_holds_half ((PLDQ.lift_holds _ _).mp h)

end Risch.Test.Question
