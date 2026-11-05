import Risch

/-!
# `OracleCorrect` is necessary (P11a review L-1; rules 9, 9b)

On `ℚ(x)(e^{x²})(e^{−x² + e^{−x²}})` the integrand `f = −2x·ψ` (`ψ = e^b`) is elementary:
`∫ f = e^{x²}·ψ` (checked: `D(φψ) = f`). Its degree-bound question sits at `ℚ(x)` with `α = η`.
- `risch`'s oracle answers `yes 1`, giving the bound 1, and the run answers `int`.
- An oracle that always says `no` (decisive, **not** correct: `noFam_not_correct`) makes the same
  run answer a **wrong** `no`. So `runUWith_no` needs `OracleCorrect`.
- The degenerate witnesses `yes 0 0` and the false `yes 5 1` are rejected by the stages' checks
  (`internalError`). `yes 1 1` happens to be true here (`α = η`).
(Review file `~/scratch/review-p11a/adv/A1.lean`, made permanent.)
-/

namespace Risch.Test.OracleNecessary

open Risch Risch.Exp Risch.Run
open scoped Differential

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp (x ^ 2))
def φ : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x
def b : Lvl 1 := - X ^ 2 + 1 / φ
def T2 : Tower 2 := T1.snoc (.exp b)
def ψ : Lvl 2 := Lvl.t 1
def f : Lvl 2 := - 2 * Lvl.up X * ψ
-- `f` is elementary: `D(φψ) = f`
#guard T2.D (Lvl.up φ * ψ) = f

def summary {n : ℕ} {T : Tower n} : RunResU T → String
  | .int _ _ _ => "int" | .no => "no" | .undecided qs => s!"undecided {qs.length}"
  | .internalError => "internalError" | .notYetImplemented => "notYetImplemented"
def noFam : ElemOracleFam := fun _ _ _ => .no
def undecFam : ElemOracleFam := fun _ _ _ => .undecided
def zeroWit : ElemOracleFam := fun _ _ _ => .yes 0 0
def wrongYes : ElemOracleFam := fun _ _ _ => .yes 1 1
def bigYes : ElemOracleFam := fun _ _ _ => .yes 5 1

#guard summary (runU T2 f) = "int"
-- **the negative control**: a wrong `no` turns an elementary integrand into `no`
#guard summary (runUWith noFam T2 f) = "no"
#guard summary (runUWith undecFam T2 f) = "undecided 1"
#guard summary (runUWith zeroWit T2 f) = "internalError"
#guard summary (runUWith bigYes T2 f) = "internalError"
#guard summary (runUWith wrongYes T2 f) = "int"

/-- `x′ = 1` is not the logarithmic derivative of a radical of `ℚ(x)` (as `Test/P10cTotality.lean`). -/
theorem not_isLogDerivRadical_one :
    letI : Differential (Lvl 0) := ⟨T0.D⟩
    ¬ IsLogDerivRadical (T0.D x) := by
  let _ : Differential (Lvl 0) := ⟨T0.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have hD : ∀ w : Lvl 0, Frac.toRF (T0.D w) = (Frac.toRF w)′ := fun w => by
    have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
        (Frac.toRF w) := Frac.toRF_derivation _ w
    rw [Frac.tpRF_C, map_one] at h1
    refine h1.trans ?_
    rw [← monomialDerivation_apply, monomialDerivation_one]
    rfl
  apply not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) (r := 1) one_ne_zero
  refine ⟨n, Frac.toRF v, hn, fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm)), ?_⟩
  have hx : Frac.toRF (T0.D x) = 1 := by
    rw [hD]; erw [Frac.toRF_X]; exact deriv_X
  have h' : Frac.toRF ((n : Lvl 0) * T0.D x) = Frac.toRF (T0.D v / v) := congrArg Frac.toRF h
  have hmul : ∀ a b : Lvl 0, Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b :=
    fun a b => Frac.toRF_mul a b
  have hdiv : ∀ a b : Lvl 0, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
    fun a b => Frac.toRF_div a b
  have hint : Frac.toRF (n : Lvl 0) = (n : RatFunc ℚ) := Frac.toRF_intCast n
  have e1 : Frac.toRF ((n : Lvl 0) * T0.D x) = (n : RatFunc ℚ) := by
    rw [hmul, hint, hx, mul_one]
  have e2 : Frac.toRF (T0.D v / v) = (Frac.toRF v)′ / Frac.toRF v := by
    rw [hdiv, hD]
  rw [map_one, mul_one]
  exact e1.symm.trans (h'.trans e2)

/-- **The always-`no` oracle is not correct**: at `ℚ(x)` it says `no` to `0 = 0·x′ + D1/1`. -/
theorem noFam_not_correct : ¬ OracleCorrect noFam := by
  intro h
  have := h T0 trivial IsRegularTower.base (T0.D x) 0 not_isLogDerivRadical_one
  exact this ⟨0, 1, one_ne_zero, by simp⟩

end Risch.Test.OracleNecessary
