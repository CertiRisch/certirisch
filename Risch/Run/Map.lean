import Risch.Tower.MapDeriv
import Risch.Monomial.HermiteReduce
import Risch.Monomial.ResultantMap

/-!
# Executable data mapped to the model (ADR 0005 P10b, Appendix H v5 "StageAgreement")

`φ : K →+* L` a ring hom of differential fields; in the run `K = Lvl n`, `L = MO C n`,
`φ = emb C n`.

* `pm φ`: a CompPoly polynomial, mapped (`toPoly`, then `map φ`);
* `rm φ`: a `RatFn`, mapped (`toRatFunc`, then `ratFuncMap φ`);
* **A0** `pm_polyDM`: P4's executable `polyDM` agrees with `𝒟η`.
-/

namespace Risch.Run

open Polynomial
open scoped Differential

variable {K : Type*} [Field K] [DecidableEq K] {L : Type*} [Field L]

set_option linter.unusedSectionVars false

/-- A CompPoly polynomial, mapped. -/
noncomputable def pm (φ : K →+* L) (p : Poly K) : L[X] := (CompPoly.CPolynomial.toPoly p).map φ

/-- A `RatFn`, mapped. -/
noncomputable def rm (φ : K →+* L) (f : RatFn K) : RatFunc L := ratFuncMap φ f.toRatFunc

section Basic

variable (φ : K →+* L)

@[simp] theorem pm_add (p q : Poly K) : pm φ (p + q) = pm φ p + pm φ q := by
  simp [pm, CompPoly.CPolynomial.toPoly_add]
@[simp] theorem pm_mul (p q : Poly K) : pm φ (p * q) = pm φ p * pm φ q := by
  simp [pm, CompPoly.CPolynomial.toPoly_mul]
@[simp] theorem pm_sub (p q : Poly K) : pm φ (p - q) = pm φ p - pm φ q := by
  simp [pm, CompPoly.CPolynomial.toPoly_sub]
@[simp] theorem pm_neg (p : Poly K) : pm φ (-p) = -pm φ p := by
  simp [pm, CompPoly.CPolynomial.toPoly_neg]
@[simp] theorem pm_C (a : K) : pm φ (CompPoly.CPolynomial.C a) = C (φ a) := by
  simp [pm, CompPoly.CPolynomial.C_toPoly]
@[simp] theorem pm_X : pm φ (CompPoly.CPolynomial.X : Poly K) = X := by
  simp [pm, CompPoly.CPolynomial.X_toPoly]
@[simp] theorem pm_pow (p : Poly K) (n : ℕ) : pm φ (p ^ n) = pm φ p ^ n := by
  simp [pm, CompPoly.CPolynomial.toPoly_pow]
@[simp] theorem pm_zero : pm φ (0 : Poly K) = 0 := by simp [pm, CompPoly.CPolynomial.toPoly_zero]
@[simp] theorem pm_one : pm φ (1 : Poly K) = 1 := by simp [pm, CompPoly.CPolynomial.toPoly_one]

theorem coeff_pm (p : Poly K) (i : ℕ) : (pm φ p).coeff i = φ (p.coeff i) := by
  rw [pm, coeff_map, CompPoly.CPolynomial.coeff_toPoly]

theorem natDegree_pm (p : Poly K) : (pm φ p).natDegree = p.natDegree := by
  rw [pm, natDegree_map_eq_of_injective φ.injective, CompPoly.CPolynomial.natDegree_toPoly]

theorem leadingCoeff_pm (p : Poly K) : (pm φ p).leadingCoeff = φ p.leadingCoeff := by
  rw [pm, leadingCoeff_map_of_injective φ.injective, CompPoly.CPolynomial.leadingCoeff_toPoly]

theorem pm_eq_zero_iff (p : Poly K) : pm φ p = 0 ↔ p = 0 := by
  rw [pm, Polynomial.map_eq_zero_iff φ.injective, CompPoly.CPolynomial.toPoly_eq_zero_iff]

theorem pm_injective : Function.Injective (pm φ) := fun p q h => by
  have := (map_injective φ φ.injective) h
  exact CompPoly.CPolynomial.toPoly_injective this

theorem rm_eq (f : RatFn K) :
    rm φ f = algebraMap L[X] (RatFunc L) (pm φ f.num) / algebraMap L[X] (RatFunc L) (pm φ f.den) :=
  ratFuncMap_div φ _ _

end Basic

/-- **A0.** The executable `D` on `K[t]` (P4's `polyDM`) agrees with `𝒟η`. -/
theorem pm_polyDM [Differential K] [Differential L] (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′)
    (η p : Poly K) :
    pm φ (Poly.polyDM η p) = Differential.implicitDeriv (pm φ η) (pm φ p) := by
  rw [pm, Poly.toPoly_polyDM, Risch.implicitDeriv_map φ hD]
  rfl

end Risch.Run
