import Risch

/-!
# Regression test: the `Algebra ℤ (RatFunc K)` diamond

Under `open scoped Risch`, Mathlib's generic `Derivation` lemmas must apply
directly to the `Differential (RatFunc K)` instance.  Without the scoped
instance `Risch.ratFuncIntAlgebra` these fail with "synthesized type class
instance is not definitionally equal"; see `notes/mathlib-diamond.md`.
-/

open scoped Differential Risch

section General

variable {K : Type*} [Field K] [Differential K] [Fact (∀ c : K, c′ = 0)]

example (x y : RatFunc K) : (x * y)′ = x * y′ + y * x′ := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]

example (x : RatFunc K) : x⁻¹′ = -(x⁻¹ ^ 2) * x′ := by
  rw [Derivation.leibniz_inv]
  simp only [smul_eq_mul]

/-- A derivation stated the ordinary way now builds a `Differential`. -/
example (D : Derivation ℤ (RatFunc K) (RatFunc K)) : Differential (RatFunc K) := ⟨D⟩

/-- `Risch.differentialAlgebra_ratFunc`: the inclusion `K → K(X)` commutes with
the derivations.  (Stated over a general `K`: over `ℚ`, instance search finds
`DivisionRing.toRatAlgebra` instead of `RatFunc.instAlgebraOfPolynomial ℚ ℚ`;
see `notes/mathlib-diamond.md`.) -/
example (c : K) : (algebraMap K (RatFunc K) c)′ = algebraMap K (RatFunc K) c′ :=
  haveI := Risch.differentialAlgebra_ratFunc (K := K)
  deriv_algebraMap c

end General

section Rat

local instance : Differential ℚ := ⟨0⟩

local instance : Fact (∀ c : ℚ, c′ = 0) := ⟨fun c => Derivation.zero_apply c⟩

/-- `(X⁻¹)′ = -X⁻²`, through `Derivation.leibniz_inv` and `Risch.deriv_X`. -/
example : (RatFunc.X⁻¹ : RatFunc ℚ)′ = -(RatFunc.X⁻¹ ^ 2) := by
  rw [Derivation.leibniz_inv, Risch.deriv_X, smul_eq_mul, mul_one]

/-- `(X²)′ = 2X`, through `Derivation.leibniz_pow`. -/
example : ((RatFunc.X : RatFunc ℚ) ^ 2)′ = 2 * RatFunc.X := by
  rw [Derivation.leibniz_pow, Risch.deriv_X]
  simp

end Rat
