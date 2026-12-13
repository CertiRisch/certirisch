import Risch.GC.K.TraceIntegral

/-! ADR 0065 C1 (D-C1-3 (ii)): `isIntegral_trace_of_free` applies where Mathlib's `Algebra.isIntegral_trace`
does not, on a finite algebra that is not a field (`ℚ × ℚ` over `ℚ`, which has zero divisors). -/

open Polynomial

/-- `(1, 2)` is integral over `ℤ`: a root of `(X − 1)(X − 2)`. -/
lemma int12 : IsIntegral ℤ ((1, 2) : ℚ × ℚ) :=
  ⟨(X - C 1) * (X - C 2), (monic_X_sub_C 1).mul (monic_X_sub_C 2), by
    simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
    ext <;> simp⟩

example : IsIntegral ℤ (Algebra.trace ℚ (ℚ × ℚ) (1, 2)) := isIntegral_trace_of_free int12

-- the zero divisor `(1, 0)` is in the algebra: it is not a field
example : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := by ext <;> simp

#print axioms isIntegral_trace_of_free
#print axioms trace_mem_range_of_free
