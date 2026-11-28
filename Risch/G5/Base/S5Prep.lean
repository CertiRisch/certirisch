import Risch.G5.Base.PolySmall

/-! Moved verbatim from `Risch.G5.S5Prep` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

lemma le_exp_neg_one {a : WithZero (Multiplicative ℤ)} (h : a < 1) : a ≤ WithZero.exp (-1) := by
  by_cases ha : a = 0
  · rw [ha]; exact zero_le
  · rw [← WithZero.exp_log ha, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    omega

section
variable (C : Curve) [Fact (Irreducible C.toPolyK)]

end

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

end Padic

end Risch.G5
