import Risch.AlgC.M2.RB.SupportNKDefs

/-!
# ADR 0058 part B, stage B3: sanity tests for the bodies new at B3

`supportNK`'s descent (M2-D25, for sign-off with the stage): `minPolyQ` finds the monic ℚ-polynomial
of least degree that a factor over `Kᵢ = ℚ(√2)` divides, and `descendC` undoes the base change of a ℚ
curve; `precNK` is milestone 1's `precN`. Each value has a negative control (a wrong answer the `#guard`
rejects). The residue chain's run-level checks on corpus entry 1.1.3.4:423 (`resDivNF`, `supportNK` at
precisions 2 and 5) are interpreted runs of 100 s to 30 min, recorded in the build note
(`notes/2026-11-30-adr58b-b3-build.md`), not here.
-/

open Polynomial CompPoly Risch Risch.GC Risch.NumField Risch.AlgC.M2

namespace Adr58BB3Tests

/-- `ℚ(√2) = ℚ[z]/(z² − 2)`. -/
def P₂ : CompPoly.Extension.ExtensionParams ℚ := ⟨2, le_rfl, #v[-2, 0], 0⟩

lemma poly_P₂ : P₂.poly = X ^ 2 - Polynomial.C 2 := by
  simp only [CompPoly.Extension.ExtensionParams.poly, CompPoly.Extension.ExtensionParams.lowerCoeff, P₂]
  erw [Fin.sum_univ_two]
  simp
  ring

instance factP₂ : Fact (Irreducible P₂.poly) :=
  ⟨by rw [poly_P₂]; exact X_pow_sub_C_irreducible_of_prime Nat.prime_two Risch.AlgC.M2.rat_sq_ne_two⟩

/-- `x − √2`, `x − (1 + √2)`, `x − 3` over `ℚ(√2)`. -/
def πa : Poly (NF P₂) := CPolynomial.X - CPolynomial.C NF.gen
def πb : Poly (NF P₂) := CPolynomial.X - CPolynomial.C (NF.gen + 1)
def πc : Poly (NF P₂) := CPolynomial.X - CPolynomial.C 3

-- the ℚ-polynomial under each: `x² − 2`, `x² − 2x − 1`, `x − 3`
#guard minPolyQ P₂ πa == pX ^ 2 - pC 2
#guard minPolyQ P₂ πb == pX ^ 2 - pC 2 * pX - pC 1
#guard minPolyQ P₂ πc == pX - pC 3
-- negative controls: a multiple of higher degree, a non-multiple
#guard !(minPolyQ P₂ πa == (pX ^ 2 - pC 2) * (pX - pC 1))
#guard !(minPolyQ P₂ πa == pX - pC 2)
#guard !(minPolyQ P₂ πb == pX ^ 2 - pC 2)

/-- `y³ = x² + 1` (as `Curve`: `n = 3`, `low = [x² + 1, 0, 0]`). -/
def C₀ : Curve := ⟨3, [pX ^ 2 + pC 1, 0, 0]⟩

-- `descendC` undoes the base change (`descendC_bc`), on a concrete curve
#guard (descendC P₂ (C₀.baseChange (NF P₂))).n == 3
#guard (descendC P₂ (C₀.baseChange (NF P₂))).low == C₀.low
-- negative control: a curve over `ℚ(√2)` that is no base change loses its irrational part
#guard !((descendC P₂ ⟨3, [CPolynomial.X ^ 2 + CPolynomial.C NF.gen, 0, 0]⟩).low == C₀.low)

-- `precNK` is milestone 1's `precN`: `(n + 1)·(max |d| + 2)`
#guard precNK 3 ⟨[[1, -4], [2]], []⟩ == 4 * 6
#guard !(precNK 3 ⟨[[1, -4], [2]], []⟩ == 4 * 5)

end Adr58BB3Tests
