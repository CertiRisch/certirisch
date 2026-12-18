import Risch.GC.C6a.FlattenComplete
import Mathlib.NumberTheory.Real.Irrational

/-!
# ADR 0065 C6a-1: probes for `flattenNF` (§26.7, §26.8; signed off with the draft, `Draft.lean` `64b5cfcf…`,
probes v2 `8db5be61…`, §26.9)

Probes 1–5 and 11 of the signed-off probe file, run against the built `Risch.GC.C6a` (not the draft): the producer's
witness passes for `z − i` and `z² − 2` over `ℚ(i)` and for `z² − 3` over `ℚ(√2)` (where `M = x⁴ − 10x² + 1` is
reducible mod every prime, so `checkIrrZ`'s recombination is exercised); negative controls: the reducible
`z² + 1` over `ℚ(i)`, and the forgeries of probe 4 (rule 9b). Probe 5 shows why there is no degree claim.
-/

open CompPoly Polynomial Risch Risch.GC Risch.NumField Risch.GC.C6a

namespace C6a1Probes

def Pi : CompPoly.Extension.ExtensionParams ℚ := ⟨2, le_rfl, #v[1, 0], 0⟩
lemma poly_Pi : Pi.poly = X ^ 2 - Polynomial.C (-1) := by
  simp only [CompPoly.Extension.ExtensionParams.poly, CompPoly.Extension.ExtensionParams.lowerCoeff, Pi]
  erw [Fin.sum_univ_two]
  simp
instance factPi : Fact (Irreducible Pi.poly) := ⟨by
  rw [poly_Pi]
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  have : (0 : ℚ) ≤ b ^ 2 := sq_nonneg b
  rw [hb] at this; norm_num at this⟩
abbrev Ki := NF Pi
def i : Ki := NF.gen
def z : Poly Ki := CPolynomial.X
def cK (c : Ki) : Poly Ki := CPolynomial.C c

-- C6a-1 (1): `q` linear, `z − i`: the producer's witness passes, `M` of degree 2 (`NF M ≅ ℚ(i)`).
#guard checkFlat (z - cK i) (flattenNF (z - cK i))
#guard (flattenNF (z - cK i)).M.natDegree == 2
-- (2): `z² − 2`, irreducible over ℚ(i): passes, `M` of degree 4 (`ℚ(i, √2)`).
#guard checkFlat (z ^ 2 - cK 2) (flattenNF (z ^ 2 - cK 2))
#guard (flattenNF (z ^ 2 - cK 2)).M.natDegree == 4
-- (3): `z² + 1 = (z − i)(z + i)`, reducible over ℚ(i): the producer's witness fails (its norm is reducible).
#guard !checkFlat (z ^ 2 + 1) (flattenNF (z ^ 2 + 1))
-- (4) forgeries: β moved off a root of `P`; α moved off a root of `q`; `M` not monic; `M` reducible; `deg M = 1`.
#guard !checkFlat (z ^ 2 - cK 2) { flattenNF (z ^ 2 - cK 2) with β := 0 }
#guard !checkFlat (z ^ 2 - cK 2) { flattenNF (z ^ 2 - cK 2) with α := 0 }
#guard !checkFlat (z ^ 2 - cK 2) { flattenNF (z ^ 2 - cK 2) with M := CPolynomial.C 2 * (flattenNF (z ^ 2 - cK 2)).M }
#guard !checkFlat (z - cK i) ⟨(CPolynomial.X ^ 2 + 1) * (CPolynomial.X ^ 2 - 2), CPolynomial.X, CPolynomial.X⟩
#guard !checkFlat (z - 1) ⟨CPolynomial.X - 1, 0, 1⟩
-- (5) no degree claim: for the reducible `z² + 1`, the witness `M = X² + 1`, `β = α = X` passes. That is sound
-- (`ℚ(i)` has the root `i`), and is why `checkFlat_sound` claims a root, not `[NF M : NF P] = deg q`.
#guard checkFlat (z ^ 2 + 1) ⟨CPolynomial.X ^ 2 + 1, CPolynomial.X, CPolynomial.X⟩

-- (11) the lead's case: `ℚ(√2)(√3)`. `M = x⁴ − 10x² + 1` is irreducible over ℚ but reducible mod every prime, so a
-- sufficient-only test (irreducible mod some `p`) would fail here; `checkIrrZ` (Hensel + full Zassenhaus
-- recombination, complete by `zcertOf_complete`) passes.
def P2 : CompPoly.Extension.ExtensionParams ℚ := ⟨2, le_rfl, #v[-2, 0], 0⟩
lemma poly_P2 : P2.poly = X ^ 2 - Polynomial.C 2 := by
  simp only [CompPoly.Extension.ExtensionParams.poly, CompPoly.Extension.ExtensionParams.lowerCoeff, P2]
  erw [Fin.sum_univ_two]
  simp; ring
instance factP2 : Fact (Irreducible P2.poly) := ⟨by
  rw [poly_P2]
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  have hR : ((b : ℝ)) ^ 2 = 2 := by exact_mod_cast hb
  exact irrational_sqrt_two ⟨|b|, by rw [← hR, Real.sqrt_sq_eq_abs]; push_cast; rfl⟩⟩
def z2 : Poly (NF P2) := CPolynomial.X
def q3 : Poly (NF P2) := z2 ^ 2 - CPolynomial.C 3
#guard checkFlat q3 (flattenNF q3)
#guard (flattenNF q3).M.natDegree == 4
#guard (flattenNF q3).M == CPolynomial.X ^ 4 - CPolynomial.C 10 * CPolynomial.X ^ 2 + 1
#guard checkIrrZ (CPolynomial.X ^ 4 - CPolynomial.C 10 * CPolynomial.X ^ 2 + 1 : PQ)
  (Risch.AlgC.zcertOf (CPolynomial.X ^ 4 - CPolynomial.C 10 * CPolynomial.X ^ 2 + 1))
-- the certificate's prime gives at least two lifted factors (the polynomial splits mod `p`), so irreducibility
-- is shown by recombination, not by a mod-p test.
#guard 2 ≤ (Risch.AlgC.zcertOf (CPolynomial.X ^ 4 - CPolynomial.C 10 * CPolynomial.X ^ 2 + 1 : PQ)).lifts.length

end C6a1Probes
