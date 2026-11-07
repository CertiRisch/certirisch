import Risch.B1.Integrate

/-!
# B1 (ADR 0007, signed off 2026-11-07): D3a, the ℚ-system, its stage lemmas, and S2

Ported verbatim from the signed-off draft v3 (`notes/decisions/0007-partB-integration-oracle.md`,
Appendix A; branch `partB-adr`, `94078c4`), stage P1 of the approved proof plan. Proofs marked
"adopted" were written by the ADR 0007 reviews (attribution in each docstring and in the ADR).
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

/-- `Π ℓᵢ^{eᵢ}`. -/
def logProd {n : ℕ} (ls : List (ℤ × Lvl n)) : Lvl n := (ls.map fun p => p.2 ^ p.1).prod

/-- The common denominator of a list of rationals. -/
def denList (qs : List ℚ) : ℕ := qs.foldr (fun q acc => Nat.lcm q.den acc) 1

/-- `Σ qᵢ·Dℓᵢ/ℓᵢ` over a list of rational logs. -/
def sumLogs {n : ℕ} (T : Tower n) (ls : List (ℚ × Lvl n)) : Lvl n :=
  (ls.map fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum

end Risch.B1
