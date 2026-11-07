import Risch.Structure.Statements
import Risch.P11b.Spec.OracleAll
import Risch.P11b.Spec.RunWAll
import Risch.Run.RischSound
import Risch.Tower.Realization

/-!
# B1 (ADR 0007, signed off 2026-11-07): D1, root extraction up to a rational constant, and R1 (the statement of its completeness)

Ported verbatim from the signed-off draft v3 (`notes/decisions/0007-partB-integration-oracle.md`,
Appendix A; branch `partB-adr`, `94078c4`), stage P1 of the approved proof plan. Proofs marked
"adopted" were written by the ADR 0007 reviews (attribution in each docstring and in the ADR).
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K]

/-- **D1a.** The monic `N`-th root of a monic polynomial, if it is a perfect `N`-th power:
coefficients top-down (the coefficient of `X^(Nd−i)` in `r^N` is `N·r_{d−i}` plus terms in the
higher ones), then **checked** (`r^N = p`). -/
def monicRoot (N : ℕ) (p : Poly K) : Option (Poly K) :=
  if N = 0 then none else
  let D := p.natDegree
  if D % N ≠ 0 then none else
  let d := D / N
  let r := (List.range d).foldl (fun r i =>
      let e := p - r ^ N
      let co := e.coeff (N * d - (i + 1))
      r + C (co / (N : K)) * X ^ (d - (i + 1))) (X ^ d)
  if r ^ N = p then some r else none

end Risch.B1
