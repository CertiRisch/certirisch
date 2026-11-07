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

/-- **D1b.** An `N`-th root of `c·u` for a constant `c` (found by `base` on the leading
coefficient): `u = lc·p/q`, `p`, `q` monic (reduced form, monic denominator). -/
def rootFrac (N : ℕ) (base : K → Option K) (u : Frac K) : Option (Frac K) :=
  let num := u.1.num
  let den := u.1.den
  if num = 0 then none else
  let lc := num.leadingCoeff
  match monicRoot N den, monicRoot N (C lc⁻¹ * num), base lc with
  | some rd, some rn, some s => some (Frac.cst s * ofP rn / ofP rd)
  | _, _, _ => none

/-- **D1.** Root extraction up to a rational constant in `Lvl k`: some `z` with `z^N = c·u`,
`c ∈ ℚ*`, or `none`. At level 0 the leading coefficient is in `ℚ` and is absorbed by `c`. -/
def nthRootC : (k : ℕ) → ℕ → Lvl k → Option (Lvl k)
  | 0, N, u => (rootFrac N (fun _ => some 1) (ofL0 u)).map toL0
  | k + 1, N, u => (rootFrac N (nthRootC k N) (ofL u)).map toL

/-- **R1. Root extraction is complete** (statement for sign-off; its proof is the gate for R2). -/
def NthRootComplete : Prop :=
  ∀ (k N : ℕ) (u : Lvl k), 0 < N → u ≠ 0 →
    (∃ (z : Lvl k) (c : ℚ), c ≠ 0 ∧ z ^ N = (c : Lvl k) * u) →
    ∃ z, nthRootC k N u = some z ∧ ∃ c : ℚ, c ≠ 0 ∧ z ^ N = (c : Lvl k) * u

end Risch.B1
