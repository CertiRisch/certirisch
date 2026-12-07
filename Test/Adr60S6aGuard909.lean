import Risch

/-!
# ADR 0060 S6a: permanent guard on Rubi 1.1.3.4:909 (the lead, 2026-12-06)

Rubi's suite: `{x^6/((1 - x^3)^(2/3)*(1 + x^3)), x, ...AppellF1...}`, special functions. On `y³ = 1 − x³` (the Fermat cubic,
`gcd(3, 3) = 3`), the run's input is `f = x⁶·y/(1 − x⁶)`, and `integrateM3` finds an elementary antiderivative:
`v = −x·y/2` plus one log block over the roots of `μ = [-1/108, 0, 0, 1]` (coefficients from `z⁰`) with `c(z) = z/6`.
It is verified numerically, and FriCAS 1.3.11 agrees. See `notes/findings/2026-12-rubi-pseudo-elliptic.md`.

Its negative control (1.1.3.4:910, `notElementary` on the same curve) is in `Test/Adr60S6aGuardCtl910.lean`: one
evaluation of the run per file keeps each file well under the default limit.
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3

namespace Adr60S6aGuard909

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
def fermat : Curve := sup 3 (q [1, 0, 0, -1])
def inp : AlgInput := ⟨fermat, [0, q [0, 0, 0, 0, 0, 0, 1], 0], q [1, 0, 0, 0, 0, 0, -1]⟩

def kind {i : AlgInput} : AlgResult2 i → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .refused _ => "refused"
/-- The log blocks' `μ` of degree ≥ 2 and their nonzero coefficients. -/
def blocks {i : AlgInput} : AlgResult2 i → List (PQ × List PQ)
  | .integral a => (a.blocks.filter fun b => 2 ≤ b.1.natDegree).map fun b =>
      (b.1, (b.2.map (·.1)).filter (· != 0))
  | _ => []

-- one evaluation of the run (each `#guard` re-evaluates its term)
#guard let r := integrateM3 inp; kind r == "integral" && blocks r == [(q [-1/108, 0, 0, 1], [q [0, 1/6]])]

end Adr60S6aGuard909
