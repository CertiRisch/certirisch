import Risch

/-!
# ADR 0060 S6a: `integrateK1`'s body (BodyV2, signed off 2026-12-06) in the library

* `integrateK1_eq_V2`: the run, which computes the residue data once (§11au), equals BodyV2's `integrateK1V2`.
* `∫ x/√(x⁴+1)` on `y² = x⁴ + 1` (ADR 0060 §3.3's guard input) is `integral`. Its residues `±1/2` sit at the places at
  infinity and are rational, so the rational path answers. (Milestone 1's "zero at infinity" fails here; §11at.)
  The R-B path's guards are 1.1.3.4:909 and 912 (`Test/Adr60S6aGuard909.lean`, `…912.lean`).
* The rational path (the `ratTail` route, with the gcd scaling): Rubi 1.2.2.4:282, `∫ (2x + 3x³)·√(x⁴ + 5x² + 3) dx`,
  is `integral`. Its residues are rational and lie at infinity (`±143/16`); before the gcd scaling the run timed out
  here (§11as).
* Negative controls: `∫ 1/√(x⁴+1)` (first kind, Rubi: elliptic F) is `notElementary`, and `∫ √(x⁴+1)` (Rubi:
  special) is `notElementary`.
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3

namespace Adr60S6aRun

example (J : AlgInput) : integrateK1 J = integrateK1V2 J := integrateK1_eq_V2 J

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
def kind {i : AlgInput} : AlgResult2 i → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .refused _ => "refused"
def path (J : AlgInput) : String :=
  if resZero3 (red (normIn J)) then "zero" else if resRational3 (red (normIn J)) then "rat" else "RB"

def T4 : PQ := q [1, 0, 0, 0, 1]
def inpX : AlgInput := ⟨sup 2 T4, [0, q [0, 1]], T4⟩
def inp282 : AlgInput := ⟨sup 2 (q [3, 0, 5, 0, 1]), [0, q [0, 2, 0, 3]], q [1]⟩
def ctlF : AlgInput := ⟨sup 2 T4, [0, q [1]], T4⟩
def ctlS : AlgInput := ⟨sup 2 T4, [0, q [1]], q [1]⟩

#guard path inpX == "rat"
#guard kind (integrateM3 inpX) == "integral"
#guard path inp282 == "rat"
#guard kind (integrateM3 inp282) == "integral"
#guard kind (integrateM3 ctlF) == "notElementary"
#guard kind (integrateM3 ctlS) == "notElementary"

end Adr60S6aRun
