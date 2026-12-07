import Risch

/-!
# ADR 0060 S6b: the R-B path's `notPrin` exit

Rubi 1.2.2.3:642, `y/(5x² + 7)²` on `y² = (x² + 1)(x² + 2)` (genus 1, `gcd(n, d) = 2`: K1, not `superM1`). The joined
factor list is a quadratic and a linear factor; the quadratic's coordinate has no `prinOfK3` certificate at its order
(`notPrin`), so the R-B path answers `notElementary` (sound by `rb_notPrin_base3`/`rb_notPrin_A3`). This guards the
exit itself: the S6b mutation run's N5 (`notPrin` refuses) survived every other test.
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3

namespace Adr60S6bGuardNotPrin

def q (cs : List ℚ) : PQ := ofList cs
def inp642 : AlgInput := ⟨⟨2, [q [-2, 0, -3, 0, -1], 0]⟩, [0, q [1]], q [49, 0, 70, 0, 25]⟩

def kind {i : AlgInput} : AlgResult2 i → String
  | .integral _ => "integral" | .notElementary => "notElementary" | .refused _ => "refused"
def outKind : RBOut → String
  | .ok .. => "ok" | .notPrin => "notPrin" | .noOrder => "noOrder"

def outs (inp : AlgInput) : List String :=
  let J := red (normIn inp)
  if h : kumSqf J.C = true then
    match hf : superF J.C with
    | none => []
    | some f => ((List.range (resFactors3 J).length).map (rbAt3 J h f hf)).map outKind
  else []

#guard (upZero3 (red (normIn inp642)), upRational3 (red (normIn inp642))) == (false, false)
#guard outs inp642 == ["notPrin", "ok"]
#guard kind (integrateM3 inp642) == "notElementary"

end Adr60S6bGuardNotPrin
