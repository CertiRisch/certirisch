import Risch.AlgC.M1.RunM1

/-!
# ADR 0038 amendment H: genus 6 with a base point, case (c)

`y³ = x⁷ + x + 1` (genus 6, `basePt = (0, 1)`). `(y − 1)′/(y − 1) = T′(T + y + y²)/(3T(T − 1))`
(`T = x⁷ + x + 1`): the residue divisor is the zeros of `y − 1` over `x(x⁶ + 1) = 0` against `∞`,
principal (`Test/Adr38HGenus6.lean`); with `1/y = y²/T` added the run answers `notElementary`
through the remainder (case (c); about 52 s, ADR 0038 amendment H).
-/

namespace Risch.AlgC.M1.TestGenus6b
open CompPoly Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

def q (cs : List ℚ) : PQ := ofList cs
/-- `y³ = x⁷ + x + 1` (genus 6). -/
def C6 : Curve := ⟨3, [ofList [-1, -1, 0, 0, 0, 0, 0, -1], 0, 0]⟩

#guard superM1 C6 && supGenus 3 7 == 6 && basePt C6 == some (0, 1)
#guard match integrateM1 ⟨C6, [q [1, 1, 0, 0, 0, 0, 7, 8, 0, 0, 0, 0, 0, 7], q [1, 0, 0, 0, 0, 0, 7],
  q [1, 3, 0, 0, 0, 0, 7, 3]], q [0, 3, 3, 0, 0, 0, 0, 3, 6, 0, 0, 0, 0, 0, 3]⟩ with
  | .notElementary => true | _ => false

end Risch.AlgC.M1.TestGenus6b
