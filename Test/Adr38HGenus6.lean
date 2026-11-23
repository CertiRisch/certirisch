import Risch.AlgC.M1.RunM1

/-!
# ADR 0038 amendment H: genus 6 with a base point (the residue branch)

`y³ = x⁷ + x + 1` (genus 6, `basePt = (0, 1)`). `(y − 1)′/(y − 1) = T′(T + y + y²)/(3T(T − 1))`
(`T = x⁷ + x + 1`): the residue divisor is the zeros of `y − 1` over `x(x⁶ + 1) = 0` against `∞`,
principal, so `integral` with two logs (about 52 s, ADR 0038 amendment H). The `notElementary`
case (with `1/y` added) is in `Test/Adr38HGenus6b.lean`, split for the 300 s default.
-/

namespace Risch.AlgC.M1.TestGenus6
open CompPoly Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

def q (cs : List ℚ) : PQ := ofList cs
/-- `y³ = x⁷ + x + 1` (genus 6). -/
def C6 : Curve := ⟨3, [ofList [-1, -1, 0, 0, 0, 0, 0, -1], 0, 0]⟩

def logs? {inp : AlgInput} : AlgResult inp → Option ℕ
  | .integral a => some a.logs.length
  | _ => none

#guard superM1 C6 && supGenus 3 7 == 6 && basePt C6 == some (0, 1)
#guard logs? (integrateM1 ⟨C6, [q [1, 1, 0, 0, 0, 0, 7, 8, 0, 0, 0, 0, 0, 7], q [1, 0, 0, 0, 0, 0, 7],
  q [1, 0, 0, 0, 0, 0, 7]], q [0, 3, 3, 0, 0, 0, 0, 3, 6, 0, 0, 0, 0, 0, 3]⟩) == some 2
end Risch.AlgC.M1.TestGenus6
