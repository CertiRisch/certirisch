import Risch.AlgC.M2.Run

/-!
# ADR 0058 part A S3: `#guard`s on part A's run `integrateA` (R2, confirmation L-A1)

`integrateA` is computable (`x0A` and `primeRunA` through `Nat.find`), and answers on the corpus's two
curves with no rational base point, `y² = x³ − 1` and `y² = −x³ − 1`, which milestone 1 refuses
(`Test/M1Run.lean`):
* `3x²y/(2(x³ − 1)(x³ − 2))` on `y² = x³ − 1` and `3x²y/(2(x³ + 1)(x³ + 2))` on `y² = −x³ − 1` (rational
  residues `±1/2`, through route (a)): `integral`, one log;
* `1/y` on `y² = x³ − 1`: `notElementary`;
* `y/(x − x⁴)` on `y² = x³ − 1`: residues not rational, refused (`outOfScope`: part B's domain).
Where `basePt` finds a point the run is milestone 1's (`integrateA_eq`); one guard checks it on `y² = x³ + 1`.
-/

namespace Risch.AlgC.M2.TestRunA
open CompPoly Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2

def q (cs : List ℚ) : PQ := ofList cs
/-- `y² = x³ − 1`. -/
def Cm : Curve := ⟨2, [ofList [1, 0, 0, -1], 0]⟩
/-- `y² = −x³ − 1`. -/
def Cn : Curve := ⟨2, [ofList [1, 0, 0, 1], 0]⟩
/-- `y² = x³ + 1` (base point `(0, 1)`). -/
def C3 : Curve := ⟨2, [ofList [-1, 0, 0, -1], 0]⟩

def logs? {inp : AlgInput} : AlgResult inp → Option ℕ
  | .integral a => some a.logs.length
  | _ => none
def notElem? {inp : AlgInput} : AlgResult inp → Bool
  | .notElementary => true
  | _ => false
def refused? {inp : AlgInput} : AlgResult inp → Bool
  | .refused .outOfScope => true
  | _ => false

#guard superM1 Cm && superM1 Cn && (basePt Cm).isNone && (basePt Cn).isNone
-- route (a): rational residues on the curves without a rational base point
#guard logs? (integrateA ⟨Cm, [0, q [0, 0, 3]], q [4, 0, 0, -6, 0, 0, 2]⟩) == some 1
#guard logs? (integrateA ⟨Cn, [0, q [0, 0, 3]], q [4, 0, 0, 6, 0, 0, 2]⟩) == some 1
-- milestone 1 refused the first
#guard refused? (integrateM1 ⟨Cm, [0, q [0, 0, 3]], q [4, 0, 0, -6, 0, 0, 2]⟩)
-- notElementary and the refusal
#guard notElem? (integrateA ⟨Cm, [0, 1], q [1, 0, 0, -1]⟩)
#guard refused? (integrateA ⟨Cm, [0, q [1]], q [0, 1, 0, 0, -1]⟩)
-- with a base point: milestone 1's answer
#guard logs? (integrateA ⟨C3, [0, q [3]], q [0, 2, 0, 0, 2]⟩) == logs? (integrateM1 ⟨C3, [0, q [3]], q [0, 2, 0, 0, 2]⟩)

end Risch.AlgC.M2.TestRunA
