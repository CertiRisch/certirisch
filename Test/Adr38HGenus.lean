import Risch.AlgC.M1.RunM1

/-!
# ADR 0038 amendment H: genus `≥ 5` in scope (G5-D1 without `genus ≤ 4`)

The run `integrateM1` (ADR 0054) on two curves past the old bound, with both answer kinds and a
torsion residue divisor (rule R2, `#guard`):
* `y² = x¹¹ + 1` (genus 5);
* `y³ = x⁷ + 1` (genus 6).

On each: `∫ dx/y` (`notElementary`, residue-free) and `y′` (`integral`, no logs). On the genus-5
curve also `(y − 1)′/(y − 1)` (the residue branch: `div(y − 1) = 11·(0, 1) − 11·∞`, a torsion
residue divisor; `integral` with two logs) and `(y − 1)′/(y − 1) + 1/y` (`notElementary` through the
remainder, case (c)). On `y³ = x⁷ + 1` the residue branch refuses: `basePt` finds no point, so
these inputs are outside `S1b`. Its only candidate is `(0, 1)` (`T(1) = 2`, `T(2) = 129`,
`T(−2) = −127` are not cubes; `T(−1) = 0` is excluded), and `(0, 1)` is a Weierstrass point: the
holomorphic differentials vanish there to orders `{0, 1, 2, 3, 7, 8}`, so the Taylor matrix is
singular (`nonWeier5 = false`; review L-1). Genus 6's torsion cases are in
`Test/Adr38HGenus6.lean` on `y³ = x⁷ + x + 1`. Timings: ADR 0038 amendment H.
-/

namespace Risch.AlgC.M1.TestGenus
open CompPoly Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

def q (cs : List ℚ) : PQ := ofList cs
/-- `y² = x¹¹ + 1` (genus 5). -/
def C5 : Curve := ⟨2, [ofList [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], 0]⟩
/-- `y³ = x⁷ + 1` (genus 6). -/
def C6 : Curve := ⟨3, [ofList [-1, 0, 0, 0, 0, 0, 0, -1], 0, 0]⟩

def logs? {inp : AlgInput} : AlgResult inp → Option ℕ
  | .integral a => some a.logs.length
  | _ => none
def notElem? {inp : AlgInput} : AlgResult inp → Bool
  | .notElementary => true
  | _ => false

-- in scope, with a base point
#guard superM1 C5 && superM1 C6 && supGenus 2 11 == 5 && supGenus 3 7 == 6
#guard (basePt C5).isSome

-- genus 5: `∫ dx/y`; `y′ = 11x¹⁰·y/(2(x¹¹ + 1))`
#guard notElem? (integrateM1 ⟨C5, [0, 1], q [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩)
#guard logs? (integrateM1 ⟨C5, [0, q [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11]],
  q [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]⟩) == some 0

-- genus 5, the residue branch: `(y − 1)′/(y − 1) = 11(x¹¹ + 1 + y)/(2x(x¹¹ + 1))` (torsion: two logs,
-- the rational part's and the log term), and with `1/y` added (`notElementary`, case (c))
#guard logs? (integrateM1 ⟨C5, [q [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], q [11]],
  q [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]⟩) == some 2
#guard notElem? (integrateM1 ⟨C5, [q [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], q [11, 2]],
  q [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]⟩)

-- genus 6 (`y³ = x⁷ + 1`): `∫ dx/y = ∫ y²/(x⁷ + 1)`; `y′ = 7x⁶·y/(3(x⁷ + 1))`; no base point
#guard notElem? (integrateM1 ⟨C6, [0, 0, 1], q [1, 0, 0, 0, 0, 0, 0, 1]⟩)
#guard logs? (integrateM1 ⟨C6, [0, q [0, 0, 0, 0, 0, 0, 7]], q [3, 0, 0, 0, 0, 0, 0, 3]⟩) == some 0
#guard (basePt C6).isNone

end Risch.AlgC.M1.TestGenus
