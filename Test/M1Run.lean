import Risch.AlgC.M1.RunM1

/-!
# ADR 0054 M1g-a: `#guard`s on the milestone's run `integrateM1`

On `y² = x³ + 1` (with the base point `(0, 1)`) and `y² = x³ − 1` (no base point):

* the rational part's log (`1/x`); the residue branch with order `N = 1` (`3y/(2x⁴ + 2x)`, log
  coefficient `1/2`) and `N = 3` (`y/(x⁴ + x) = (1/3)·(log((y − 1)/(y + 1)))′`, coefficient
  `1/(m·N) = 1/3`); both parts (`(y − 1)′/(y − 1)`, two logs); M1⁰'s residue-free inputs (no logs,
  and `∫ dx/y` not elementary);
* refusals: irrational residues (`y/(x² − 2)`), and rational residues on a curve with no base
  point (`S1b`'s clause; `3x²y/(2(x³ − 1)(x³ − 2))` on `y² = x³ − 1`).

Not guarded (measured, too slow for the suite): `prinOf = none`, e.g. `y/(x + 1)` on the rank-1 curve
`y² = x³ + 2` answers `notElementary` after 492 s (`p = 101` past `sepBound = 99`, the order of `D̄`
near `#E(𝔽₁₀₁)`). Its branch is required by `integrateM1_integral` in the mutation spec.

The mutation spec `notes/decisions/0054-mutants-M1g.json` targets `Risch/AlgC/M1/RunM1.lean` with
these guards.
-/

namespace Risch.AlgC.M1.TestRun
open CompPoly Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

def q (cs : List ℚ) : PQ := ofList cs
/-- `y² = x³ + 1`. -/
def C3 : Curve := ⟨2, [ofList [-1, 0, 0, -1], 0]⟩
/-- `y² = x³ − 1`: in G5's scope, no `basePt`. -/
def Cm : Curve := ⟨2, [ofList [1, 0, 0, -1], 0]⟩

/-- The log coefficients of an `integral` answer (`none` otherwise). -/
def coeffs? {inp : AlgInput} : AlgResult inp → Option (List ℚ)
  | .integral a => some (a.logs.map (·.1.coeff 0))
  | _ => none
def refused? {inp : AlgInput} : AlgResult inp → Bool
  | .refused .outOfScope => true
  | _ => false

#guard superM1 C3 && superM1 Cm && (basePt C3).isSome && (basePt Cm).isNone
-- the rational part's log
#guard coeffs? (integrateM1 ⟨C3, [q [1]], q [0, 1]⟩) == some [1]
-- the residue branch: N = 1 and N = 3
#guard coeffs? (integrateM1 ⟨C3, [0, q [3]], q [0, 2, 0, 0, 2]⟩) == some [1/2]
#guard coeffs? (integrateM1 ⟨C3, [0, q [1]], q [0, 1, 0, 0, 1]⟩) == some [1/3]
-- both parts
#guard (coeffs? (integrateM1 ⟨C3, [q [3, 0, 0, 3], q [3]], q [0, 2, 0, 0, 2]⟩)).map List.length == some 2
-- M1⁰'s residue-free inputs
#guard coeffs? (integrateM1 ⟨C3, [0, q [0, 0, 3]], q [2, 0, 0, 2]⟩) == some []
#guard match integrateM1 ⟨C3, [0, 1], q [1, 0, 0, 1]⟩ with | .notElementary => true | _ => false
-- M1g-b case (c): `(y − 1)′/(y − 1) + 1/y`: the residue branch finds the log term, and the
-- remainder `1/y` (residue-free) has no elementary integral: `notElementary` through the remainder
#guard match integrateM1 ⟨C3, [q [3, 0, 0, 3], q [3, 2]], q [0, 2, 0, 0, 2]⟩ with
  | .notElementary => true | _ => false
-- refusals
#guard refused? (integrateM1 ⟨C3, [0, q [1]], q [-2, 0, 1]⟩)
#guard refused? (integrateM1 ⟨Cm, [0, q [1]], q [0, 1, 0, 0, -1]⟩)
-- rational residues (±1/2 at the places over x³ = 2: `(1/2)·(log((y − 1)/(y + 1)))′`) on a curve
-- with no base point: in `S₁`, not in `S1b`, refused
#guard resRational ⟨Cm, [0, q [0, 0, 3]], q [4, 0, 0, -6, 0, 0, 2]⟩ &&
  refused? (integrateM1 ⟨Cm, [0, q [0, 0, 3]], q [4, 0, 0, -6, 0, 0, 2]⟩)
#guard match integrateM1 ⟨C3, [q [1]], 0⟩ with | .refused .zeroDenominator => true | _ => false

end Risch.AlgC.M1.TestRun
