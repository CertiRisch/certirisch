import Risch.AlgC.M3.FibreInf3Proof

/-!
# ADR 0060 stage S2: guards on the fibre at infinity of K1 (M3-D12, M3-S10) and `biInf` (M1-S4c)

Positive: `fibreInfOf3` passes `checkFibre` against `biInf` on K1 curves with `g = gcd(n, d)` places
over ℚ̄ (`Σ deg μ = g`), each of index `e = n/g`: `e = 1` (`y⁴ = x⁸ + 1`), `e = 2` with a place of
degree 2 (`y⁶ = x⁹ + x³ + 1`), a single place of degree 2 (`y² = 2x⁴ + 3x + 1`), and a `superM1`
curve (one place). `checkC01 C.atInf (biInf C) (mcInf C)` on K1 (`checkC01_mcInf3`).

Negative controls (rules 9, 9b): milestone 1's `fibreInfOf` (one place) is rejected where `g > 1`;
forged fibres, each built from the honest one to pass as much as possible, are rejected: a place
dropped (`Σ e·deg μ < n`), a place duplicated, a wrong residue value `B` (not a root of `Yᵍ − ℓ`),
the zero scale `c = 0`, the index `e` read as `n` (milestone 1's total ramification), the separators
swapped, and the uniformizer replaced by `1`.
-/

namespace Risch.AlgC.M3.T60S2

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Risch.AlgC.M3

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

/-- y² = x⁴ + 1 (2 rational places), y² = 2x⁴ + 3x + 1 (one place of degree 2), y⁴ = x² + 1 (e = 2),
y³ = x³ + x + 1 (places of degree 1 and 2), y⁴ = x⁸ + 1 (e = 1: degrees 1, 1, 2),
y⁶ = x⁹ + x³ + 1 (e = 2: degrees 1, 2), y² = x³ + 1 (superM1: one place). -/
def Cs : List Curve := [sup 2 (q [1, 0, 0, 0, 1]), sup 2 (q [1, 3, 0, 0, 2]), sup 4 (q [1, 0, 1]),
  sup 3 (q [1, 1, 0, 1]), sup 4 (q [1, 0, 0, 0, 0, 0, 0, 0, 1]), sup 6 (q [1, 0, 0, 1, 0, 0, 0, 0, 0, 1]),
  sup 2 (q [1, 0, 0, 1])]

#guard Cs.all kumSqf

/-! ## M3-S10 and the shape §3.2 predicts -/
#guard Cs.all fun C => checkFibre C.atInf (biInf C) (fibreInfOf3 C)
-- `Σ deg μ = g` (the places over ℚ̄) and every index is `e = n/g`
#guard Cs.all fun C =>
  let D := infData3 C
  ((fibreInfOf3 C).places.map (·.μ.natDegree)).sum == D.g && (fibreInfOf3 C).places.all (·.e == D.e) &&
    D.e * D.g == C.n
#guard Cs.map (fun C => (infData3 C).g) == [2, 2, 2, 3, 4, 3, 1]
#guard Cs.map (fun C => ((fibreInfOf3 C).places.map (·.μ.natDegree))) == [[1, 1], [2], [1, 1], [1, 2], [1, 1, 2], [1, 2], [1]]

/-! ## M1-S4c at infinity on K1 (`checkC01_mcInf3`) -/
#guard Cs.all fun C => checkC01 C.atInf (biInf C) (mcInf C)

/-! ## Negative controls -/
-- milestone 1's producer lists one place: rejected wherever g > 1
#guard (Cs.filter fun C => (infData3 C).g > 1).all fun C => !checkFibre C.atInf (biInf C) (fibreInfOf C)

def C0 : Curve := sup 2 (q [1, 0, 0, 0, 1])   -- two rational places, w ∓ 1·t² …
def F0 : FibreW := fibreInfOf3 C0
#guard checkFibre C0.atInf (biInf C0) F0
-- a place dropped
#guard !checkFibre C0.atInf (biInf C0) ⟨F0.π, F0.places.take 1, []⟩
-- a place duplicated (Σ e·deg μ = 3 > n, and its separator against itself)
#guard !checkFibre C0.atInf (biInf C0) ⟨F0.π, F0.places ++ F0.places.take 1, F0.sep ++ F0.sep ++ F0.sep⟩
-- the two places' witnesses with the same residue value `B = 1` (the second is then a copy of the first: its separator fails)
#guard !checkFibre C0.atInf (biInf C0) ⟨F0.π, [infW3 (infData3 C0) (infN3 (infData3 C0)) pX (pC 1) [], infW3 (infData3 C0) (infN3 (infData3 C0)) pX (pC 1) []], F0.sep⟩
-- a wrong residue value `B = 2` (not a root of Y² − 1)
#guard !checkPlace C0.atInf (biInf C0) pX (infW3 (infData3 C0) (infN3 (infData3 C0)) pX (pC 2) [])
#guard checkPlace C0.atInf (biInf C0) pX (infW3 (infData3 C0) (infN3 (infData3 C0)) pX (pC 1) [])        -- honest control
#guard checkPlace C0.atInf (biInf C0) pX (infW3 (infData3 C0) (infN3 (infData3 C0)) pX (pC (-1)) [])     -- honest control
-- the zero scale `c = 0` (x(s) = 0)
#guard !checkPlace C0.atInf (biInf C0) pX { infW3 (infData3 C0) (infN3 (infData3 C0)) pX (pC 1) [] with c := 0 }
-- the index read as `n` (milestone 1's totally ramified place) with the honest series
#guard !checkFibre C0.atInf (biInf C0) ⟨F0.π, F0.places.map fun w => { w with e := C0.n }, F0.sep⟩
-- the separators swapped (q₂(u) is a unit at the first place)
def F3 : FibreW := fibreInfOf3 (sup 3 (q [1, 1, 0, 1]))
#guard checkFibre (sup 3 (q [1, 1, 0, 1])).atInf (biInf (sup 3 (q [1, 1, 0, 1]))) F3
#guard !checkFibre (sup 3 (q [1, 1, 0, 1])).atInf (biInf (sup 3 (q [1, 1, 0, 1])))
  ⟨F3.π, F3.places.reverse, F3.sep⟩
-- the uniformizer replaced by `1` (order 0, not 1)
#guard !checkPlace C0.atInf (biInf C0) pX { infW3 (infData3 C0) (infN3 (infData3 C0)) pX (pC 1) [] with unif := [1] }
-- a degree-2 place with the residue generator dropped (value 0, not θ)
def C2 : Curve := sup 2 (q [1, 3, 0, 0, 2])
#guard checkFibre C2.atInf (biInf C2) (fibreInfOf3 C2)
#guard !checkFibre C2.atInf (biInf C2) ⟨pX, (fibreInfOf3 C2).places.map fun w => { w with resgen := [] }, []⟩

end Risch.AlgC.M3.T60S2
