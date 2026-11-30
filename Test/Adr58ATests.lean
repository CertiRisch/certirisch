import Risch.AlgC.M2.Run

/-!
# ADR 0058 part A: Appendix B's tests of route (a)'s computable definitions (checklist 2, 3)

Appendix B verbatim (the draft's `#guard`s, ADR 0058 part A §8.2, §8.3, §10), now on the built definitions
(`Risch/AlgC/M2/Defs.lean`): the fixed order, `nonWeierA` at Weierstrass points and roots of `T`, row
scaling, `powResMod`, `primeOKA`'s conjuncts one at a time, `primeOfA`'s lower end, the reducible `Yⁿ − a`
(`y⁴ = x³ + x − 4`), `scaleInvL`, and M-A1's `holoIdx`/`supGenus` counterexample.
-/


namespace Risch.AlgC.M2.T58
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M2

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

/-! ## The fixed order -/
#guard (List.range 7).map zOrder == [0, 1, -1, 2, -2, 3, -3]

/-! ## M2-D3 on `y³ = x⁴ + 1` (genus 3): `Ŵ(0) = 0` (a Weierstrass point), `Ŵ(1) ≠ 0` -/
abbrev T34 : PQ := q [1, 0, 0, 0, 1]
#guard superM1 (sup 3 T34)
#guard supGenus 3 T34.natDegree == 3
-- degenerate: the first integer is Weierstrass, so the search must move on
#guard nonWeierA 3 T34 0 == false
#guard nonWeierA 3 T34 1 == true
#guard detQ (taylorM 3 T34 1 1 3) == 5 / 9

-- degenerate: `T(x₀) = 0` (`y² = x³ − x` at `0, 1, −1`), the first good abscissa is `2`
abbrev Tx : PQ := q [0, -1, 0, 1]
#guard nonWeierA 2 Tx 0 == false
#guard nonWeierA 2 Tx 1 == false
#guard nonWeierA 2 Tx (-1) == false
#guard nonWeierA 2 Tx 2 == true

/-! ## M2-S2 (row scaling), checked on instances (degenerate `y_A` included) -/
#guard taylorExp 3 4 == 5
#guard detQ (taylorM 3 T34 1 2 3) == (2 : ℚ)⁻¹ ^ taylorExp 3 4 * detQ (taylorM 3 T34 1 1 3)
#guard detQ (taylorM 3 T34 1 (-3) 3) == (-3 : ℚ)⁻¹ ^ taylorExp 3 4 * detQ (taylorM 3 T34 1 1 3)
#guard detQ (taylorM 3 T34 2 (1/2) 2) == (1/2 : ℚ)⁻¹ ^ taylorExp 3 4 * detQ (taylorM 3 T34 2 1 2)
-- `y_A = 0` (`0⁻¹ = 0` in Lean): every row is `0`, both sides `0`
#guard detQ (taylorM 3 T34 1 0 3) == (0 : ℚ)⁻¹ ^ taylorExp 3 4 * detQ (taylorM 3 T34 1 1 3)

/-! ## Route (a)'s corpus curves `y² = x³ − 1` and `y² = −x³ − 1`: no base point -/
abbrev Tm : PQ := q [-1, 0, 0, 1]
abbrev Tn : PQ := q [-1, 0, 0, -1]
#guard superM1 (sup 2 Tm)
#guard (basePt (sup 2 Tm)).isNone
#guard (basePt (sup 2 Tn)).isNone
-- the first abscissa: `x₀ = 0` (`T(0) = −1`, genus 1: `Ŵ = 1`)
#guard nonWeierA 2 Tm 0 == true
#guard nonWeierA 2 Tn 0 == true

/-! ## K0-P3's predicate, decided -/
-- `−1` is a square mod `p` iff `p ≡ 1 (mod 4)`
#guard powResMod 5 2 (-1) == true
#guard powResMod 13 2 (-1) == true
#guard powResMod 7 2 (-1) == false
#guard powResMod 11 2 (-1) == false
-- cubes mod 7 are `{0, 1, 6}`
#guard powResMod 7 3 2 == false
#guard powResMod 7 3 6 == true
-- a rational `a = 3/2`: `y² · 2 = 3` mod 5 has `y = 2` (`8 ≡ 3`)
#guard powResMod 5 2 (3/2) == true

/-! ## M2-D4 / M2-D5 on `y² = x³ − 1`, `x₀ = 0`, `a = −1` -/
-- honest-input control: a route (a) prime exists and the search finds the least one
#guard (primeOfA (sup 2 Tm) Tm (gwOf Tm) 0 2 40).isSome
-- the answer is `≡ 1 (mod 4)` (an `n`-th root of `a` mod `p` is required) ...
#guard ((primeOfA (sup 2 Tm) Tm (gwOf Tm) 0 2 40).getD 0) % 4 == 1
-- ... while `goodRed5` alone also accepts `p ≡ 3 (mod 4)` primes, which `primeOKA` rejects
#guard goodRed5 7 2 Tm (gwOf Tm) == true
#guard primeOKA 2 Tm (gwOf Tm) 0 7 == false
-- degenerate: `a` an `n`-th power (`y² = x³ + 1`, `x₀ = 0`, `a = 1`): every good prime is a route
-- (a) prime at `x₀ = 0` (`K = ℚ`, the base point's path)
abbrev Tp : PQ := q [1, 0, 0, 1]
#guard goodRed5 7 2 Tp (gwOf Tp) == true
#guard primeOKA 2 Tp (gwOf Tp) 0 7 == true

/-! ## Each conjunct of `primeOKA` rejects on its own (the other three hold): mutation targets -/
-- `goodRed5` alone rejects: `p = 3` (the Bézout coefficients of `x³ + 1` are not `3`-integral), `p = 9`
#guard (pUnit 3 1, powResMod 3 2 1, goodRed5 3 2 Tp (gwOf Tp)) == (true, true, false)
#guard primeOKA 2 Tp (gwOf Tp) 0 3 == false
#guard primeOKA 2 Tp (gwOf Tp) 0 9 == false
-- `pUnit a` alone rejects: `y² = x³ − 1` at `x₀ = 2`, `a = 7`, `p = 7` (`y = 0` is an `n`-th root of `a`)
#guard (goodRed5 7 2 Tm (gwOf Tm), pUnit 7 (Tm.eval 2), powResMod 7 2 (Tm.eval 2)) == (true, false, true)
#guard primeOKA 2 Tm (gwOf Tm) 2 7 == false
-- the left inverses alone reject: `y³ = x⁴ + 1` at the Weierstrass point `x₀ = 0`, and at `x₀ = 7` mod `7`
#guard (goodRed5 7 3 T34 (gwOf T34), pUnit 7 (T34.eval 0), powResMod 7 3 (T34.eval 0)) == (true, true, true)
#guard primeOKA 3 T34 (gwOf T34) 0 7 == false
#guard (pUnit 7 (T34.eval 7), powResMod 7 3 (T34.eval 7)) == (true, true)
#guard primeOKA 3 T34 (gwOf T34) 7 7 == false
-- honest-input control on the same curve: `x₀ = 1`, `p = 31` passes all four
#guard primeOKA 3 T34 (gwOf T34) 1 31 == true
-- the search starts above `B`: `7` passes, the answer past `B = 7` is `11`
#guard primeOfA (sup 2 Tp) Tp (gwOf Tp) 0 7 40 == some 11

/-! ## Review L-3: `Yⁿ − a` reducible though `a` is not an `n`-th power (`K = ℚ[Y]/(F)`, M2-S14) -/
-- `Y⁴ + 4 = (Y² + 2Y + 2)(Y² − 2Y + 2)`, `Y⁶ − 8 = (Y² − 2)(Y⁴ + 2Y² + 4)`
#guard (factorQ (q [4, 0, 0, 0, 1])).map (·.1.natDegree) == [2, 2]
#guard (factorQ (q [-8, 0, 0, 0, 0, 0, 1])).map (·.1.natDegree) == [2, 4]
-- and the run reaches it: `y⁴ = x³ + x − 4` has no rational base point, `x0A = 0`, `a = −4`
abbrev T4 : PQ := q [-4, 1, 0, 1]
#guard superM1 (sup 4 T4)
#guard (basePt (sup 4 T4)).isNone
#guard nonWeierA 4 T4 0 == true
#guard T4.eval 0 == -4
-- route (a) primes exist (`p = 5`: `y = 1`, a root of `Y² + 2Y + 2` mod 5: `K` has degree 2, not 4)
#guard primeOKA 4 T4 (gwOf T4) 0 5 == true
#guard powResMod 5 4 (-4) == true
#guard (1 + 2 + 2 : ZMod 5) == 0

/-! ## M2-S2d's computed left inverse (`scaleInvL`): column `(i, j)` scaled by `y_Aʲ` -/
-- `holoIdx 3 4 = [(0, 1), (0, 2), (1, 2)]` (`3i + 4 ≤ 4j`): columns scaled by `2, 4, 4`
#guard holoIdx 3 4 == [(0, 1), (0, 2), (1, 2)]
#guard scaleInvL 3 4 (2 : ℚ) [[1, 1, 1], [1, 0, 3]] == [[2, 4, 4], [2, 0, 12]]

/-! ## Confirmation M-A1: M2-S3b needs `gcd(n, deg T) = 1` -/
-- `n = 3`, `T = x³ + 1` (`gcd = 3`): `holoIdx` has 1 row, `supGenus` 2 columns; the 1 × 2 "determinant"
-- is not the normalized one
#guard holoIdx 3 3 == [(0, 2)]
#guard supGenus 3 3 == 2
#guard detQ (taylorM 3 (q [1, 0, 0, 1]) 1 1 2) == 2
-- control: the counts agree whenever `gcd = 1` (`n < 7`, `d < 9`)
#guard (List.range 7).all fun n => (List.range 9).all fun d =>
  Nat.gcd n d != 1 || (holoIdx n d).length == supGenus n d

end Risch.AlgC.M2.T58
