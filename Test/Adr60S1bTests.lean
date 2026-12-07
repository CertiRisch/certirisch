import Risch.AlgC.M3.PrinOf3

/-!
# ADR 0060 stage S1b: guards on the K1 bodies (review H-1)

Appendix B's guards on M3-D11 and M3-D17–D27 (`checkSuppP3`, `nonWeier53`, `taylorInv3`, `basePt3`,
`primeOfB3`, `primeOfA3`, `nonWeierA3`, `ordFuel3`), verbatim from ADR 0060 v3, with their controls:
milestone 1–2's bodies on `y³ = x³ + x + 1` (gcd 3) never answer, the `gcd = 2` control where both do,
and the Weierstrass point `(0, 1)` on `y⁴ = x⁴ + x³ + 1` that G5's `nonWeier5` accepts (mutants M33,
M34, M36). Added at S1b: the searches' answers checked against the specs just proved.
-/

namespace Risch.AlgC.M3.T60S1b

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.AlgC.M3

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

-- `checkSuppP3`'s scope conjunct: y² = x + 1 (genus 0) passes every other conjunct; y² = x³ + 1 passes
#guard !checkSuppP3 (sup 2 (q [1, 1])) ⟨[], fibreInfOf (sup 2 (q [1, 1]))⟩
#guard checkSuppP (sup 2 (q [1, 1])) ⟨[], fibreInfOf (sup 2 (q [1, 1]))⟩ == false
#guard checkSuppP3 (sup 2 (q [1, 0, 0, 1])) ⟨[], fibreInfOf (sup 2 (q [1, 0, 0, 1]))⟩

/-- K1 curves: y² = x⁴ + 1 (2 rational places at ∞), y² = 2x⁴ + 3x + 1 (one place of degree 2),
y⁴ = x² + 1 (e = 2), y² = x⁶ + x + 1 (genus 2), y³ = x³ + x + 1 (3 places, two conjugate). -/
def K1s : List Curve := [sup 2 (q [1, 0, 0, 0, 1]), sup 2 (q [1, 3, 0, 0, 2]), sup 4 (q [1, 0, 1]),
  sup 2 (q [1, 1, 0, 0, 0, 0, 1]), sup 3 (q [1, 1, 0, 1])]
#guard K1s.all fun C => kumSqf C && !superM1 C

-- M2-S3 on K1 (`exists_nonWeierA3`): a route (a) abscissa is found in the fixed order (non-vacuity)
-- (v2, review H-1: v1 ran this with G5's `nonWeierA`, whose `supGenus` made it a 1 × 2 "determinant" on y³ = x³ + x + 1)
#guard K1s.all fun C => ((List.range 12).any fun k => nonWeierA3 C.n ((superF C).getD 0) (zOrder k))

/-! v2, review H-1: the K1 prime searches answer on a gcd ≥ 3 curve (y³ = x³ + x + 1, genus 1, gcd 3), where
milestone 1–2's (with `supGenus = 2`) never do (the review's `primeOKB_false`) -/
def T3 : PQ := q [1, 1, 0, 1]
def C3 : Curve := sup 3 T3
#guard kumGenus 3 3 == 1 && supGenus 3 3 == 2
#guard (taylorInv3 3 T3 0 1).length == 1 && (taylorInv3 3 T3 0 1).all (· != [])
#guard (taylorInv 3 T3 0 1) == [[], []]                                   -- the review's cause (control)
#guard basePt3 C3 == some (0, 1)
#guard (primeOfB3 C3 T3 (gwOf T3) 0 1 0 200).isSome
#guard (primeOfB C3 T3 (gwOf T3) 0 1 0 200).isNone                          -- milestone 1's search (control)
#guard nonWeierA3 3 T3 (zOrder 0)
#guard (primeOfA3 C3 T3 (gwOf T3) (zOrder 0) 0 400).isSome
#guard (primeOfA C3 T3 (gwOf T3) (zOrder 0) 0 400).isNone                    -- milestone 2's search (control)
-- the answers are D5 primes (goodRed5: p ≡ 1 mod 3) with the full-rank Taylor check passing
#guard match primeOfB3 C3 T3 (gwOf T3) 0 1 0 200 with
  | some p => p % 3 == 1 && primeOKB3 3 T3 (gwOf T3) 0 1 p | none => false
-- gcd = 2 control (supGenus = kumGenus there): both searches answer on y² = x⁴ + x + 1
#guard (primeOfB3 (sup 2 (q [1, 1, 0, 0, 1])) (q [1, 1, 0, 0, 1]) (gwOf (q [1, 1, 0, 0, 1])) 0 1 0 200).isSome
#guard (primeOfB (sup 2 (q [1, 1, 0, 0, 1])) (q [1, 1, 0, 0, 1]) (gwOf (q [1, 1, 0, 0, 1])) 0 1 0 200).isSome
/-! v2: `checkPrinP3`'s scope conjunct is K1's (`prinOf` never answered off S₂: `checkSuppP`'s `superM1`) -/
#guard (checkSuppP3 (sup 2 (q [1, 0, 0, 0, 1])) ⟨[], fibreInfOf (sup 2 (q [1, 0, 0, 0, 1]))⟩) == false  -- stand-in fibre: one place (S2's job)
-- M3-D21 v2 (§11u (A)): `ordFuel3 5 3 3 = (5·3 + 1)^(1 + 3) · (1 + 3 + 1)^3` (`kumGenus 3 3 = 1`); M1's `ordFuel` unchanged
#guard ordFuel3 5 3 3 == (5 * 3 + 1) ^ (1 + 3) * (1 + 3 + 1) ^ 3 && ordFuel3 5 3 3 == 8192000 &&
  ordFuel 5 3 3 == (3 * (5 ^ 2 + 1) + 3) ^ 2
/-! v2 (mutants M33, M34, M36): a Weierstrass point the `supGenus` determinant misses. On y⁴ = x⁴ + x³ + 1
(gcd 4: kumGenus 3, supGenus 4) the canonical model is the plane quartic itself, and (0, 1) is a flex
(y = 1 + x³/4 + …: the tangent y = 1 meets it to order 3), so a Weierstrass point. The 3 × 3 determinant is 0
there; G5's 3 × 4 Laplace "determinant" (supGenus columns) is not. -/
def T4 : PQ := q [1, 0, 0, 1, 1]
#guard kumGenus 4 4 == 3 && supGenus 4 4 == 4
#guard !nonWeier53 4 T4 0 1                       -- (0, 1) is Weierstrass: rejected
#guard nonWeier5 4 T4 0 1                         -- G5's check accepts it (control: the bug the guards catch)
#guard nonWeier53 4 T4 (-1) 1                     -- (−1, 1) is not (honest-input control)
#guard basePt3 (sup 4 T4) == some (-1, 1)         -- so the base point skips x₀ = 0 (T(1) = 3 has no 4th root)
#guard zOrder 0 == 0 && !nonWeierA3 4 T4 (zOrder 0)   -- route (a) skips x₀ = 0 too

/-! ## Added at S1b: the answers against `primeOfB_spec3` / `primeOfA_spec3`'s conclusions -/
-- `primeOfA3`'s answer on `y³ = x³ + x + 1` is a prime `≡ 1 (mod 3)` where `T(x₀) = 1` is a unit and passes
-- `primeOKA3` (the spec's conjuncts, read by the run)
#guard match primeOfA3 C3 T3 (gwOf T3) (zOrder 0) 0 400 with
  | some p => p % 3 == 1 && Nat.Prime p && primeOKA3 3 T3 (gwOf T3) (zOrder 0) p | none => false
-- the base point is a point of the curve, not a branch point (`basePt3_sound`)
#guard match basePt3 C3 with
  | some (x₀, y₀) => y₀ ^ 3 == T3.eval x₀ && y₀ != 0 && nonWeier53 3 T3 x₀ y₀ | none => false
-- no prime below 200 passes milestone 1's `primeOKB` there (the review's cause), but `primeOKB3` does
#guard (List.range 200).all fun p => !primeOKB 3 T3 (gwOf T3) 0 1 p
#guard (List.range 200).any fun p => primeOKB3 3 T3 (gwOf T3) 0 1 p

end Risch.AlgC.M3.T60S1b
