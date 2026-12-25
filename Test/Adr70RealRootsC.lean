import Tool.RealRoots
import Risch.Fac.Defs

/-!
# ADR 0070 (UT-1, item C): the real-root counts behind "Holds for" lines, against independent methods (part C)

`RealRoots.countReal` and `RealRoots.realRoots` (Sturm sequences) decide which points a "Holds for" line names and
whether a condition is dropped as always true; a wrong count is a false claim to the user (the lead, 2026-12-16).
Checked against:

1. **Construction** (400 seeded random polynomials): products of `(x − r)^m` (distinct rational `r`, `0` among
   them, multiplicity 1–3), `x² + c` (`c > 0`: no real root), `x² − d` (`d` a positive non-square: two), and
   `x³ − k` (`k` not a cube: one), times a random nonzero constant (negative ones too). The real-root count is
   known from how each was built; each rational root must also be located (within 10⁻⁵).
2. **Factorization** (`Risch.AlgC.factorQ`) on corpus-style polynomials: factors of degree 1 and 2 counted exactly
   (by the discriminant), higher factors by a sign-change scan of the factor on a fine grid; the polynomials are
   chosen with well-separated roots so the scan is exact.

**Negative control:** the earlier Sturm sequence built with `CompPoly`'s `%` (which is not the ordinary remainder
for a non-monic divisor) disagrees with the construction on some of the polynomials, so the check is not vacuous.

**Split in three** (the lead, 2026-12-25, after gate `0388e3d2` timed out on this file at 300 s: `countReal` became the
library's proved isolation in `197a7489b`, slow in the interpreter): `Adr70RealRoots.lean` checks cases 0–133 of the
400 and the guards on the whole set, `Adr70RealRootsB.lean` cases 134–266, `Adr70RealRootsC.lean` cases 267–399 and
the factorization check. Every case is kept; the time limit is unchanged.
-/

namespace Risch.Tool.TestRealRootsC

open Risch Risch.Tool.RealRoots CompPoly CPolynomial

/-- A small seeded generator. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 63

structure Built where
  p : Poly ℚ
  count : Nat
  rats : List ℚ

/-- One polynomial with a known number of distinct real roots. -/
def build (seed : Nat) : Built := Id.run do
  let mut s := lcg seed
  let next (s : Nat) (n : Nat) : Nat × Nat := let s' := lcg s; (s', (s' / 65536) % n)
  let pool : List ℚ := [0, 1, -1, 2, -2, 1/2, -1/2, 3, -3/2, 5/3, -7/4, 1/3]
  let (s1, k) := next s 4; s := s1
  let mut p : Poly ℚ := 1
  let mut rats : List ℚ := []
  for _ in [0:k] do
    let (s2, i) := next s pool.length; s := s2
    let r := pool[i]!
    if !rats.contains r then
      let (s3, m) := next s 3; s := s3
      p := p * (X - C r) ^ (m + 1)
      rats := r :: rats
  let (s4, j) := next s 3; s := s4
  for t in [0:j] do p := p * (X ^ 2 + C ((t + 1 : ℕ) : ℚ) / 3)
  let ds : List ℕ := [2, 3, 5, 6, 7]
  let (s5, l) := next s 3; s := s5
  let mut used : List ℕ := []
  for _ in [0:l] do
    let (s6, i) := next s ds.length; s := s6
    let d := ds[i]!
    if !used.contains d then
      p := p * (X ^ 2 - C (d : ℚ))
      used := d :: used
  let (s7, cub) := next s 2; s := s7
  if cub = 1 then p := p * (X ^ 3 - C 2)
  let (s8, lc) := next s 5; s := s8
  let c : ℚ := [1, -1, 2, -3, 1/2][lc]!
  return { p := C c * p, count := rats.length + 2 * used.length + cub, rats := rats }

/-- Cases 267–399 of the 400 (`Adr70RealRoots.lean` has 0–133, `Adr70RealRootsB.lean` 134–266). -/
def slice : List Built := ((List.range 133).map (· + 267)).map build

def agrees (b : Built) : Bool :=
  let rs := realRoots b.p
  countReal b.p == b.count && rs.length == b.count &&
  b.rats.all (fun r => rs.any fun t => |t - r| < 1 / 100000) &&
  (rs.zip (rs.drop 1)).all fun (a, c) => a < c

#guard slice.all agrees
#guard slice.length == 133

/-! ## Factorization against Sturm on corpus-style polynomials -/

/-- Test-local reference helpers (rule 14, 2026-12-24: the tool's own unproved Sturm code was deleted, and `countReal` is
now the library's isolation; the counts below are unchanged): Horner evaluation of a coefficient array, and the number of
sign changes in a list of signs. -/
def evalA (a : Array ℚ) (x : ℚ) : ℚ := a.foldr (fun c acc => acc * x + c) 0
def variations (ss : List Int) : Nat :=
  let nz := ss.filter (· ≠ 0)
  (nz.zip (nz.drop 1)).countP fun (a, b) => a ≠ b

/-- Sign changes of `q` on a grid of `n` steps over `[-B, B]` (exact for well-separated simple roots). -/
def gridCount (q : Poly ℚ) (n : Nat := 4000) : Nat :=
  let a := coeffs q
  let B := rootBound q
  let pts := (List.range (n + 1)).map fun i => -B + 2 * B * i / n
  let ss := pts.map fun t => signQ (evalA a t)
  variations ss

def byFactors (p : Poly ℚ) : Nat :=
  ((Risch.AlgC.factorQ p).map fun (F, _) =>
    if F.natDegree = 1 then 1
    else if F.natDegree = 2 then
      (if F.coeff 1 * F.coeff 1 - 4 * F.coeff 2 * F.coeff 0 > 0 then 2 else 0)
    else gridCount F).sum

def corpus : List (Poly ℚ) :=
  [X ^ 5 + X + 1, X ^ 4 - X ^ 2 + 1, X ^ 3 + 1, X ^ 4 + 1, X ^ 2 - 2, X ^ 2 - 3 * X + 1, X ^ 3 - X,
   X ^ 6 - 1, X ^ 4 - 5 * X ^ 2 + 4, (X ^ 2 + 1) * (X - 3) ^ 2, X ^ 3 - 3 * X + 1, X ^ 5 - 5 * X + 1,
   X ^ 8 + X ^ 4 + 1, X * (X ^ 2 + X + 1), X ^ 4 - 2, X ^ 3 - X ^ 2 + 1, X ^ 7 + X + 1, (2 * X - 1) ^ 3,
   X ^ 4 + 4, X ^ 2 + X + 1]

#guard corpus.all fun p => countReal p == byFactors p

end Risch.Tool.TestRealRootsC
