import Risch.FF.Poly

/-! ADR 0051, FQ fix D1: `SP.gcd`'s modular coprimality test (P-D8).

* The test fires on coprime inputs, and `gcd` then returns what the pseudo-remainder sequence returns (`one` times the
  contents' gcd).
* **Unlucky cases fall back** (the lead, 2026-12-16): a leading coefficient that vanishes at the evaluation point, and
  one that vanishes mod the prime. Each is built around a common factor `G` whose image is the constant `1`, so a test
  without the leading-coefficient guard would answer `1` where the gcd is `G` (these are the negative controls).
* Coprime inputs whose images share a root (an unlucky point that keeps the degrees) fall back too, and still give `1`.
* 24 pairs captured from corpus runs (R-3.3-493, R-3.2.1-130; 12 with a non-trivial gcd, 12 coprime) give the results
  the gcd before D1 gave on them.
Imports only the module under test, so it can serve as a body of the mutation spec
`notes/decisions/0051D1-mutants.json` (harness rule 10). -/

namespace FQGcdD1Tests

open Risch.FF Risch.FF.SP

/-- The variable `cᵢ`. -/
def X (i : ℕ) : SP := .p i [(1, .c 1)]
def K (a : ℤ) : SP := .c a
def F : ℕ := SP.fuel

/-! ## Lucky inputs: the test fires, and the answer is unchanged -/

-- `c₁ + c₀` and `c₁ + 2` (main variable `c₁`): coprime
#guard coprimeModB 1 (add (X 1) (X 0)) (add (X 1) (K 2))
#guard isOne (gcd F (add (X 1) (X 0)) (add (X 1) (K 2)))
-- a common factor: `(c₁ + c₀)(c₁ + 2)` and `(c₁ + c₀)(c₁ + 3)`: the test does not fire, the gcd is `c₁ + c₀`
def A1 : SP := mul (add (X 1) (X 0)) (add (X 1) (K 2))
def B1 : SP := mul (add (X 1) (X 0)) (add (X 1) (K 3))
#guard !coprimeModB 1 A1 B1
#guard sub (gcd F A1 B1) (add (X 1) (X 0)) |>.isZero

-- the pre-check: both divisible by `c₁` (`c₁³`, `c₁⁵`): the test is skipped, the gcd is `c₁³`
def M3 : SP := mul (X 1) (mul (X 1) (X 1))
#guard lowExp 1 M3 == 3
#guard !coprimeModB 1 M3 (mul M3 (mul (X 1) (X 1)))
#guard sub (gcd F M3 (mul M3 (mul (X 1) (X 1)))) M3 |>.isZero
-- only one side divisible by `c₁`: `c₁(c₁ + 1)` and `c₁ + 2` are coprime, and the test still fires (both orders)
def D1a : SP := mul (X 1) (add (X 1) (K 1))
#guard coprimeModB 1 D1a (add (X 1) (K 2))
#guard coprimeModB 1 (add (X 1) (K 2)) D1a
#guard isOne (gcd F D1a (add (X 1) (K 2)))
-- both divisible by `c₁` with other factors: `c₁(c₁ + 1)`, `c₁(c₁ + 2)`: no test, the gcd is `c₁`
#guard !coprimeModB 1 D1a (mul (X 1) (add (X 1) (K 2)))
#guard sub (gcd F D1a (mul (X 1) (add (X 1) (K 2)))) (X 1) |>.isZero

/-! ## Unlucky inputs: the fallback -/

/-- The evaluation point's value for `c₀`. -/
def a0 : ℤ := (ptMod 0 : ℤ)

-- (1) the leading coefficient `c₀ − a₀` vanishes at the point. `G = (c₀ − a₀)·c₁ + 1` maps to `1`.
def G1 : SP := add (mul (sub (X 0) (K a0)) (X 1)) (K 1)
def P1 : SP := mul G1 (add (X 1) (K 2))
def Q1 : SP := mul G1 (add (X 1) (K 3))
#guard evalMod G1 == 1
#guard !coprimeModB 1 P1 Q1
#guard sub (gcd F P1 Q1) G1 |>.isZero
-- the images alone (the leading-coefficient guard dropped) would call them coprime: this is what the guard prevents
#guard gcdLenModP 20 (imageMod 1 P1) (imageMod 1 Q1) == 1

-- (2) the leading coefficient `modP` vanishes mod the prime. `G = modP·c₁ + 1` maps to `1`.
def G2 : SP := add (mul (K modP) (X 1)) (K 1)
def P2 : SP := mul G2 (add (X 1) (K 2))
def Q2 : SP := mul G2 (add (X 1) (K 3))
#guard evalMod G2 == 1
#guard !coprimeModB 1 P2 Q2
#guard sub (gcd F P2 Q2) G2 |>.isZero
#guard gcdLenModP 20 (imageMod 1 P2) (imageMod 1 Q2) == 1

-- (3) coprime, degrees kept, but the images share a root: `c₁ − c₀` and `c₁ − a₀` both map to `c₁ − a₀`
def P3 : SP := sub (X 1) (X 0)
def Q3 : SP := sub (X 1) (K a0)
#guard !coprimeModB 1 P3 Q3
#guard isOne (gcd F P3 Q3)

-- (4) only one side's leading coefficient vanishes: `(c₀ − a₀)·c₁ + 1` against `c₁ + 1`, coprime
#guard !coprimeModB 1 G1 (add (X 1) (K 1))
#guard isOne (gcd F G1 (add (X 1) (K 1)))
-- and with the sides exchanged (each guard is tested)
#guard !coprimeModB 1 (add (X 1) (K 1)) G1
#guard isOne (gcd F (add (X 1) (K 1)) G1)

/-! ## Captured pairs: the results the gcd gave before D1 -/

partial def parseSP : List String → Option (SP × List String)
  | "c" :: a :: r => do let a ← a.toInt?; some (.c a, r)
  | "p" :: v :: n :: r => do
      let v ← v.toNat?; let n ← n.toNat?
      let rec go : ℕ → List String → List (ℕ × SP) → Option (List (ℕ × SP) × List String)
        | 0, r, acc => some (acc.reverse, r)
        | k + 1, e :: r, acc => do
            let e ← e.toNat?; let (a, r) ← parseSP r; go k r ((e, a) :: acc)
        | _, [], _ => none
      let (ts, r) ← go n r []
      some (.p v ts, r)
  | _ => none

def parse1 (s : String) : Option SP := match parseSP (s.splitOn " ") with
  | some (x, []) => some x
  | _ => none

/-- `x − y` is zero (equal well-formed polynomials). -/
def same (x y : SP) : Bool := (sub x y).isZero

def captured : List String := [
  "c 0 | p 4 1 1 c 1 | p 4 1 1 c 1",
  "c 0 | p 8 1 2 p 6 1 2 p 4 1 3 c 1 | p 8 1 2 p 6 1 2 p 4 1 3 c 1",
  "c 0 | p 8 1 1 p 6 1 1 p 4 1 1 c 1 | p 8 1 1 p 6 1 1 p 4 1 1 c 1",
  "p 8 1 2 p 6 1 2 c 1 | p 8 1 2 p 6 1 2 c -1 | p 8 1 2 p 6 1 2 c 1",
  "p 8 1 1 p 6 1 1 p 4 1 1 c 1 | p 8 1 1 p 6 1 1 c 1 | p 8 1 1 p 6 1 1 c 1",
  "p 8 1 2 p 6 1 2 p 4 1 3 c 1 | p 8 1 3 p 6 1 3 p 4 1 3 c 1 | p 8 1 2 p 6 1 2 p 4 1 3 c 1",
  "p 8 1 2 p 6 1 2 p 4 1 1 c -1 | p 8 1 1 p 6 1 1 p 4 1 2 c 1 | p 8 1 1 p 6 1 1 p 4 1 1 c 1",
  "p 9 1 2 p 8 1 1 p 6 1 1 p 1 1 2 c 1 | p 9 1 2 p 8 1 1 p 6 1 1 p 1 1 2 c -1 | p 9 1 2 p 8 1 1 p 6 1 1 p 1 1 2 c 1",
  "c 0 | p 9 1 2 p 8 2 3 p 6 2 3 p 4 1 1 p 3 1 1 p 1 1 2 c 8 2 p 5 1 1 p 4 1 2 p 1 1 2 c -4 2 p 7 1 1 p 6 1 3 p 4 1 2 p 1 1 2 c -4 | p 9 1 2 p 8 2 3 p 6 2 3 p 4 1 1 p 3 1 1 p 1 1 2 c 8 2 p 5 1 1 p 4 1 2 p 1 1 2 c -4 2 p 7 1 1 p 6 1 3 p 4 1 2 p 1 1 2 c -4",
  "p 8 5 4 p 5 1 4 p 4 1 2 c 1 3 p 7 1 1 p 6 1 1 p 5 1 3 p 4 1 2 c -4 2 p 7 1 2 p 6 1 2 p 5 1 2 p 4 1 2 c 6 1 p 7 1 3 p 6 1 3 p 5 1 1 p 4 1 2 c -4 0 p 7 1 4 p 6 1 4 p 4 1 2 c 1 | p 8 5 4 p 5 1 4 p 4 1 2 c 1 3 p 7 1 1 p 6 1 1 p 5 1 3 p 4 1 2 c -4 2 p 7 1 2 p 6 1 2 p 5 1 2 p 4 1 2 c 6 1 p 7 1 3 p 6 1 3 p 5 1 1 p 4 1 2 c -4 0 p 7 1 4 p 6 1 4 p 4 1 2 c 1 | p 8 5 4 p 5 1 4 p 4 1 2 c 1 3 p 7 1 1 p 6 1 1 p 5 1 3 p 4 1 2 c -4 2 p 7 1 2 p 6 1 2 p 5 1 2 p 4 1 2 c 6 1 p 7 1 3 p 6 1 3 p 5 1 1 p 4 1 2 c -4 0 p 7 1 4 p 6 1 4 p 4 1 2 c 1",
  "p 8 4 3 p 6 3 2 p 5 1 1 p 3 1 3 c -4 1 p 5 1 2 p 4 1 1 p 3 1 2 c 5 0 p 5 1 3 p 4 1 2 p 3 1 1 c -1 2 p 7 1 1 p 6 4 3 p 3 1 3 c -4 2 p 5 1 1 p 4 1 1 p 3 1 2 c 14 1 p 5 1 2 p 4 1 2 p 3 1 1 c -11 0 p 5 1 3 p 4 1 3 c 1 1 p 7 1 2 p 6 3 3 p 4 1 1 p 3 1 2 c 5 2 p 5 1 1 p 4 1 2 p 3 1 1 c -11 1 p 5 1 2 p 4 1 3 c 6 0 p 7 1 3 p 6 2 3 p 4 1 2 p 3 1 1 c -1 2 p 5 1 1 p 4 1 3 c 1 | p 8 3 2 p 6 3 2 p 3 1 3 c -8 1 p 5 1 1 p 4 1 1 p 3 1 2 c 12 0 p 5 1 2 p 4 1 2 p 3 1 1 c -4 1 p 7 1 1 p 6 3 2 p 4 1 1 p 3 1 2 c 12 1 p 5 1 1 p 4 1 2 p 3 1 1 c -16 0 p 5 1 2 p 4 1 3 c 4 0 p 7 1 2 p 6 2 2 p 4 1 2 p 3 1 1 c -4 1 p 5 1 1 p 4 1 3 c 4 | p 8 2 1 p 6 2 1 p 3 1 2 c 1 0 p 5 1 1 p 4 1 1 p 3 1 1 c -1 0 p 7 1 1 p 6 2 1 p 4 1 1 p 3 1 1 c -1 0 p 5 1 1 p 4 1 2 c 1",
  "c 0 | p 9 1 2 p 8 7 6 p 5 4 7 p 3 1 1 p 2 1 6 p 1 1 2 c 2 5 p 4 1 2 p 3 1 3 p 2 1 4 p 1 1 2 c -3 3 p 4 1 4 p 3 1 5 p 2 1 2 p 1 1 2 c -3 1 p 4 1 6 p 3 1 7 p 1 1 2 c 2 5 p 7 1 1 p 5 6 7 p 3 1 2 p 2 1 5 p 1 1 2 c -12 6 p 4 1 1 p 3 1 3 p 2 1 4 p 1 1 2 c 6 5 p 4 1 2 p 3 1 4 p 2 1 3 p 1 1 2 c 12 4 p 4 1 3 p 3 1 5 p 2 1 2 p 1 1 2 c 12 3 p 4 1 4 p 3 1 6 p 2 1 1 p 1 1 2 c 6 2 p 4 1 5 p 3 1 7 p 1 1 2 c -12 4 p 7 1 2 p 5 5 7 p 3 1 3 p 2 1 4 p 1 1 2 c 27 6 p 4 1 1 p 3 1 4 p 2 1 3 p 1 1 2 c -24 5 p 4 1 2 p 3 1 5 p 2 1 2 p 1 1 2 c -36 4 p 4 1 3 p 3 1 6 p 2 1 1 p 1 1 2 c -24 3 p 4 1 4 p 3 1 7 p 1 1 2 c 27 3 p 7 1 3 p 5 4 7 p 3 1 4 p 2 1 3 p 1 1 2 c -28 6 p 4 1 1 p 3 1 5 p 2 1 2 p 1 1 2 c 48 5 p 4 1 2 p 3 1 6 p 2 1 1 p 1 1 2 c 48 4 p 4 1 3 p 3 1 7 p 1 1 2 c -28 2 p 7 1 4 p 5 3 7 p 3 1 5 p 2 1 2 p 1 1 2 c 9 6 p 4 1 1 p 3 1 6 p 2 1 1 p 1 1 2 c -48 5 p 4 1 2 p 3 1 7 p 1 1 2 c 9 1 p 7 1 5 p 5 2 7 p 3 1 6 p 2 1 1 p 1 1 2 c 6 6 p 4 1 1 p 3 1 7 p 1 1 2 c 6 0 p 7 1 6 p 5 1 7 p 3 1 7 p 1 1 2 c -2 | p 9 1 2 p 8 7 6 p 5 4 7 p 3 1 1 p 2 1 6 p 1 1 2 c 2 5 p 4 1 2 p 3 1 3 p 2 1 4 p 1 1 2 c -3 3 p 4 1 4 p 3 1 5 p 2 1 2 p 1 1 2 c -3 1 p 4 1 6 p 3 1 7 p 1 1 2 c 2 5 p 7 1 1 p 5 6 7 p 3 1 2 p 2 1 5 p 1 1 2 c -12 6 p 4 1 1 p 3 1 3 p 2 1 4 p 1 1 2 c 6 5 p 4 1 2 p 3 1 4 p 2 1 3 p 1 1 2 c 12 4 p 4 1 3 p 3 1 5 p 2 1 2 p 1 1 2 c 12 3 p 4 1 4 p 3 1 6 p 2 1 1 p 1 1 2 c 6 2 p 4 1 5 p 3 1 7 p 1 1 2 c -12 4 p 7 1 2 p 5 5 7 p 3 1 3 p 2 1 4 p 1 1 2 c 27 6 p 4 1 1 p 3 1 4 p 2 1 3 p 1 1 2 c -24 5 p 4 1 2 p 3 1 5 p 2 1 2 p 1 1 2 c -36 4 p 4 1 3 p 3 1 6 p 2 1 1 p 1 1 2 c -24 3 p 4 1 4 p 3 1 7 p 1 1 2 c 27 3 p 7 1 3 p 5 4 7 p 3 1 4 p 2 1 3 p 1 1 2 c -28 6 p 4 1 1 p 3 1 5 p 2 1 2 p 1 1 2 c 48 5 p 4 1 2 p 3 1 6 p 2 1 1 p 1 1 2 c 48 4 p 4 1 3 p 3 1 7 p 1 1 2 c -28 2 p 7 1 4 p 5 3 7 p 3 1 5 p 2 1 2 p 1 1 2 c 9 6 p 4 1 1 p 3 1 6 p 2 1 1 p 1 1 2 c -48 5 p 4 1 2 p 3 1 7 p 1 1 2 c 9 1 p 7 1 5 p 5 2 7 p 3 1 6 p 2 1 1 p 1 1 2 c 6 6 p 4 1 1 p 3 1 7 p 1 1 2 c 6 0 p 7 1 6 p 5 1 7 p 3 1 7 p 1 1 2 c -2",
  "p 3 1 1 c 1 | p 8 1 2 p 6 1 2 c 1 | c 1",
  "p 7 1 2 p 5 1 2 c 1 | p 4 1 1 c 1 | c 1",
  "p 3 1 1 c 2 | p 8 1 1 p 6 1 1 p 4 1 1 c 1 | c 1",
  "p 8 2 1 p 5 1 1 c 2 0 p 7 1 1 p 6 1 1 c 2 | p 4 1 1 c 1 | c 1",
  "p 8 2 1 p 6 2 1 p 3 1 1 c -2 0 p 5 1 1 p 4 1 1 c 2 0 p 7 1 1 p 6 1 1 p 4 1 1 c 2 | p 4 1 1 c 1 | c 1",
  "p 8 2 1 p 6 2 1 p 3 1 1 c -2 0 p 5 1 1 p 4 1 1 c 2 0 p 7 1 1 p 6 1 1 p 4 1 1 c 2 | p 8 1 1 p 6 1 1 p 4 1 1 c -1 | c 1",
  "p 8 2 1 p 5 1 1 p 3 1 1 c -1 0 p 7 1 1 p 6 2 1 p 3 1 1 c -1 0 p 5 1 1 p 4 1 1 c 1 | p 8 1 2 p 6 1 2 p 4 1 2 c -1 | c 1",
  "p 8 3 2 p 6 2 1 p 5 1 1 p 3 1 1 c 1 0 p 5 1 2 p 4 1 1 c -1 1 p 7 1 1 p 6 2 2 p 3 1 1 c 1 1 p 5 1 1 p 4 1 1 c -5 0 p 7 1 2 p 6 1 2 p 4 1 1 c -1 | p 8 1 1 p 6 1 1 c 1 | c 1",
  "p 8 3 2 p 6 3 2 p 3 1 2 c -4 1 p 5 1 1 p 4 1 1 p 3 1 1 c 5 0 p 5 1 2 p 4 1 2 c -1 1 p 7 1 1 p 6 2 2 p 4 1 1 p 3 1 1 c 5 1 p 5 1 1 p 4 1 2 c -5 0 p 7 1 2 p 6 1 2 p 4 1 2 c -1 | p 8 1 1 p 6 1 1 p 4 1 1 c 1 | c 1",
  "p 8 3 2 p 6 3 2 p 3 1 2 c -16 1 p 5 1 1 p 4 1 1 p 3 1 1 c 12 0 p 5 1 2 p 4 1 2 c -1 1 p 7 1 1 p 6 2 2 p 4 1 1 p 3 1 1 c 12 1 p 5 1 1 p 4 1 2 c -6 0 p 7 1 2 p 6 1 2 p 4 1 2 c -1 | p 9 1 2 p 8 1 1 p 6 1 1 p 1 1 2 c 1 | c 1",
  "p 8 3 2 p 6 3 2 p 3 1 2 c -16 1 p 5 1 1 p 4 1 1 p 3 1 1 c 12 0 p 5 1 2 p 4 1 2 c -1 1 p 7 1 1 p 6 2 2 p 4 1 1 p 3 1 1 c 12 1 p 5 1 1 p 4 1 2 c -6 0 p 7 1 2 p 6 1 2 p 4 1 2 c -1 | p 8 2 2 p 6 2 2 p 3 1 1 c -8 1 p 5 1 1 p 4 1 1 c 4 1 p 7 1 1 p 6 1 2 p 4 1 1 c 4 | c 1",
  "p 8 4 3 p 6 3 2 p 5 1 1 p 3 1 3 c -4 1 p 5 1 2 p 4 1 1 p 3 1 2 c 5 0 p 5 1 3 p 4 1 2 p 3 1 1 c -1 2 p 7 1 1 p 6 4 3 p 3 1 3 c -4 2 p 5 1 1 p 4 1 1 p 3 1 2 c 14 1 p 5 1 2 p 4 1 2 p 3 1 1 c -11 0 p 5 1 3 p 4 1 3 c 1 1 p 7 1 2 p 6 3 3 p 4 1 1 p 3 1 2 c 5 2 p 5 1 1 p 4 1 2 p 3 1 1 c -11 1 p 5 1 2 p 4 1 3 c 6 0 p 7 1 3 p 6 2 3 p 4 1 2 p 3 1 1 c -1 2 p 5 1 1 p 4 1 3 c 1 | p 8 1 2 p 6 1 2 c 1 | c 1"
]

/-- Each line: `x | y | gcd before D1`; `(parsed, equal)`. -/
def checkCaptured : List (Bool × Bool) := captured.map fun l =>
  match l.splitOn " | " with
  | [a, b, r] => match parse1 a, parse1 b, parse1 r with
    | some x, some y, some g => (true, same (gcd F x y) g)
    | _, _, _ => (false, false)
  | _ => (false, false)

#guard checkCaptured.length == 24
#guard checkCaptured.all (·.1)
#guard checkCaptured.all (·.2)
/-- On each captured pair with both sides at the same level: does the test fire? -/
def firesOn (l : String) : Option Bool :=
  match l.splitOn " | " with
  | [a, b, _] =>
    match parse1 a, parse1 b with
    | some x, some y =>
      if x.lvl == y.lvl && (0 : ℤ) ≤ x.lvl then some (coprimeModB x.lvl.toNat x y) else none
    | _, _ => none
  | _ => none

-- the test fires on some captured pairs and not on others
#guard (captured.filterMap firesOn).any id
#guard (captured.filterMap firesOn).any (! ·)

end FQGcdD1Tests
