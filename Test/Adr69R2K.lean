import Risch.Analytic.RiobooProduceK

/-!
# ADR 0069 stage R2-K: tests (honest inputs, controls, the six forgeries of §23.5)

Honest inputs accepted (the untrusted producer's certificates, checked by `checkRiobooKL`):
* **`∫ 1/(x⁴ + 1)` on all of `ℝ`** (U3's case): `R = z⁴ + 1/256`, roots `±√2/8 ± (√2/8)·i` in `ℚ(√2, i)`;
* R2-Q's `eˣ/(e²ˣ + 1)` through the interval checker `checkRiobooK` (`d = 2`, roots `±i/2`), and refused with
  `d = 1`;
* R2-Q's flagship shape `2/(x² + 3)`, its roots `±i/√3` re-expressed in `ℚ(√3, i)`;
* real irrational roots: `z² − 1/8`'s `±√2/4` pass `checkRootsK` with `d = 2` (outside R2-Q's reach).

The six forgeries (§23.5, R2-K's rows), each near an honest certificate:
K1 `d = 4` with `(1, 0, 0, 0)` and `(3/2, −1/4, 0, 0)` (both read as `1`) as the "two roots" of `(z − 1)(z − 2)`:
the formal root check, `Nodup` and the count pass, only `nonSq` refuses (§23.5's example `(0, ½, 0, 0)` is not a
formal root; this is the zero-divisor version); K2 `d = 0` and `d < 0` (the real roots of `z² − 1/8` disguised as `±√d·i` with
`d = −1/8`: the exact root check passes); K3 a root listed twice; K4 the honest `x⁴ + 1` certificate with `d := 4`;
K5 a nonzero polynomial whose conjugate vanishes is refused by the norm check (sound, a completeness loss only); K6 a
root with imaginary part `(0, 0)` reads as real.
-/

open Risch Risch.Build Risch.Analytic Risch.Analytic.A6r Risch.Interval

namespace Risch.Analytic.A6r.TestsR2K

abbrev Q := Poly ℚ
def X' : Q := CompPoly.CPolynomial.X
def c' (q : ℚ) : Q := CompPoly.CPolynomial.C q

def prodKL (e : Expr) : Option RiobooCertKL :=
  match integrateExpr e with
  | .ran _ _ _ (.integral c _) => checkedKL e c
  | _ => none

def chkKL (e : Expr) (cert : RiobooCertKL) : Bool :=
  match integrateExpr e with
  | .ran _ _ _ (.integral c _) => checkRiobooKL e c cert
  | _ => false

/-! ## Honest inputs -/

def e4 : Expr := .inv (.add (.zpow .x 4) (.rat 1))
def eC : Expr := .mul (.rat 2) (.inv (.add (.zpow .x 2) (.rat 3)))

#guard (prodKL e4).isSome
#guard (prodKL eC).isSome
#guard match prodKL e4 with | some cert => cert.d == 2 && chkKL e4 cert | none => false

/-- The interval checker on a tower answer: R2-Q's `eˣ/(e²ˣ + 1)` (generator `θ = eˣ`), roots `±i/2` written in
`ℚ(√2, i)` as `((0, 0), (±1/2, 0))`, `A = θ`, `B = ±1`, chains `θ / ±1`. -/
def e81 : Expr := .mul (.exp .x) (.inv (.add (.exp (.mul (.rat 2) .x)) (.rat 1)))
def ptsN (l u : ℚ) (N : ℕ) : List ℚ := (List.range (N + 1)).map fun i => l + (u - l) * i / N
def rwK81 : RootWK := ⟨[X', c' 2], [((0, 0), (1/2, 0)), ((0, 0), (-1/2, 0))], [.div (X', 0), .div (-X', 0)]⟩
def certK81 : RiobooCertK := ⟨2, some 1, (0, 1), [], [rwK81], -3/2, 3/2, ptsN (-3/2) (3/2) 16, 30⟩
def chkK (e : Expr) (cert : RiobooCertK) (a b : ℚ) : Bool :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) => checkRiobooK e o.vals c cert a b
  | _ => false
#guard chkK e81 certK81 (-1) 1
-- the same with a square `d` is refused
#guard !chkK e81 { certK81 with d := 1 } (-1) 1

def R8 : Q := X' ^ 2 - c' (1/8)
#guard checkRootsK 2 R8 [((0, 1/4), (0, 0)), ((0, -1/4), (0, 0))]
-- with `d = 3` the same roots are not in the field (the exact root check fails)
#guard !checkRootsK 3 R8 [((0, 1/4), (0, 0)), ((0, -1/4), (0, 0))]

/-! ## The six forgeries (§23.5) -/

-- K1: `d = 4`: `ℚ[t]/(t² − 4) ≅ ℚ × ℚ` (`t ↦ ±2`) is not a field. `1 ↦ (1, 1)` and `3/2 − t/4 ↦ (1, 2)` are both
-- formal roots of `(z − 1)(z − 2)`, distinct, two of them, and both read as `1` (`√4 = 2`): the root `2` is lost
def R12 : Q := (X' - c' 1) * (X' - c' 2)
def rtsK1 : List KE := [((1, 0), (0, 0)), ((3/2, -1/4), (0, 0))]
#guard decide rtsK1.Nodup && rtsK1.length == R12.natDegree &&
  rtsK1.all (fun u => kEval 4 R12 u == ((0, 0), (0, 0)))
#guard !checkRootsK 4 R12 rtsK1
#guard !nonSq 4

-- K2: `d = 0`, and `d = −1/8`: `z² − 1/8`'s real roots disguised as `±√d·i` (exact root check passes)
def rtsK2 : List KE := [((0, 0), (0, 1)), ((0, 0), (0, -1))]
#guard rtsK2.all (fun u => kEval (-1/8) R8 u == ((0, 0), (0, 0)))
#guard !checkRootsK (-1/8) R8 rtsK2
#guard !checkRootsK 0 R8 [((0, 0), (0, 0)), ((1, 0), (0, 0))]

-- K3: a root listed twice
#guard !checkRootsK 2 R8 [((0, 1/4), (0, 0)), ((0, 1/4), (0, 0))]

-- K3′ (found by the mutation run): a root left out (`Nodup` and the root check pass; only the count refuses)
#guard !checkRootsK 2 R8 [((0, 1/4), (0, 0))]

-- K4′ (found by the mutation run): a wrong chain for the root `−i/2` (`θ / 1` instead of `θ / −1`)
#guard !chkK e81 { certK81 with rootW := [{ rwK81 with chains := [.div (X', 0), .div (X', 0)] }] } (-1) 1

-- K4: the honest `x⁴ + 1` certificate with `d := 4` (√4 = 2: the roots no longer satisfy `R`, and `nonSq` fails)
#guard match prodKL e4 with | some cert => !chkKL e4 { cert with d := 4 } | none => false

-- K5: `A = x − √2` (`d = 2`) is nonzero on `(−∞, 0)`, but its norm `x² − 2` vanishes at `−√2`: the norm check
-- refuses any witness there (sound; only completeness is lost)
#guard qnorm 2 (X', c' (-1)) == X' * X' - c' 2
#guard !checkNzH (qnorm 2 (X', c' (-1))) 0 false ⟨false, ⟨0, ⟨1, []⟩, []⟩⟩
#guard !checkNzH (qnorm 2 (X', c' (-1))) 0 false ⟨true, ⟨0, ⟨1, []⟩, []⟩⟩

/-- K6: imaginary part `(0, 0)` reads as a real number, for every `d`. -/
theorem im_zero_real (d : ℚ) (a : ℚ × ℚ) : (toCK d (a, (0, 0))).im = 0 := by simp [toCK, toS]

/-- The field layer on the honest `d = 2`: the reading is injective. -/
theorem two_inj : Function.Injective (toCK 2) := toCK_injective (by decide +kernel)

end Risch.Analytic.A6r.TestsR2K
