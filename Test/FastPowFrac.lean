import Risch.Tower.Level

/-!
# fastpow F1: `Frac`'s compiled powers against the bodies before them (the lead, 2026-12-22)

`Frac.instPowNat` and `Frac.instPowInt` (`npowRec`, `zpowRec`) are unchanged; compiled code runs `Frac.powH` and
`Frac.zpowH` (`numⁿ / denⁿ`, no gcd) through the `@[csimp]`s `instPowNat_eq_instPowH` and `instPowInt_eq_instZPowH`.
The reference here is a verbatim copy of the old compiled power: `npowRec` and `zpowRec` over the old `Mul` and
`Inv` bodies (`mk (f.1 * g.1)`, `mk f.1⁻¹`), as main compiled them before (main `e459d4bea`: the `Pow` instances
came before the Henrici `@[csimp]`s, so their products were these). Each sample compares representatives
(`RatFn`'s representational `=`), in `Frac ℚ` and at `Lvl 1` and `Lvl 2`, through the instances (`f ^ n`) and
through the field (generic `Monoid`/`DivisionRing` code, which calls `Frac.instField`'s `npow`/`zpow`, as `Lvl`'s
code does). `Test/Adr65C7aCsimpCalls.lean` checks that the compiled callers call the fast versions.

Controls (each must differ from the reference on some sample):
- the denominator not raised (`numⁿ / den`);
- a negative power one short (`(f⁻¹)ⁿ` for `f^(−(n+1))`).
-/

namespace Risch.Test.FastPowFrac

open Risch CompPoly CPolynomial

variable {K : Type} [Field K] [DecidableEq K]

/-- Verbatim old `Mul` body. -/
def mulOld (f g : Frac K) : Frac K := Frac.mk (f.1 * g.1)
/-- Verbatim old `Inv` body. -/
def invOld (f : Frac K) : Frac K := Frac.mk f.1⁻¹

/-- The old compiled `f ^ n`: `npowRec` over the old product. -/
def npowOld (f : Frac K) (n : ℕ) : Frac K := @npowRec (Frac K) ⟨Frac.ofP 1⟩ ⟨mulOld⟩ n f
/-- The old compiled `f ^ z`: `zpowRec npowRec` over the old product and inverse. -/
def zpowOld (f : Frac K) (z : ℤ) : Frac K :=
  @zpowRec (Frac K) ⟨Frac.ofP 1⟩ ⟨mulOld⟩ ⟨invOld⟩ (@npowRec (Frac K) ⟨Frac.ofP 1⟩ ⟨mulOld⟩) z f

/-- Control 1: the denominator not raised (a representative only). -/
def npowCtlDen (f : Frac K) (n : ℕ) : RatFn K := ⟨f.1.num ^ n, f.1.den, f.1.den_ne_zero⟩
/-- Control 2: a negative power one short. -/
def zpowCtlNeg (f : Frac K) : ℤ → Frac K
  | .ofNat n => Frac.powH f n
  | .negSucc n => Frac.powH f⁻¹ n

def x0 : Frac ℚ := Frac.X
def c (q : ℚ) : Frac ℚ := Frac.cst q

/-- Samples in `ℚ(x)`: `0`, a constant, `x`, `1 − x`, true fractions with rational coefficients. -/
def samplesQ : List (Frac ℚ) :=
  [0, c (-2/3), x0, c 1 - x0, (c 1 - x0) / (c 1 + x0 * x0),
   (x0 * x0 - c 2) / (c 3 * x0 * x0 * x0 + x0 - c (5/7)), (c (1/2) * x0 + c 3) / (x0 - c 1) ^ (2 : ℕ),
   -- monomials (fastpow F2: `powM` raises `c·Xᵈ` directly): `−3x²/5`, `1/x³`, `2x/(x² + 1)`
   c (-3/5) * x0 * x0, c 1 / (x0 * x0 * x0), c 2 * x0 / (x0 * x0 + c 1)]

def ns : List ℕ := List.range 10
def zs : List ℤ := (List.range 7).map (fun k => (k : ℤ)) ++ (List.range 6).map (fun k => -((k : ℤ) + 1))

/-- `Lvl 1` samples: `t`, `(t + x)/(x·t − 1)`, `x²/t`. -/
def samples1 : List (Lvl 1) :=
  let t : Lvl 1 := Lvl.t 0
  let x : Lvl 1 := Lvl.x 1
  [t, (t + x) / (x * t - 1), x * x / t]

/-- `Lvl 2` samples. -/
def samples2 : List (Lvl 2) :=
  let t : Lvl 2 := Lvl.t 1
  let s : Lvl 2 := Lvl.up (Lvl.t 0)
  let x : Lvl 2 := Lvl.x 2
  [(t + s) / (t - x), s * t / (x + 1)]

def sameN {L : Type} [Field L] [DecidableEq L] (fs : List (Frac L)) : Bool :=
  fs.all fun f => ns.all fun n => (f ^ n).1 = (npowOld f n).1
def sameZ {L : Type} [Field L] [DecidableEq L] (fs : List (Frac L)) : Bool :=
  fs.all fun f => zs.all fun z => (f ^ z).1 = (zpowOld f z).1

-- through the instances
#guard sameN samplesQ
#guard sameZ samplesQ
#guard sameN (L := Lvl 0) samples1
#guard sameZ (L := Lvl 0) samples1
#guard sameN (L := Lvl 1) samples2
#guard sameZ (L := Lvl 1) samples2

-- through the field (as `Lvl`'s code reaches `^`): generic code over `Monoid`/`DivisionRing`
-- calls the instance's `npow`/`zpow` fields, i.e. `Frac.instField`'s.
def viaMonoid {M : Type} [Monoid M] (x : M) (n : ℕ) : M := x ^ n
def viaDivRing {M : Type} [DivisionRing M] (x : M) (z : ℤ) : M := x ^ z
#guard samplesQ.all fun f => ns.all fun n => (viaMonoid f n).1 = (npowOld f n).1
#guard samplesQ.all fun f => zs.all fun z => (viaDivRing f z).1 = (zpowOld f z).1
#guard samples2.all fun f => ns.all fun n => (viaMonoid f n).1 = (npowOld (K := Lvl 1) f n).1
#guard samples2.all fun f => zs.all fun z => (viaDivRing f z).1 = (zpowOld (K := Lvl 1) f z).1

-- edge values: `0⁰ = 1`, `0⁻¹ = 0` (the inverse's convention), as before
#guard ((0 : Frac ℚ) ^ (0 : ℕ)) = 1 ∧ ((0 : Frac ℚ) ^ (-1 : ℤ)) = zpowOld 0 (-1)

/-- fastpow F2: `powM` against CompPoly's power, on monomials and non-monomials (degrees and coefficients). -/
def polys : List (CPolynomial ℚ) :=
  [0, 1, C (-2/3), X, C 5 * X ^ 3, X ^ 2 + 1, C (1/2) * X ^ 7, X - C 1]
#guard polys.all fun p => ns.all fun n => Frac.powM p n = p ^ n
-- a large monomial power, value checked against CompPoly's
#guard Frac.powM (C (3/2) * X ^ 2 : CPolynomial ℚ) 300 = (C (3/2) * X ^ 2 : CPolynomial ℚ) ^ 300

/-- Control 3: a monomial raised with the wrong degree (`d + n`). -/
def powMCtl (p : CPolynomial ℚ) (n : ℕ) : CPolynomial ℚ :=
  if p = monomial p.natDegree p.leadingCoeff then monomial (p.natDegree + n) (p.leadingCoeff ^ n) else p ^ n

/-! ### Controls -/

-- control 1: the denominator not raised differs (on `(1 − x)/(1 + x²)` at `n = 2`)
#guard !(samplesQ.all fun f => ns.all fun n => npowCtlDen f n = (npowOld f n).1)
-- control 2: a negative power one short differs
#guard !(samplesQ.all fun f => zs.all fun z => (zpowCtlNeg f z).1 = (zpowOld f z).1)

-- control 3: the wrong monomial degree differs
#guard !(polys.all fun p => ns.all fun n => powMCtl p n = p ^ n)

end Risch.Test.FastPowFrac
