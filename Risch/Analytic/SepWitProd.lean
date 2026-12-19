import Risch.Analytic.Coverage4
import Risch.Rational.FastDiv

/-!
# ADR 0068 AC-4: the separability-witness producer (untrusted)

`sepWitOf C` looks for `A, B ∈ ℚ[x][y]` with `A·f + B·f_y ∈ ℚ[x] \ {0}`. It runs an extended pseudo-remainder
sequence in `y` over `ℚ[x]`, carrying cofactors: every remainder `r` comes with `s`, `t` such that
`r = s·f + t·f_y`. After each pseudo-division it divides `r`, `s` and `t` by their common content in `ℚ[x]`. It
stops when the remainder has degree 0 in `y` (the witness is that remainder's cofactors) or vanishes (`f`, `f_y`
share a factor: `none`).

Nothing here is trusted: only `checkSep` decides (AC4-W `checkSep_sound`), and `sepWitOf` may return `none`, in
which case the interval reading is unavailable for the input (ADR 0068 §17.3: the tool says so).
-/

namespace Risch.Analytic.AC4

open Risch Risch.GC Risch.AlgC CompPoly

/-- Drop trailing zero coefficients. -/
def bTrim (p : List PQ) : List PQ := (p.reverse.dropWhile (· == 0)).reverse

/-- Degree in `y` (`none` for zero). -/
def bDeg (p : List PQ) : Option ℕ := match bTrim p with | [] => none | q => some (q.length - 1)

/-- Leading coefficient in `y`. -/
def bLc (p : List PQ) : PQ := (bTrim p).getLast?.getD 0

/-- Product by `yᵏ`. -/
def bShift (k : ℕ) (p : List PQ) : List PQ := List.replicate k 0 ++ p

/-- Difference. -/
def bSub (p q : List PQ) : List PQ := bAdd p (bScale (-1) q)

/-- A remainder with its cofactors: `r = s·f + t·f_y`. -/
structure Tri where
  r : List PQ
  s : List PQ
  t : List PQ

/-- One reduction step of `a` by `b` (`deg a ≥ deg b`): `lc(b)·a − lc(a)·y^(deg a − deg b)·b`, cofactors alike. -/
def triStep (a b : Tri) : Tri :=
  match bDeg a.r, bDeg b.r with
  | some da, some db =>
    let k := da - db
    let la := bLc a.r
    let lb := bLc b.r
    let f := fun (x y : List PQ) => bTrim (bSub (bScale lb x) (bShift k (bScale la y)))
    ⟨f a.r b.r, f a.s b.s, f a.t b.t⟩
  | _, _ => a

/-- The pseudo-remainder of `a` by `b`, with cofactors (`fuel` bounds the steps). -/
def triRem : ℕ → Tri → Tri → Tri
  | 0, a, _ => a
  | fuel + 1, a, b =>
    match bDeg a.r, bDeg b.r with
    | some da, some db => if da < db then a else triRem fuel (triStep a b) b
    | _, _ => a

/-- The monic gcd of every nonzero coefficient (in `ℚ[x]`) of the three lists (`0` if all vanish). -/
def triContent (a : Tri) : PQ :=
  (a.r ++ a.s ++ a.t).foldl (fun g c => if c == 0 then g else if g == 0 then c else CPolynomial.gcdU g c) 0

/-- Divide by the common content. -/
def triNorm (a : Tri) : Tri :=
  let g := triContent a
  if g == 0 then a else ⟨a.r.map (· / g), a.s.map (· / g), a.t.map (· / g)⟩

/-- The extended pseudo-remainder sequence. -/
def sepLoop : ℕ → Tri → Tri → Option SepWit
  | 0, _, _ => none
  | fuel + 1, a, b =>
    match bDeg b.r with
    | none => none
    | some 0 => some ⟨b.s, b.t⟩
    | some _ => sepLoop fuel b (triNorm (triRem ((bTrim a.r).length + 1) a b))

/-- **The producer.** A separability witness for `C`, or `none`. Untrusted; `checkSep` decides. -/
def sepWitOf (C : Curve) : Option SepWit :=
  let f := curveList C
  sepLoop (f.length + 2) ⟨f, [1], []⟩ ⟨bDer f, [], [1]⟩

/-- The interval reading's gaps for an input: the producer's witness, checked (`ac4Gaps`). `none` means the
interval reading is unavailable for this input. -/
def ac4GapsOf (inp : AlgInput) : Option (PQ × List Gap) := do
  let w ← sepWitOf inp.C
  ac4Gaps inp w

end Risch.Analytic.AC4
