import Risch.Rational.RationalRoots

/-!
# ADR 0070 (UT-1, items B and C): real roots of rational polynomials (untrusted)

Sturm sequences over `ℚ`: the number of distinct real roots of a polynomial, and each root located to within a
small interval. Used to say how many roots of a root sum's polynomial are real, to name an irrational excluded
point (`x ≠ −0.7549…`), and to drop a condition `p ≠ 0` when `p` has no real root. Display only.
-/

namespace Risch.Tool.RealRoots

open Risch

def evalQ (p : Poly ℚ) (x : ℚ) : ℚ :=
  (List.range (p.natDegree + 1)).foldr (fun k acc => acc * x + p.coeff k) 0

def signQ (q : ℚ) : Int := if q > 0 then 1 else if q < 0 then -1 else 0

/-- A polynomial as its coefficient array (lowest degree first, no trailing zeros). -/
def coeffs (p : Poly ℚ) : Array ℚ :=
  ((List.range (p.natDegree + 1)).map p.coeff).toArray

def trim (a : Array ℚ) : Array ℚ := Id.run do
  let mut a := a
  while a.size > 0 && a.back! = 0 do a := a.pop
  return a

/-- The remainder of `a` by `b ≠ 0` (ordinary long division over `ℚ`; written here on coefficient arrays rather
than with `CompPoly`'s `%`, whose result is not the ordinary remainder for a non-monic divisor). -/
def remA (a b : Array ℚ) : Array ℚ := Id.run do
  let b := trim b
  let mut r := trim a
  if b.size = 0 then return r
  let lb := b.back!
  while r.size ≥ b.size do
    let k := r.size - b.size
    let c := r.back! / lb
    for i in [0:b.size] do
      r := r.set! (i + k) (r[i + k]! - c * b[i]!)
    r := trim (r.pop)
  return r

def derivA (a : Array ℚ) : Array ℚ :=
  trim (((List.range (a.size - 1)).map fun i => ((i + 1 : ℕ) : ℚ) * a[i + 1]!).toArray)

def evalA (a : Array ℚ) (x : ℚ) : ℚ := a.foldr (fun c acc => acc * x + c) 0

/-- The Sturm sequence of `p`'s squarefree part, as coefficient arrays. -/
partial def sturmA (p : Poly ℚ) : List (Array ℚ) :=
  let p := trim (coeffs (Risch.Poly.sqfPart p))
  let rec go (a b : Array ℚ) (acc : List (Array ℚ)) : List (Array ℚ) :=
    if b.size = 0 then acc.reverse else go b ((remA a b).map (- ·)) (b :: acc)
  go p (derivA p) [p]

def variations (ss : List Int) : Nat :=
  let nz := ss.filter (· ≠ 0)
  (nz.zip (nz.drop 1)).countP fun (a, b) => a ≠ b

/-- A bound on the absolute value of every real root (Cauchy). -/
def rootBound (p : Poly ℚ) : ℚ :=
  let n := p.natDegree
  let lc := p.coeff n
  if n = 0 || lc = 0 then 1 else
  1 + ((List.range n).map fun k => |p.coeff k / lc|).foldl max 0

/-- The number of distinct real roots in `(a, b]`. -/
def countIn (sq : List (Array ℚ)) (a b : ℚ) : Nat :=
  variations (sq.map fun q => signQ (evalA q a)) - variations (sq.map fun q => signQ (evalA q b))

def countReal (p : Poly ℚ) : Nat :=
  if p.natDegree = 0 then 0 else
  let b := rootBound p
  countIn (sturmA p) (-b) b

/-- The distinct real roots of `p`, each to within `ε` (as the midpoint of an isolating interval), ascending. -/
partial def realRoots (p : Poly ℚ) (ε : ℚ := 1 / 1000000000000000) : List ℚ :=
  if p.natDegree = 0 then [] else
  let sq := sturmA p
  let rec iso (a b : ℚ) (fuel : Nat) : List ℚ :=
    let n := countIn sq a b
    if n = 0 then []
    else if n = 1 && b - a < ε then [(a + b) / 2]
    else if fuel = 0 then [(a + b) / 2]
    else let m := (a + b) / 2; iso a m (fuel - 1) ++ iso m b (fuel - 1)
  let b := rootBound p
  iso (-b) b 200

/-- `r` cut off after four decimals, toward zero, as text (`−0.7549…`). -/
def approx (r : ℚ) : String :=
  let s := if r < 0 then "-" else ""
  let a := |r|
  -- cut off, not rounded (the lead, 2026-12-23: 4.1483… for 4.14838…), toward zero; `realRoots` isolates to 10⁻¹⁵, so
  -- the digits are the root's unless an irrational root lies within 10⁻¹⁵ of a four-decimal number
  let k : Int := (a * 10000).floor
  let ip := k / 10000
  let fp := (k % 10000).toNat
  let fs := toString fp
  s!"{s}{ip}.{String.ofList (List.replicate (4 - fs.length) '0')}{fs}…"


end Risch.Tool.RealRoots
