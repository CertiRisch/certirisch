import Risch.Rational.RationalRoots
import Risch.Sturm.Isolate

/-!
# ADR 0070 (UT-1, items B and C): real roots of rational polynomials (untrusted)

The library's real-root isolation (`Risch.Sturm.isolate`, proved by `isolate_spec` and `isolate_length`), with exact
rational arithmetic only: the number of distinct real roots of a polynomial, and each root located to within a small
interval (no tolerance decides whether a root exists or where it lies). Used to say how many roots of a root sum's polynomial are real, to name an irrational excluded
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

/-- A bound on the absolute value of every real root: the library's (`Risch.Sturm.rootBound`, proved by
`Risch.Sturm.abs_lt_rootBound`). -/
def rootBound (p : Poly ℚ) : ℚ := if p = 0 then 1 else Risch.Sturm.rootBound p

/-- **The number of distinct real roots**: the cells of the library's isolation (`Risch.Sturm.isolate`; one cell per
distinct real root, `Risch.Sturm.isolate_length`). `0` for the zero polynomial. -/
def countReal (p : Poly ℚ) : Nat := if p = 0 then 0 else (Risch.Sturm.isolate p).length

/-- **The number of distinct real roots in the open interval `(a, b)`**: the library's isolation on `[a, b]`
(`Risch.Sturm.isolateIcc`, `isolateIcc_spec`: every cell lies in `[a, b]` and holds exactly one root), without the point
cells at `a` and `b`. `0` for the zero polynomial or `b ≤ a`. -/
def countOpen (p : Poly ℚ) (a b : ℚ) : Nat :=
  if p = 0 || b ≤ a then 0 else
  ((Risch.Sturm.isolateIcc p a b).filter fun c => c != .pt a && c != .pt b).length

/-- Four decimals of `r`, cut off toward zero (the integer `⌊|r|·10⁴⌋` with the sign of `r`). -/
def trunc4 (r : ℚ) : Int := (if r < 0 then -1 else 1) * ((|r| * 10000).floor)

/-- **One root, refined inside its cell** `(l, u)` of the library's isolation (exactly one root of `p` there, `p(l)` and
`p(u)` nonzero): halve the cell, keeping the half that holds the root, by exact arithmetic only: the midpoint when it is
the root; else the half across which `p` changes sign, when it changes sign over the cell; else (a root of even
multiplicity) the half where the library's isolation on that half finds a root (`isolateIcc_spec`). Stops when the
cell is narrower than `ε` and its ends have the same four decimals (so `approx` of the result shows the root's own
digits), or after `fuel` halvings. -/
partial def refine (p : Poly ℚ) (l u ε : ℚ) : Nat → ℚ × ℚ
  | 0 => (l, u)
  | fuel + 1 =>
    if u - l < ε && trunc4 l == trunc4 u && (0 ≤ l || u ≤ 0) then (l, u) else
    let m := (l + u) / 2
    let pm := evalQ p m
    if pm = 0 then (m, m) else
    let left : Bool :=
      if signQ (evalQ p l) != signQ (evalQ p u) then signQ (evalQ p l) != signQ pm
      else !(Risch.Sturm.isolateIcc p l m).isEmpty
    if left then refine p l m ε fuel else refine p m u ε fuel

/-- **The distinct real roots of `p`, ascending, with their cells**: `(r, l, u)`, `r` the midpoint of the refined cell
`[l, u]` (`refine`), which holds exactly one root of `p` (`l = u = r` when it is exact). The cells and their order are the
library's (`Risch.Sturm.isolate_spec`). -/
def realRootCells (p : Poly ℚ) (ε : ℚ := 1 / 1000000000000000) : List (ℚ × ℚ × ℚ) :=
  if p = 0 then [] else
  (Risch.Sturm.isolate p).map fun
    | .pt r => (r, r, r)
    | .ivl l u => let (a, b) := refine p l u ε 400; ((a + b) / 2, a, b)

/-- **The root in the cell `[l, u]` lies above `h`** (exactly; the cell holds exactly one root of `p`, and `p` is
nonzero at `l` and `u` unless `l = u`): by the cell when `h` is outside it, else by the library's isolation on `(l, h)`
(`isolateIcc_spec`). A root at `h` itself is not above it. -/
def rootAbove (p : Poly ℚ) (l u h : ℚ) : Bool :=
  if h < l then true else if u ≤ h then false else
  if l == u then l > h else
  if evalQ p h = 0 then false else countOpen p l h == 0

/-- **The distinct real roots of `p`, ascending, each as the midpoint of its refined cell** (`refine`): exact when the
library's isolation gives a point cell or a midpoint hits the root; otherwise within `ε`, with the four decimals of
`approx` the root's own (unless `refine` ran out of fuel). The cells and their order are the library's
(`Risch.Sturm.isolate_spec`). -/
def realRoots (p : Poly ℚ) (ε : ℚ := 1 / 1000000000000000) : List ℚ :=
  (realRootCells p ε).map (·.1)

/-- `r` cut off after four decimals, toward zero, as text (`−0.7549…`). -/
def approx (r : ℚ) : String :=
  let s := if r < 0 then "-" else ""
  let a := |r|
  -- cut off, not rounded (the lead, 2026-12-23: 4.1483… for 4.14838…), toward zero; `realRoots` refines each cell until
  -- both ends have the same four decimals, so the digits are the root's own
  let k : Int := (a * 10000).floor
  let ip := k / 10000
  let fp := (k % 10000).toNat
  let fs := toString fp
  s!"{s}{ip}.{String.ofList (List.replicate (4 - fs.length) '0')}{fs}…"


end Risch.Tool.RealRoots
