import Tool.Claims
import Tool.Syntax
import Tool.RealRoots
import Risch.Rational.FastRoots

/-!
# ADR 0070 U2: where an answer holds, in words (untrusted; revised after UT-1, item C)

From the integrand's conditions (`Expr.conditions`, the library's: every inverse and negative power has a nonzero
argument, every `log` a positive argument at a real point), the tool says where the answer holds, over the reals:

* **excluded points**: the real zeros of a nonzero condition's argument when it is a rational function of the
  variable: the rational ones exactly (the library's `fastRationalRoots`, with `0` apart), the others located by Sturm
  sequences and printed to four decimals (`x ≠ −0.7549…`);
* a product splits into its factors, and `log u ≠ 0` means `u ≠ 1`;
* **conditions that always hold over the reals are left out**: `exp(…) ≠ 0`, `exp(…) > 0`, sums and products of
  positive terms (`1 + exp(x)`), and polynomials with no real zero (`x² + 1 ≠ 0`);
* **logarithms of the input**: `log u` needs `u > 0` (a half-line when `u` is linear);
* the positivity obligations of roots and fractional powers (U1).

The sentence is display text; the theorems' own conditions are `Expr.conditions`, listed with the readings in the
JSON.
-/

namespace Risch.Tool

open Risch Risch.Build Risch.Tool.RealRoots

/-- `p / q` as a pair of polynomials in `x`, when the expression is a rational function of `x` (no `exp`, `log`). -/
partial def ratFn : Expr → Option (Poly ℚ × Poly ℚ)
  | .x => some (CompPoly.CPolynomial.X, 1)
  | .rat q => some (CompPoly.CPolynomial.C q, 1)
  | .add a b => do let (p, q) ← ratFn a; let (r, s) ← ratFn b; pure (p * s + r * q, q * s)
  | .mul a b => do let (p, q) ← ratFn a; let (r, s) ← ratFn b; pure (p * r, q * s)
  | .neg a => do let (p, q) ← ratFn a; pure (-p, q)
  | .inv a => do let (p, q) ← ratFn a; if p = 0 then none else pure (q, p)
  | .zpow a k => do
      let (p, q) ← ratFn a
      if 0 ≤ k then pure (p ^ k.toNat, q ^ k.toNat) else if p = 0 then none else pure (q ^ k.natAbs, p ^ k.natAbs)
  | _ => none

/-- `p / x` when `p(0) = 0` (coefficients shifted down). -/
def divX (p : Poly ℚ) : Poly ℚ :=
  ((List.range p.natDegree).map fun i => CompPoly.CPolynomial.C (p.coeff (i + 1)) * CompPoly.CPolynomial.X ^ i).sum

/-- All rational roots of `p ≠ 0` (`0` included when it is one). UR (ADR 0070 §27.5 item 2,
`2026-12-17-ratroots-divisor-search`): the library's fast finder (roots mod a prime, Newton lifting, each candidate
checked exactly), proved sound (`mem_fastRationalRoots`) and complete (`mem_fastRationalRoots_of_eval_eq_zero`), in
place of the divisor search, which is `O(√|p(0)|)` and never finished on a 27-digit constant term. -/
partial def ratRoots (p : Poly ℚ) : List ℚ :=
  if p = 0 then [] else
  if p.coeff 0 = 0 then (0 :: ratRoots (divX p)).dedup else Risch.Poly.fastRationalRoots p

/-- The number of roots of `p` counted once each (its squarefree part's degree), against the rational ones found:
`true` when `p` has other roots. -/
def hasOtherRoots (p : Poly ℚ) (rs : List ℚ) : Bool :=
  (Risch.Poly.sqfPart p).natDegree > rs.length

/-- `p / (x − r)` for a root `r` of `p` (synthetic division over `ℚ`, exact). -/
def divLin (p : Poly ℚ) (r : ℚ) : Poly ℚ :=
  let n := p.natDegree
  -- quotient coefficients from the top: `b_{n−1} = c_n`, `b_{k−1} = c_k + r·b_k`
  let bs : List ℚ := ((List.range n).reverse.foldl (fun (acc : List ℚ × ℚ) k =>
    let b := p.coeff (k + 1) + r * acc.2
    (b :: acc.1, b)) ([], 0)).1
  -- `bs` is lowest degree first
  ((List.range bs.length).map fun i => CompPoly.CPolynomial.C (bs.getD i 0) * CompPoly.CPolynomial.X ^ i).sum

/-- `p` with the root `r` divided out as often as it divides (its multiplicity). -/
partial def divOut (p : Poly ℚ) (r : ℚ) : Poly ℚ :=
  if p = 0 || p.natDegree = 0 || RealRoots.evalQ p r ≠ 0 then p else divOut (divLin p r) r

/-- **The real zeros of `p ≠ 0`** (the reviewer's finding, 2026-12-24: no tolerance): the rational ones (`ratRoots`, the
library's proved finder), and the irrational ones, as the real roots of `p` with every rational root divided out with
its multiplicity: each with its cell `(r, l, u)` (`RealRoots.realRootCells`, the library's isolation), and the
polynomial it is a root of. -/
def realZerosCells (p : Poly ℚ) : List ℚ × List (ℚ × ℚ × ℚ) × Poly ℚ :=
  if p = 0 then ([], [], 0) else
  let rs := ratRoots p
  let q := rs.foldl divOut p
  (rs, realRootCells q, q)

/-- The real zeros of `p ≠ 0`: the rational ones exactly, and the irrational ones (midpoints of their cells). -/
def realZeros (p : Poly ℚ) : List ℚ × List ℚ :=
  let (rs, cs, _) := realZerosCells p
  (rs, cs.map (·.1))

/-- A rational function with no real zero and no real pole, positive at a sample point: always positive. -/
def ratAlwaysPos (p q : Poly ℚ) : Bool :=
  p ≠ 0 && countReal p == 0 && countReal q == 0 && evalQ p 0 * evalQ q 0 > 0

/-- `(alwaysPos e, nonneg e)`, computed once per subterm. The two tests are mutually recursive (a sum is positive if one
summand is positive and the other nonnegative), and calling them separately re-evaluates each subterm about three
times per level, each time with a Sturm count: for the trig path's sums in `tan(x/2)` that was exponential in the number
of summands (`sin(2x)·cos(3x)`: about 60 s in this test alone). Same values as the separate definitions. -/
partial def posNonneg (e : Expr) : Bool × Bool :=
  let ratPos : Unit → Bool := fun _ => match ratFn e with
    | some (p, q) => ratAlwaysPos p q
    | none => false
  match e with
  | .rat q =>
    let pos := q > 0 || ratPos ()
    (pos, pos || q ≥ 0)
  | .exp _ => (true, true)
  | .add a b =>
    let (pa, na) := posNonneg a
    let (pb, nb) := posNonneg b
    let pos := (pa && nb) || (na && pb) || ratPos ()
    (pos, pos || (na && nb))
  | .mul a b =>
    let (pa, na) := posNonneg a
    let (pb, nb) := posNonneg b
    let pos := (pa && pb) || ratPos ()
    (pos, pos || (na && nb))
  | .inv a =>
    let pos := (posNonneg a).1 || ratPos ()
    (pos, pos)
  | .zpow a k =>
    let pos := (posNonneg a).1 || (k % 2 == 0 && match ratFn a with
      | some (p, q) => countReal p == 0 && countReal q == 0 && p ≠ 0
      | none => false) || ratPos ()
    (pos, pos || k % 2 == 0)
  | _ =>
    let pos := ratPos ()
    (pos, pos)

/-- `e > 0` at every real point where it is defined (a syntactic sufficient test). -/
def alwaysPos (e : Expr) : Bool := (posNonneg e).1
/-- `e ≥ 0` wherever it is defined (syntactic). -/
def nonneg (e : Expr) : Bool := (posNonneg e).2
/-- Where the answer holds, gathered. -/
structure Where where
  /-- rational points where the integrand is undefined -/
  points : List ℚ := []
  /-- irrational real points where the integrand is undefined (approximate), with the polynomial they are roots of -/
  approx : List (ℚ × String) := []
  /-- each irrational point's cell and polynomial `(r, l, u, q)`: `[l, u]` holds exactly one root of `q`, `r` its
  midpoint (for exact comparisons with the half-lines' ends, `Where.inside`) -/
  cells : List (ℚ × ℚ × ℚ × Poly ℚ) := []
  /-- arguments of the input's logarithms (each must be `> 0`) -/
  logPos : List String := []
  /-- arguments of nonzero conditions that are not rational functions of the variable -/
  nonzero : List String := []
  /-- half-lines from logarithms of linear arguments: `(r, true)` is `v > r`, `(r, false)` is `v < r` -/
  half : List (ℚ × Bool) := []
  deriving Inhabited

def ratStrPlain (q : ℚ) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

/-- The zeros of a rational function `p/q` (its numerator's real zeros), added as excluded points. -/
def Where.addZeros (w : Where) (p : Poly ℚ) (v : String) : Where :=
  let (rs, cs, q) := realZerosCells p
  let poly := printFamiliar (polyX p) v
  { w with points := (w.points ++ rs).dedup, approx := (w.approx ++ cs.map fun c => (c.1, poly)).dedup,
           cells := w.cells ++ cs.map fun (r, l, u) => (r, l, u, q) }
where
  /-- `p` as an `Expr` in `x` (for naming the polynomial an irrational point is a root of). -/
  polyX (p : Poly ℚ) : Expr :=
    let terms := (List.range (p.natDegree + 1)).reverse.filterMap fun k =>
      let c := p.coeff k
      if c = 0 then none else
      let m : Expr := if k = 0 then .rat |c| else
        let xk : Expr := if k = 1 then .x else .zpow .x k
        if |c| = 1 then xk else .mul (.rat |c|) xk
      some (decide (c < 0), m)
    match terms with
    | [] => .rat 0
    | (n, t) :: rest => rest.foldl (fun acc (n, t) => if n then .add acc (.neg t) else .add acc t)
        (if n then .neg t else t)

/-- A nonzero condition `a ≠ 0`. -/
partial def Where.nonzeroOf (w : Where) (a : Expr) (v : String) : Where :=
  if alwaysPos a || alwaysPos (.neg a) then w else
  match a with
  | .mul b c => (w.nonzeroOf b v).nonzeroOf c v
  | .neg b => w.nonzeroOf b v
  | .zpow b _ => w.nonzeroOf b v
  | .exp _ => w
  | .log u =>
    -- `log u ≠ 0` is `u ≠ 1`
    match ratFn u with
    | some (p, q) => w.addZeros (p - q) v
    | none => { w with nonzero := (w.nonzero ++ [printFamiliar a v]).dedup }
  | _ =>
    match ratFn a with
    | some (p, _) => w.addZeros p v
    | none => { w with nonzero := (w.nonzero ++ [printFamiliar a v]).dedup }

/-- **Where an answer holds**, from the integrand `e` (printed in the variable `v`). -/
def whereOf (e : Expr) (v : String) : Where :=
  e.conditions.foldl (fun w c => match c with
    | .nonzero a => w.nonzeroOf a v
    | .logArg a =>
      if alwaysPos a then w else
      match ratFn a with
      | some (p, q) =>
        if q = 1 && p.natDegree = 1 then
          let c := p.coeff 1; let r := -(p.coeff 0) / c
          { w with half := (w.half ++ [(r, decide (0 < c))]).dedup }
        else { w with logPos := (w.logPos ++ [printFamiliar a v]).dedup }
      | none => { w with logPos := (w.logPos ++ [printFamiliar a v]).dedup }
    | .expArg _ => w) {}

/-- Inside every half-line (points outside are excluded already). -/
def Where.inside (w : Where) (t : ℚ) : Bool :=
  w.half.all fun (r, up) => if up then r < t else t < r

/-- The excluded points inside every half-line. -/
def Where.livePoints (w : Where) : List ℚ := w.points.filter w.inside

/-- An irrational point inside every half-line, decided exactly (no approximate root against an exact end): by its cell
(`RealRoots.rootAbove`). A point with no cell recorded is kept (an excluded point too many only narrows the set). -/
def Where.insideRoot (w : Where) (r : ℚ) : Bool :=
  match w.cells.find? (·.1 == r) with
  | none => true
  | some (_, l, u, q) => w.half.all fun (h, up) =>
    if up then RealRoots.rootAbove q l u h else !RealRoots.rootAbove q l u h && !(l == u && l == h) &&
      !(l < h && h < u && RealRoots.evalQ q h = 0)

def Where.liveApprox (w : Where) : List (ℚ × String) := w.approx.filter fun (r, _) => w.insideRoot r

/-- The plain sentence (empty when the answer holds for every real `v`). -/
def Where.sentence (w : Where) (v : String) : String :=
  let pts := (w.livePoints.mergeSort (· ≤ ·)).map ratStrPlain
  let parts : List String :=
    w.half.map (fun (r, up) => s!"{v} {if up then ">" else "<"} {ratStrPlain r}") ++
    (if pts.isEmpty then [] else [s!"{v} ≠ {", ".intercalate pts}"]) ++
    -- irrational points grouped by the polynomial they are roots of
    ((w.liveApprox.map (·.2)).eraseDups.map fun poly =>
      let rs := ((w.liveApprox.filter (·.2 == poly)).map (·.1)).mergeSort (· ≤ ·)
      s!"{v} ≠ {", ".intercalate (rs.map RealRoots.approx)} ({if rs.length == 1 then "a root" else "roots"} of {poly})") ++
    w.nonzero.map (fun a => s!"{a} ≠ 0") ++
    w.logPos.map (fun a => s!"{a} > 0")
  if parts.isEmpty then "" else s!"Holds for {" and ".intercalate parts}."

/-- A point for display: exact when rational, to four decimals otherwise. -/
def ptText (r : ℚ) (exact : Bool) : String := if exact then ratStrPlain r else RealRoots.approx r

/-- **The "Holds" line** (the lead, 2026-12-16): the actual intervals, with "C may differ on each" when there are
several. Conditions that cannot be located (not rational functions of the variable) fall back to the clause form. -/
def Where.line (w : Where) (v : String) : String :=
  if !w.nonzero.isEmpty || !w.logPos.isEmpty then
    let s := w.sentence v
    if !w.livePoints.isEmpty || !w.liveApprox.isEmpty || !w.nonzero.isEmpty then (s.dropEnd 1).toString ++ " (C may differ on each interval)." else s
  else
  let ups : List ℚ := (w.half.filter fun (h : ℚ × Bool) => h.2).map (·.1)
  let downs : List ℚ := (w.half.filter fun (h : ℚ × Bool) => !h.2).map (·.1)
  let lo : Option ℚ := ups.foldl (fun (a : Option ℚ) r => some (match a with | some b => max b r | none => r)) none
  let hi : Option ℚ := downs.foldl (fun (a : Option ℚ) r => some (match a with | some b => min b r | none => r)) none
  let pts : List (ℚ × String) :=
    ((w.livePoints.map fun r => (r, ptText r true)) ++ (w.liveApprox.map fun (p : ℚ × String) => (p.1, ptText p.1 false))).mergeSort
      (fun (a b : ℚ × String) => a.1 ≤ b.1)
  let polys := (w.liveApprox.map (·.2)).eraseDups
  let rootsNote := if polys.isEmpty then "" else
    s!"{if w.liveApprox.length == 1 then "a root" else "the real roots"} of {" and ".intercalate polys}; "
  let bound (r : Option ℚ) := r.map fun q => ratStrPlain q
  let ends : List (Option String) := bound lo :: pts.map (some ·.2) ++ [bound hi]
  let ivs := (ends.zip (ends.drop 1)).map fun (a, b) => match a, b with
    | none, none => s!"every real {v}"
    | none, some q => s!"{v} < {q}"
    | some p, none => s!"{v} > {p}"
    | some p, some q => s!"{p} < {v} < {q}"
  match ivs with
  | [] | ["every real x"] => s!"Holds for every real {v}."
  | [i] => if lo.isNone && hi.isNone then s!"Holds for every real {v}." else s!"Holds on {i}."
  | _ =>
    if ivs.length ≤ 4 then
      let body := match ivs.reverse with
        | last :: rest => ", ".intercalate (rest.reverse.map ("on " ++ ·)) ++
            (if rest.length == 1 then " and on " else ", and on ") ++ last
        | [] => ""
      s!"Holds {body} ({rootsNote}C may differ on each)."
    else
      s!"Holds for {v} ≠ {", ".intercalate (pts.map (·.2))}: on each interval between these points " ++
        s!"({rootsNote}C may differ on each)."

/-- **ADR 0077 B2: the same set as `Where.line`, as a claim's set** (the sentence is the claim's, `Claim.lines`):
every real `v`; up to four listed intervals (with the note saying which polynomial the decimal ends are roots of, as a
qualifier); more points as a clause; the integrand's own conditions where they cannot be located. -/
def Where.claimWhere (w : Where) (v : String) : Claims.Where × List String :=
  if !w.nonzero.isEmpty || !w.logPos.isEmpty then
    let s := w.sentence v
    let body := ((s.drop "Holds for ".length).toString.dropEnd 1).toString
    (.conditions body, [])
  else
  let ups : List ℚ := (w.half.filter fun (h : ℚ × Bool) => h.2).map (·.1)
  let downs : List ℚ := (w.half.filter fun (h : ℚ × Bool) => !h.2).map (·.1)
  let lo : Option ℚ := ups.foldl (fun (a : Option ℚ) r => some (match a with | some b => max b r | none => r)) none
  let hi : Option ℚ := downs.foldl (fun (a : Option ℚ) r => some (match a with | some b => min b r | none => r)) none
  let pts : List (ℚ × String) :=
    ((w.livePoints.map fun r => (r, ptText r true)) ++ (w.liveApprox.map fun (p : ℚ × String) => (p.1, ptText p.1 false))).mergeSort
      (fun (a b : ℚ × String) => a.1 ≤ b.1)
  let polys := (w.liveApprox.map (·.2)).eraseDups
  let rootsQ : List String := if polys.isEmpty then [] else
    [s!"the ends being {if w.liveApprox.length == 1 then "a root" else "the real roots"} of {" and ".intercalate polys}"]
  let bound (r : Option ℚ) := r.map fun q => ratStrPlain q
  let ends : List (Option String) := bound lo :: pts.map (some ·.2) ++ [bound hi]
  let ivs := (ends.zip (ends.drop 1)).map fun (a, b) => match a, b with
    | none, none => s!"every real {v}"
    | none, some q => s!"{v} < {q}"
    | some p, none => s!"{v} > {p}"
    | some p, some q => s!"{p} < {v} < {q}"
  match ivs with
  | [] => (.everywhere, [])
  | [i] => if lo.isNone && hi.isNone then (.everywhere, []) else (.intervals [i], [])
  | _ =>
    if ivs.length ≤ 4 then (.intervals ivs, rootsQ)
    else (.clause s!"for {v} ≠ {", ".intercalate (pts.map (·.2))}, on each interval between these points", rootsQ)

/-- Does the answer hold on several separate intervals (isolated excluded points)? -/
def Where.pieces (w : Where) : Bool := !w.livePoints.isEmpty || !w.liveApprox.isEmpty || !w.nonzero.isEmpty

end Risch.Tool
