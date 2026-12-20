import Tool.Prod.G0
import Risch.Hyp.Defs
import Risch.Rational.HermiteReduce

/-!
# ADR 0070 U6 (§14.7, approved §14.9): the `hyp` producer (ADR 0011's stage 2a), ported to Lean

An **untrusted** producer for `y² = P`, `P ∈ ℚ[x]` squarefree of degree `≥ 3`: the stored integrand `A + B·y` (the
library's `toH`), a Bézout pair for `P, P′`, a Hermite part `h` leaving `c_r` a polynomial, and the linear system's
solution `b` or an inconsistency vector `λ`. **Every offer goes through the signed-off checks** inside the route
(`rischHyp`: `checkCurve`, `checkSrcH`, `isPoly c_r`, `checkInf`, `checkLin`), exactly as the Python producer's
(`scripts/hyp_frontend.py`, whose method this follows), so a wrong offer is rejected.

What replaces SymPy (§14.7): `sp.solve` and `Matrix.nullspace` by one exact row reduction over `ℚ` that tracks its
row operations (`linSolve`): a solution, or, when there is none, a combination `λ` of the equations with `λ·A = 0` and
`λ·r ≠ 0`, which is the inconsistency vector `checkLin` reads.
-/

namespace Risch.Tool.Prod

open Risch Risch.Hyp Risch.Route Risch.G0 CompPoly CPolynomial

/-- **Row reduction** of `A·v = r` (`A`'s rows the equations, `n` unknowns), tracking the row operations: `.inl v` a
solution (free unknowns `0`), or `.inr λ` with `λ·A = 0` and `λ·r ≠ 0`. -/
def linSolve (A : Array (Array ℚ)) (r : Array ℚ) (n : ℕ) : Sum (Array ℚ) (Array ℚ) := Id.run do
  let m := A.size
  let width := n + 1 + m
  -- each row: the coefficients, the right side, then the identity (the row operations)
  let mut M : Array (Array ℚ) := (List.range m).toArray.map fun i =>
    (List.range width).toArray.map fun k =>
      if k < n then (A[i]!).getD k 0 else if k == n then r.getD i 0 else if k - n - 1 == i then 1 else 0
  let mut pivRow := 0
  let mut pivots : Array (ℕ × ℕ) := #[]
  for col in [0:n] do
    if pivRow < m then
      match (List.range (m - pivRow)).find? (fun k => (M[pivRow + k]!)[col]! != 0) with
      | none => pure ()
      | some k =>
        let i := pivRow + k
        let ri := M[i]!
        M := M.set! i M[pivRow]!
        M := M.set! pivRow ri
        let pv := ri[col]!
        let rowp := ri.map (· / pv)
        M := M.set! pivRow rowp
        for j in [0:m] do
          if j != pivRow then
            let f := (M[j]!)[col]!
            if f != 0 then
              let rj := M[j]!
              M := M.set! j ((List.range width).toArray.map fun k => rj[k]! - f * rowp[k]!)
        pivots := pivots.push (pivRow, col)
        pivRow := pivRow + 1
  for i in [pivRow:m] do
    if (M[i]!)[n]! != 0 then return .inr (M[i]!.extract (n + 1) width)
  let mut v := Array.replicate n (0 : ℚ)
  for (i, c) in pivots do
    v := v.set! c (M[i]!)[n]!
  return .inl v

/-- `p mod q` over `ℚ`. -/
def pmod (p q : Poly ℚ) : Poly ℚ := p - (p / q) * q

/-- The coefficients `0 … k−1` of a polynomial in `ℚ(x)` (its numerator). -/
def coeffs (g : Lvl 0) (k : ℕ) : Array ℚ := (List.range k).toArray.map (pcoeff g)

/-- **The Hermite part** (as the Python producer's `hermite`): `h = (Σ nᵢxⁱ)/E`, `E` from the denominator of
`c = B·P` (a factor `q^k` of it, `q ∤ P`, gives `q^(k−1)`; `q | P` gives `q^k`), the `nᵢ` solving
`c − Lop(h)/2 ∈ ℚ[x]` (a linear system: the remainders modulo the common denominator vanish). `none`: no Hermite part
(a nonzero finite residue). -/
def hermiteH (c P : Lvl 0) : Option (Lvl 0) := do
  let num := numP c
  let den := denP c
  let fs := Risch.AlgC.factorQ den
  let E : Poly ℚ := fs.foldl (fun acc (q, k) =>
    acc * q ^ (if pmod (numP P) q = 0 then k else k - 1)) 1
  if E.natDegree = 0 then return 0
  let degN := num.natDegree + den.natDegree + pdeg P + 2
  let EL := ofP E
  let gs : List (Lvl 0) := (List.range (degN + 1)).map fun i => Lop P (xpow i / EL) / 2
  let L : Poly ℚ := (den :: gs.map denP).foldl (fun acc q => acc * q / gcdMonic acc q) 1
  let LL := ofP L
  let rows := L.natDegree
  let rem (g : Lvl 0) : Lvl 0 := ofP (pmod (numP (g * LL)) L)
  let rc := coeffs (rem c) rows
  let cols := gs.map fun g => coeffs (rem g) rows
  let A : Array (Array ℚ) := (List.range rows).toArray.map fun i => cols.toArray.map fun col => col[i]!
  match linSolve A rc (degN + 1) with
  | .inl v => pure (((List.range (degN + 1)).map fun i => ((v[i]! : ℚ) : Lvl 0) * xpow i).sum / EL)
  | .inr _ => none

/-- **The linear-system witness** (as the Python producer's `lin_witness`): `2P·b′ + P′·b = 2·c_r`,
`deg b ≤ deg c_r + 1 − deg P`; the solution, or an inconsistency vector (trailing zeros dropped). -/
def linWit (P cr : Lvl 0) : Option LinWit := do
  if cr = 0 then return .sol 0
  let d := pdeg P
  let dc := pdeg cr
  let N : ℤ := (dc : ℤ) + 1 - d
  let ncols : ℕ := if N ≥ 0 then N.toNat + 1 else 0
  let rows := max dc ((if N ≥ 0 then N.toNat else 0) + d - 1) + 1
  let r := coeffs (2 * cr) rows
  if ncols = 0 then
    let k ← (List.range rows).find? (fun i => r[i]! != 0)
    return .incons ((List.range (k + 1)).map fun i => if i == k then 1 else 0)
  let cols := (List.range ncols).map fun j => coeffs (Lop P (xpow j)) rows
  let A : Array (Array ℚ) := (List.range rows).toArray.map fun i => cols.toArray.map fun col => col[i]!
  match linSolve A r ncols with
  | .inl b => pure (.sol (((List.range ncols).map fun j => ((b[j]! : ℚ) : Lvl 0) * xpow j).sum))
  | .inr lam =>
    let l := lam.toList.reverse.dropWhile (· == 0) |>.reverse
    pure (.incons l)

/-- **The `hyp` producer** (`Producers.hyp`): route `g0`, `n = 2`, `P = a` a polynomial of degree `≥ 3`. -/
def hyp (p : XYProblem) : Option (HypStored × HypCert) := do
  if p.kind != .g0 || p.n != 2 then none
  let P := p.a
  if !isPoly P || pdeg P < 3 then none
  let u ← toH P p.src.f
  let (s, t) := Risch.Poly.bezout (numP P) (derivative (numP P))
  let c0 : HypCert := ⟨ofP s, ofP t, 0, .sol 0⟩
  let inp : HypInput := ⟨P, p.src.f, u.a, u.b⟩
  if !checkCurve inp c0 then none
  let h ← hermiteH (u.b * P) P
  let cr := crOf inp { c0 with h := h }
  if !isPoly cr then none
  let lin ← linWit P cr
  pure (⟨u.a, u.b⟩, ⟨ofP s, ofP t, h, lin⟩)

end Risch.Tool.Prod
