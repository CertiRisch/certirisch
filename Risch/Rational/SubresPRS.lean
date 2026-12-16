import Risch.Rational.FastDiv

/-!
# The subresultant PRS over `K[z]` (unverified; moved from `Risch/Run/Run.lean`)

`subresPRS` and its list helpers, unchanged, moved out of `Risch/Run/Run.lean` so that M1's `alphaIn` can use them
(ADR 0065 amendment D, G3: a candidate for `α ∈ ℚ(θ)` from the first subresultant, checked before use). Nothing here is
proved; every use checks its output.
-/

namespace Risch.Run

open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

/-- Polynomials in `t` over `K[z]/(R)`, little-endian, trailing zeros dropped. -/
def tTrim (p : List (Poly K)) : List (Poly K) := (p.reverse.dropWhile (· = 0)).reverse

/-- The leading `t`-coefficient of a `t`-list. -/
def tLc (p : List (Poly K)) : Poly K := p.getLastD 0
/-- `c·p`. -/
def tScale (c : Poly K) (p : List (Poly K)) : List (Poly K) := p.map (c * ·)
/-- `p − q`. -/
def tSubL (p q : List (Poly K)) : List (Poly K) :=
  (List.range (max p.length q.length)).map fun i => p.getD i 0 - q.getD i 0
/-- `tᵏ·p`. -/
def tShiftL (k : ℕ) (p : List (Poly K)) : List (Poly K) := List.replicate k 0 ++ p
/-- Coefficientwise (exact) division by `c ∈ K[z]`. -/
def tDivD (p : List (Poly K)) (c : Poly K) : List (Poly K) := p.map (CPolynomial.divR · c)

/-- The pseudo-remainder `lc(q)^(deg p − deg q + 1)·p mod q` over `K[z][t]`. -/
def tPrem (p q : List (Poly K)) : List (Poly K) := Id.run do
  let q := tTrim q
  let mut r := tTrim p
  if q.length == 0 then return r
  let lq := tLc q
  let mut e : ℕ := r.length + 1 - q.length
  for _ in List.range (p.length + 1) do
    if r.length < q.length || r.length == 0 then break
    r := tTrim (tSubL (tScale lq r) (tShiftL (r.length - q.length) (tScale (tLc r) q)))
    e := e - 1
  return tTrim (tScale (lq ^ e) r)

/-- The subresultant PRS of `p`, `q` over `K[z]` (Collins; `deg p > deg q`). -/
def subresPRS (p q : List (Poly K)) : List (List (Poly K)) := Id.run do
  let mut r0 := tTrim p
  let mut r1 := tTrim q
  let mut out : List (List (Poly K)) := [r0, r1]
  if r1.length == 0 then return out
  let mut d : ℕ := r0.length - r1.length
  let mut ψ : Poly K := -1
  let mut β : Poly K := (-1) ^ (d + 1)
  for _ in List.range (p.length + 2) do
    if r1.length ≤ 1 then break
    let r2 := tTrim (tDivD (tPrem r0 r1) β)
    if r2.length == 0 then break
    out := out ++ [r2]
    let γ := tLc r1
    let d' := r1.length - r2.length
    ψ := CPolynomial.divR ((-γ) ^ d) (ψ ^ (d - 1))
    β := -γ * ψ ^ d'
    r0 := r1; r1 := r2; d := d'
  return out

end Risch.Run
