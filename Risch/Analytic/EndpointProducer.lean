import Risch.Analytic.Endpoint
import Risch.Rational.HermiteReduce
import Risch.Rational.RationalRoots

/-!
# ADR 0068 step (1), EP: an untrusted producer of `checkEnd` certificates

Nothing here is trusted: `checkEnd` re-checks every certificate, and EP-W holds for any certificate it accepts.

* **The annihilator `G`.** `f = num(y)/den`; the powers `fᵏ = Nₖ/denᵏ` with `Nₖ = num(y)ᵏ mod curve` are vectors in
  `ℚ[x]ⁿ` (`n` the curve's degree in `y`). For the least `m` with `den^(m−k)·Nₖ` (`k ≤ m`) dependent, a kernel vector
  of polynomials is read off maximal minors (Cramer), and checked.
* **The quotient `H`**: long division of `Σ cₖ·den^(m−k)·num(y)ᵏ` by the monic curve.
* **`s`**: `X − r` at a point cell; otherwise the squarefree part of `E`, refined by gcds until every coefficient of
  `G` is `s^v·(unit at s's roots)`, keeping the factor whose root lies in the cell.
* **Multiplicities and Bézout witnesses** by `splitPow` and `bezout`.
-/

namespace Risch.Analytic.AC4.EP.Producer

open Risch Risch.Analytic Risch.Analytic.AC4 Risch.Analytic.AC4.EP Risch.AlgC Risch.GC Risch.Sturm CompPoly
open Risch.Poly CPolynomial

/-- `p mod curve` for a monic curve: reduce `y^(n+i)` by `y^n = −Σ lowⱼ yʲ`. Lists, lowest degree first. -/
def bReduce (C : Curve) (p : List PQ) : List PQ := Id.run do
  let n := C.n
  let mut q := p.toArray
  let mut i := q.size
  while n < i do
    i := i - 1
    let c := q[i]!
    if c != 0 then
      q := q.set! i 0
      for j in [0:n] do
        q := q.set! (i - n + j) (q[i - n + j]! - c * C.low.getD j 0)
  return (q.toList.take n) ++ List.replicate (n - min n q.size) 0

/-- The quotient of `p` by the monic curve (`p = Q·curve + (p mod curve)`). -/
def bQuot (C : Curve) (p : List PQ) : List PQ := Id.run do
  let n := C.n
  let mut q := p.toArray
  let mut quot : Array PQ := Array.replicate (q.size - n + 1) 0
  let mut i := q.size
  while n ≤ i ∧ 0 < i do
    i := i - 1
    if n ≤ i then
      let c := q[i]!
      if c != 0 then
        quot := quot.set! (i - n) c
        q := q.set! i 0
        for j in [0:n] do
          q := q.set! (i - n + j) (q[i - n + j]! - c * C.low.getD j 0)
  return quot.toList

/-- Determinant by Laplace expansion along the first row (small matrices only). -/
partial def det : List (List PQ) → PQ
  | [] => 1
  | [r] => r.getD 0 0
  | r :: rs =>
    (List.range r.length).foldl (fun acc j =>
      let minor := rs.map fun row => row.eraseIdx j
      let sgn : PQ := if j % 2 == 0 then 1 else -1
      acc + sgn * r.getD j 0 * det minor) 0

/-- All `m`-element sublists (as index lists) of `range n`. -/
def choose : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, m + 1 => (choose n m).map (· ++ [n]) ++ choose n (m + 1)

/-- A polynomial kernel vector of the `rows × (m+1)` matrix `M` (columns `w₀ … w_m`), from maximal minors. -/
def kernelVec (M : List (List PQ)) (m : ℕ) : Option (List PQ) :=
  (choose M.length m).findSome? fun rs =>
    let sub := rs.map fun i => M.getD i []
    let c := (List.range (m + 1)).map fun k =>
      (if k % 2 == 0 then (1 : PQ) else -1) * det (sub.map fun row => row.eraseIdx k)
    let ok := c.any (· != 0) && M.all fun row =>
      ((List.range (m + 1)).foldl (fun acc k => acc + row.getD k 0 * c.getD k 0) 0) == 0
    if ok then some c else none

/-- The annihilator `G = (c₀, …, c_m)` of `num(y)/den` (least `m ≥ 1` found), or `none`. -/
def annihilator (inp : AlgInput) : Option (List PQ) :=
  let n := inp.C.n
  let N : ℕ → List PQ := fun k => bReduce inp.C (bPow inp.num k)
  (List.range n).findSome? fun m' =>
    let m := m' + 1
    -- the matrix rows are the `y`-coefficients; column `k` is `den^(m−k)·N_k`
    let cols := (List.range (m + 1)).map fun k => bScale (inp.den ^ (m - k)) (N k)
    let M := (List.range n).map fun i => cols.map fun col => col.getD i 0
    match kernelVec M m with
    | some c => if c.getLastD 0 != 0 then some c else none
    | none => none

/-- `s`'s refinement: make every nonzero polynomial in `Ps` a power of `s` times a factor coprime to `s`, keeping the
factor whose root lies in the cell. -/
def refine (c : Cell) (Ps : List PQ) : ℕ → PQ → PQ
  | 0, s => s
  | fuel + 1, s =>
    match Ps.findSome? (fun P =>
      if P == 0 then none else
        let Q := (splitPow s (P.natDegree + 1) P 0).1
        let g := gcdMonic s Q
        if g.natDegree = 0 then none else some g) with
    | none => s
    | some g => refine c Ps fuel (if rootInCell g c then g else s / g)

/-- **The producer.** -/
def endCertOf (inp : AlgInput) (E : PQ) (c : Cell) : Option EndCert := do
  let G₀ ← annihilator inp
  -- the primitive part (the content is a common polynomial factor; `checkEnd` accepts either)
  let g := G₀.foldl (fun a c => if c == 0 then a else gcdMonic a c) 0
  let G := if g == 0 then G₀ else G₀.map (· / g)
  let m := G.length - 1
  let s₀ : PQ := match c with
    | .pt r => CPolynomial.X - CPolynomial.C r
    | .ivl _ _ => sqfPart E
  let s := refine c G (G.length + s₀.natDegree + 1) s₀
  let cn := G.getLastD 0
  let (q, d) := splitPow s (cn.natDegree + 1) cn 0
  let js := (List.range m).map fun k =>
    let ck := G.getD k 0
    if ck == 0 then (0, (0 : PQ)) else let r := splitPow s (ck.natDegree + 1) ck 0; (r.2, r.1)
  let lhs := endLhs inp G
  let (su, sv) := bezout s (derivative s)
  let (qu, qv) := bezout s q
  pure { G := G, H := bQuot inp.C lhs, s := s, sE := E / s, su := su, sv := sv, d := d, q := q, qu := qu, qv := qv,
         j := js.map (·.1), qs := js.map (·.2) }

end Risch.Analytic.AC4.EP.Producer
