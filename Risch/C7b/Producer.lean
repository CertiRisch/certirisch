import Risch.C7b.Defs

/-!
# ADR 0065 C7b-5: the producer (untrusted) and the pipeline `runC7b`

The producer's output (`ex`, `inp`) is a witness: `runC7b` runs `integrateMC` only on an input that passes the
trusted check `checkSrcM`.
-/
namespace Risch.C7b

open Risch Risch.Build Risch.Route Risch.GC Risch.GCRoute Risch.AlgC CompPoly

/-- The integrand as an element `u` of `A` (`M·u = N`), by Gaussian elimination over `ℚ(x)` in the reduced monomial
basis; `none` when the system is singular (`M` a zero divisor). -/
def solveA (n : List ℕ) (a : List (Lvl 0)) (N M : AP) : Option AP :=
  let K := n.prod
  let cols := (List.range K).map fun j => apMul n a M (apMono n a (vecOf n j) 1)
  let rows := (List.range K).map fun i => cols.map (apGet · i) ++ [apGet N i]
  Risch.S2b.RadDyn.gaussSolve K rows

/-- The reduced exponent vectors `j·e mod n`, `j < m`. -/
def multiplesM (n e : List ℕ) : List (List ℕ) :=
  (List.range (mergeM n e)).map fun j => List.zipWith (fun ni ei => (j * ei) % ni) n e

/-- The exponent vector of least merged index `m ≥ 2` whose multiples contain the support (first in index order). -/
def pickE (n : List ℕ) (S : List (List ℕ)) : Option (List ℕ) :=
  ((List.range n.prod).map (vecOf n)).foldl (fun best e =>
    if mergeM n e < 2 ∨ !(S.all fun α => (multiplesM n e).contains α) then best else
    match best with
    | none => some e
    | some b => if mergeM n e < mergeM n b then some e else best) none

/-- **C7b-D5′. The producer**: the exponents and the input `Σ numⱼ wʲ / den` (coefficient of `wʲ` = the integrand's
coefficient at `j·e mod n`, divided by `q^j ∏ aᵢ^⌊j eᵢ / nᵢ⌋`). -/
def prodM : ProducerM := fun p => do
  let (N, M) ← fracGCm p.n p.a p.src.f
  let u ← solveA p.n p.a N M
  let S := ((List.range p.n.prod).filter fun j => apGet u j != 0).map (vecOf p.n)
  let e ← pickE p.n S
  let m := mergeM p.n e
  let q : Lvl 0 := Frac.ofP (qM p e)
  let coef := (List.range m).map fun j =>
    let α := List.zipWith (fun ni ei => (j * ei) % ni) p.n e
    let fl := (List.zip (List.zipWith (fun ni ei => j * ei / ni) p.n e) p.a).foldl (fun acc z => acc * z.2 ^ z.1)
      (q ^ j)
    apGet u (idxOf p.n α) / fl
  let (num, den) := Risch.C7a.clearDen coef
  pure (e, ⟨curveM p e, num, den⟩)

/-- The pipeline: `toXYm`, the producer, `checkSrcM`, then the run. -/
def runC7b (e : Expr) : Option (Σ inp : AlgInput, Risch.AlgC.M2.AlgResult2 inp) := do
  let p ← toXYm e
  let (ex, inp) ← prodM p
  if checkSrcM p ex inp then pure ⟨inp, Risch.GC.C6c7.integrateMC inp⟩ else none

/-- The pipeline with what the printer needs: the problem `p` (radicals `bᵢ`, kinds, indices `nᵢ`), the exponents
`ex` (so `w = q·∏ rᵢ^eᵢ`, `q = qM p ex`), the input and the run's answer. The same check as `runC7b`. -/
def runC7bFull (e : Expr) :
    Option (XYMProblem × List ℕ × (Σ inp : AlgInput, Risch.AlgC.M2.AlgResult2 inp)) := do
  let p ← toXYm e
  let (ex, inp) ← prodM p
  if checkSrcM p ex inp then pure (p, ex, ⟨inp, Risch.GC.C6c7.integrateMC inp⟩) else none

end Risch.C7b
