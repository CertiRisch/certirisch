import Risch.GK.M2.BCData
import Risch.GK.C4.ResZero
import Risch.AlgC.M2.RB.Psi
import Risch.Linear.Arr

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the reconstruction maps `ψᵢ` over `K`

Port of M2-D8/D11/D11b–d (`Risch/AlgC/M2/RB/Avg.lean`, `Psi.lean`) over `K` with decision (6) (lead, 2026-12-22,
§28.53): "linear" means linear over `K`, and the averaging map is relative to `K` (it fixes `K`).

Semantic side (for the proofs):
* **`avgOverF F ρ v`**: the averaging map over any base field `F` of `Ck` (`F = ℚ` is M2-D8's `avgOver`); the run uses
  `F = K`, so it fixes `K`;
* **`coordAtK`, `psiAtK`, `reconEK`**: coordinates over `K` in the basis `ρᵏ`, `ψ^{(ρ)}(w) = Σₖ cₖ(ρ)·coordₖ(w)`, and
  `E(v) = Σᵢ Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(v))`, with `cₖ ∈ K[z]`.

Computable side (the trace equations over `K`, unknowns in `K`):
* **`psiBlockNF`**: for nonlinear `Rᵢ` with a passing presentation `w` (`Kᵢ = NF (presField w)`, `θ` the image of
  `z`), entry `[m·dᵢ + k][l] = Σ_S π_{S,k}·Tr_{Kᵢ/K}(θᵐ·p_l(S))`, `S` the factors of `R_j` over `Kᵢ` (the run's
  `FDk`), `π_S = −S_{d−1}/d`; coordinates over `K` by `backOf`, `Tr_{Kᵢ/K}(x) = Σₖ coordₖ(x)·pₖ(Rᵢ)`;
* **`psiBlockQ`** (linear `Rᵢ`), **`psiBlock`**, **`psiSystem`**, **`psiOfVec`**, **`psiVec`**, **`checkPsi`**
  (shape; linear factors' maps `0` when some factor is nonlinear; the equations), **`linCols`**, **`psiOf`** (the
  verified solver `solveArr` over `K`).

Same bodies as ℚ's otherwise. Definitions only here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.M2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK

/-! ## The semantic maps -/

section Sem

variable {F : Type} [Field F] {Ck : Type} [Field Ck] [Algebra F Ck]

/-- **The averaging map `π_ρ` over a base field `F`** (M2-D8's `avgOver` at `F = ℚ`). -/
noncomputable def avgOverF (F : Type) [Field F] [Algebra F Ck] (ρ v : Ck) : Ck :=
  (-((minpoly (IntermediateField.adjoin F {ρ}) v).nextCoeff : Ck)) /
    ((minpoly (IntermediateField.adjoin F {ρ}) v).natDegree : Ck)

variable {K : Type} [Field K] [Algebra K Ck]

/-- The coordinates over `K` of `w` in the basis `1, ρ, …, ρ^{d−1}` (semantic; `0` off `K(ρ)`). -/
noncomputable def coordAtK (d : ℕ) (ρ w : Ck) (k : ℕ) : K :=
  open Classical in
  if h : ∃ a : Fin d → K, w = ∑ j, algebraMap K Ck (a j) * ρ ^ (j : ℕ) then
    if hk : k < d then Classical.choose h ⟨k, hk⟩ else 0
  else 0

/-- `ψ^{(ρ)}(w) = Σ_k c_k(ρ)·coord_k(w)` over `K` (`c_k ∈ K[z]`). -/
noncomputable def psiAtK (c : List (Poly K)) (d : ℕ) (ρ w : Ck) : Ck :=
  ∑ k ∈ Finset.range d, cvalK ρ (c.getD k 0) * algebraMap K Ck (coordAtK (K := K) d ρ w k)

/-- **The reconstruction over `K`** `E(v) = Σᵢ Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(v))`, `π_ρ` relative to `K`. -/
noncomputable def reconEK (Rs : List (Poly K)) (cs : List (List (Poly K))) (v : Ck) : Ck :=
  ∑ i ∈ Finset.range Rs.length,
    ∑ ρ ∈ rootsZK Ck (Rs.getD i 0), psiAtK (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOverF K ρ v)

end Sem

/-! ## The trace equations over `K` -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- `0` as the default (for `psGen`'s and `Array`'s reads). -/
local instance instInhabitedK : Inhabited K := ⟨0⟩

/-- `ℚ → K`. -/
def castK (q : ℚ) : K := (q : K)

/-- The power sums `p₀ … p_{N−1}` over `K` of a monic polynomial of degree `d` (by its coefficients over `lc`). -/
def psK (R : Poly K) (N : ℕ) : Array K :=
  Risch.AlgC.M2.psGen castK ((List.range (R.natDegree + 1)).map fun k => R.coeff k / R.leadingCoeff).toArray
    R.natDegree N

/-- The coordinate `k` over `K` of `x ∈ Kᵢ` (`backOf`, `n = deg Rᵢ`). -/
def crdK (n : ℕ) (w : PresW) (x : NF (presField w)) (k : ℕ) : K := (backOf (K₀ := K) n w x).getD k 0

/-- `Tr_{Kᵢ/K}(x) = Σₖ coordₖ(x)·pₖ(Rᵢ)` (`ps` the power sums of `Rᵢ`). -/
def trKi (n : ℕ) (w : PresW) (ps : Array K) (x : NF (presField w)) : K :=
  ((List.range n).map fun k => crdK n w x k * ps.getD k 0).sum

/-- **The block of the pair `(i, j)` over `K`** (`Rᵢ` of degree `≥ 2`, `w` its presentation, `h` the check): entry
`[m·dᵢ + k][l] = Σ_S π_{S,k}·Tr_{Kᵢ/K}(θᵐ·p_l(S))`. `Kᵢ` arithmetic only. -/
def psiBlockNF (Ri Rj : Poly K) (w : PresW) (h : checkPres Ri w = true) : Array (Array K) :=
  haveI := fact_presField Ri w h
  Id.run do
  let ι := presHom Ri w h
  let di := Ri.natDegree
  let dj := Rj.natDegree
  let psRi := psK Ri di
  let θ : NF (presField w) := NF.ofCPoly w.θ
  let mut blk : Array (Array K) := Array.replicate (di * di) (Array.replicate dj 0)
  for fe in (Risch.GK.C4.FDk (presField w)).factor (CM.pm ι Rj) do
    let S := fe.1
    let d := S.natDegree
    let a : Array (NF (presField w)) := ((List.range (d + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray
    let pi := -(a[d - 1]!) * NF.ofRat ((d : ℚ)⁻¹)
    let ts := Risch.AlgC.M2.psGen NF.ofRat a d dj
    for m in [0:di] do
      for k in [0:di] do
        for l in [0:dj] do
          let v := crdK di w pi k * trKi di w psRi (θ ^ m * ts[l]!)
          blk := blk.modify (m * di + k) fun row => row.modify l (· + v)
  return blk

/-- The block for a linear `Rᵢ` (`Kᵢ = K`): one component, `R_j` itself. -/
def psiBlockQ (Rj : Poly K) : Array (Array K) :=
  let dj := Rj.natDegree
  let a := ((List.range (dj + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray
  let pi := -(a[dj - 1]!) / (dj : K)
  let ts := Risch.AlgC.M2.psGen castK a dj dj
  #[(List.range dj).toArray.map fun l => pi * ts[l]!]

/-- The pair `(i, j)`'s block: through `Kᵢ = NF (presField w)` when the presentation of `Rᵢ` passes `checkPres`. -/
def psiBlock (Ri Rj : Poly K) : Array (Array K) :=
  if Ri.natDegree ≤ 1 then psiBlockQ Rj else
  if h : checkPres Ri (ClassCBase.pres Ri) = true then psiBlockNF Ri Rj _ h
  else #[]

/-- **The trace equations over `K`** `A·c = b` for the unknown matrices `ψᵢ` (columns `(i, m, k)`), one row per
`(j, l)`: `Tr_{K_j/K}(wˡ·E(β_j)) = p_{l+1}(R_j)`. -/
def psiSystem (Rs : List (Poly K)) : Array (Array K) × Array K := Id.run do
  let ds := Rs.map (·.natDegree)
  let n := Rs.length
  let colOff := (List.range n).map fun i => ((ds.take i).map fun d => d * d).sum
  let nc := (ds.map fun d => d * d).sum
  let mut A : Array (Array K) := #[]
  let mut b : Array K := #[]
  for j in [0:n] do
    let Rj := Rs.getD j 0
    let dj := Rj.natDegree
    let ps := psK Rj (dj + 1)
    let blks := (List.range n).map fun i => psiBlock (Rs.getD i 0) Rj
    for l in [0:dj] do
      let mut row : Array K := Array.replicate nc 0
      for i in [0:n] do
        let di := ds.getD i 0
        for mk in [0:di * di] do
          row := row.set! (colOff.getD i 0 + mk) ((((blks.getD i #[])[mk]?).getD #[])[l]?.getD 0)
      A := A.push row
      b := b.push ps[l + 1]!
  return (A, b)

/-- The unknown vector as `ψᵢ`'s coefficient lists `cs[i][k] = ψᵢ(z^k) ∈ K[z]`. -/
def psiOfVec (Rs : List (Poly K)) (x : Array K) : List (List (Poly K)) :=
  let ds := Rs.map (·.natDegree)
  (List.range Rs.length).map fun i =>
    let off := ((ds.take i).map fun d => d * d).sum
    let di := ds.getD i 0
    (List.range di).map fun k =>
      ((List.range di).map fun m => pCK (x.getD (off + m * di + k) 0) * pXK ^ m).sum

/-- The vector of `ψᵢ`'s coefficient lists. -/
def psiVec (Rs : List (Poly K)) (cs : List (List (Poly K))) : Array K :=
  let ds := Rs.map (·.natDegree)
  ((List.range Rs.length).flatMap fun i =>
    let di := ds.getD i 0
    (List.range (di * di)).map fun mk => ((cs.getD i []).getD (mk % di) 0).coeff (mk / di)).toArray

/-- **The check over `K`** (computable, no gcd): the shape, every linear factor's map `0` when some factor is
nonlinear (H-1, "linear" over `K`), and the trace equations. -/
def checkPsi (Rs : List (Poly K)) (cs : List (List (Poly K))) : Bool :=
  let sys := psiSystem Rs
  let x := psiVec Rs cs
  cs.length == Rs.length &&
  (!(Rs.any fun R => decide (2 ≤ R.natDegree)) ||
    (List.range Rs.length).all fun i => decide (2 ≤ (Rs.getD i 0).natDegree) || (cs.getD i []).all (· == 0)) &&
  (List.range Rs.length).all (fun i => (cs.getD i []).length == (Rs.getD i 0).natDegree &&
    (cs.getD i []).all fun c => decide (c.natDegree < (Rs.getD i 0).natDegree)) &&
  (List.range sys.1.size).all fun r =>
    ((List.range x.size).map fun c => (sys.1.getD r #[]).getD c 0 * x.getD c 0).sum == sys.2.getD r 0

/-- The columns of the linear factors' unknowns. -/
def linCols (Rs : List (Poly K)) : List ℕ :=
  let ds := Rs.map (·.natDegree)
  ((List.range Rs.length).filter fun i => ds.getD i 0 == 1).map fun i => ((ds.take i).map fun d => d * d).sum

/-- **The producer over `K`** (untrusted; `checkPsi` checks it): `solveArr` over `K`, the linear factors' columns
set to `0` when some factor is nonlinear. -/
def psiOf (Rs : List (Poly K)) : Option (List (List (Poly K))) :=
  let sys := psiSystem Rs
  let nc := ((Rs.map (·.natDegree)).map fun d => d * d).sum
  let zs := if Rs.any (fun R => decide (2 ≤ R.natDegree)) then linCols Rs else []
  let A := sys.1.map fun row => (List.range row.size).toArray.map fun c =>
    if zs.contains c then 0 else row.getD c 0
  match Risch.Linear.solveArr sys.1.size nc A sys.2 with
  | .inl x => some (psiOfVec Rs ((List.range nc).toArray.map fun c => if zs.contains c then 0 else x.getD c 0))
  | .inr _ => none

end Risch.GK.M2
