import Risch.AlgC.M2.RB.Avg
import Risch.AlgC.M2.RB.ResFactors
import Risch.AlgC.F2.Deliver

/-!
# ADR 0058 part B, stage B2: the reconstruction maps `ψᵢ` (M-1)

Signed off with part B v3 (2026-11-30): Appendix A, B.4's M2-S11 and B.5 (verbatim): the semantic
`coordAt`, `psiAt`, M2-D11 `reconE`; the computable trace equations (`psGen`, `psiBlockNF`,
`psiBlockQ`, `psiBlock`, M2-D11b `psiSystem`, `psiOfVec`, `psiVec`), M2-D11c `checkPsi`, `solveQ`,
`linCols`, M2-D11d `psiOf`; M2-S11 `avgOver_separates`, M2-S12 `exists_recon`, M2-S12a
`checkPsi_sound`, M2-S12b `psiOf_spec`, M2-S12c `checkPsi_linear_zero`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open scoped Differential

section Span

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **M2-S11 (v1 text; proof by L-7's averaging).** The maps `π_ρ` separate the span `V` of the
roots: let `E` be a `G`-equivariant projection onto `N = ∩ ker π_ρ` (Maschke: average a projection
over `G = Gal(Ω/ℚ)`); `E(ρ) ∈ N` is `H_ρ`-fixed, so `E(ρ) = π_ρ(E(ρ)) = 0`; the roots span `V`. -/
theorem avgOver_separates (Rs : List PQ) (hRs : ∀ R ∈ Rs, CPolynomial.toPoly R ≠ 0) (v : Ck)
    (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)))
    (h0 : ∀ R ∈ Rs, ∀ ρ ∈ rootsZ Ck R, avgOver ρ v = 0) : v = 0 := by
  sorry

/-! ## B.5 The reconstruction maps `ψᵢ` (M-1; §4.3) -/

/-- The coordinates of `w` in the basis `1, ρ, …, ρ^{d−1}` (semantic; `0` off `ℚ(ρ)`). -/
noncomputable def coordAt (d : ℕ) (ρ w : Ck) (k : ℕ) : ℚ :=
  open Classical in
  if h : ∃ a : Fin d → ℚ, w = ∑ j, (a j : Ck) * ρ ^ (j : ℕ) then
    if hk : k < d then Classical.choose h ⟨k, hk⟩ else 0
  else 0

/-- `ψ^{(ρ)}(w) = Σ_k c_k(ρ)·coord_k(w)`: `ψ`'s conjugate at the root `ρ` (`c_k ∈ ℚ[z]`). -/
noncomputable def psiAt (c : List PQ) (d : ℕ) (ρ w : Ck) : Ck :=
  ∑ k ∈ Finset.range d, cval ρ (c.getD k 0) * (coordAt d ρ w k : Ck)

/-- **M2-D11 (new; §4.3). The reconstruction** `E(v) = Σᵢ Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(v))`. -/
noncomputable def reconE (Rs : List PQ) (cs : List (List PQ)) (v : Ck) : Ck :=
  ∑ i ∈ Finset.range Rs.length,
    ∑ ρ ∈ rootsZ Ck (Rs.getD i 0), psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v)

/-- **M2-S12 (v3; the reconstruction exists; L-7's averaging; review 2's L-1 and H-1).** For
distinct monic irreducible `Rᵢ`, at least one of degree `≥ 2`, some `ψᵢ` make `E` the identity on
the span `V` of the roots, with every linear factor's map `0`. Proof: take `ψᵢ` mapping
`W_ρ = V^{H_ρ}` into itself (L-1: an arbitrary `ψᵢ` maps `V` into `Ω`, not into `V`: `R = z³ − 2`,
`ψ(z) = z²`, `E(∛2) = (3/2)·∛4 ∉ V`); then `E ∈ End_G(V)`. The trace form on `End_G(V)` is
nondegenerate, and a `B ∈ End_G(V)` orthogonal to every `ψ ∘ π_ρ` (`ρ` a root of a nonlinear `Rᵢ`,
`ψ ∈ End_ℚ(W_ρ)`) has `B|_{W_ρ} = 0`: so `B` kills each such root and each rational root (a rational
root lies in every `W_ρ`), so `V`. So the linear factors' maps can be `0` (H-1). -/
theorem exists_recon (Rs : List PQ) (hnd : Rs.Nodup)
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R))
    (hnl : ∃ R ∈ Rs, 2 ≤ R.natDegree) :
    ∃ cs : List (List PQ), cs.length = Rs.length ∧
      (∀ i < Rs.length, (cs.getD i []).length = (Rs.getD i 0).natDegree) ∧
      (∀ i < Rs.length, (Rs.getD i 0).natDegree = 1 → ∀ c ∈ cs.getD i [], c = 0) ∧
      ∀ v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)), reconE Rs cs v = v := by
  sorry


end Span

/-- ℚ power sums `p₀ … p_{N−1}` of a monic polynomial given by coefficients (Newton). -/
def psGen {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d N : ℕ) :
    Array R := Id.run do
  let mut p : Array R := #[]
  for m in [0:N] do
    if m = 0 then p := p.push (cast d) else
    let mut s : R := 0
    for k in [1:(min (m - 1) d) + 1] do
      s := s + a[d - k]! * p[m - k]!
    if m ≤ d then s := s + cast m * a[d - m]!
    p := p.push (-s)
  return p

/-- The trace equations' block of the pair `(i, j)` (`Rᵢ` of degree `≥ 2`, `Kᵢ = NF P`): entry
`[m·dᵢ + k][l] = Σ_c π_{c,k}·Tr_{Kᵢ/ℚ}(z^m·p_l(S_c))`, `S_c` the factors of `R_j` over `Kᵢ` (F2),
`π_c = −S_{c,d−1}/(d·lc)`. `Kᵢ` arithmetic only (no compositum). -/
def psiBlockNF (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (Ri Rj : PQ) : Array (Array ℚ) := Id.run do
  let di := Ri.natDegree
  let dj := Rj.natDegree
  let psRi := psGen id ((List.range (di + 1)).map fun k => Ri.coeff k).toArray di di
  let trQ : NF P → ℚ := fun x =>
    ((List.range di).map fun k => (if h : k < P.d then x.coord ⟨k, h⟩ else 0) * psRi[k]!).sum
  let crd : NF P → ℕ → ℚ := fun x k => if h : k < P.d then x.coord ⟨k, h⟩ else 0
  let mut blk : Array (Array ℚ) := Array.replicate (di * di) (Array.replicate dj 0)
  for fe in (F P).factor (Risch.AlgC.F2.liftQ (P := P) Rj) do
    let S := fe.1
    let d := S.natDegree
    let a : Array (NF P) := ((List.range (d + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray
    let pi := -(a[d - 1]!) * NF.ofRat ((d : ℚ)⁻¹)
    let ts := psGen NF.ofRat a d dj
    for m in [0:di] do
      for k in [0:di] do
        for l in [0:dj] do
          let v := crd pi k * trQ (NF.gen ^ m * ts[l]!)
          blk := blk.modify (m * di + k) fun row => row.modify l (· + v)
  return blk

/-- The block for a linear `Rᵢ` (`Kᵢ = ℚ`): one component, `R_j` itself. -/
def psiBlockQ (Rj : PQ) : Array (Array ℚ) :=
  let dj := Rj.natDegree
  let a := ((List.range (dj + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray
  let pi := -(a[dj - 1]!) / (dj : ℚ)
  let ts := psGen id a dj dj
  #[(List.range dj).toArray.map fun l => pi * ts[l]!]

/-- The pair `(i, j)`'s block: through F2 at `Kᵢ = ℚ[z]/(Rᵢ)` when `Rᵢ`'s irreducibility certificate
checks (`checkIrrZ`), as `resNF` does. -/
def psiBlock (F : FactorDeliverable) (Ri Rj : PQ) : Array (Array ℚ) :=
  if Ri.natDegree ≤ 1 then psiBlockQ Rj else
  if h : 2 ≤ Ri.natDegree ∧ checkIrrZ Ri (zcertOf Ri) = true then
    haveI := fact_irreducible_of_checkIrrZ Ri h.1 (zcertOf Ri) h.2
    psiBlockNF F (nfParams Ri h.1) Ri Rj
  else #[]

/-- **M2-D11b (new; M-1). The trace equations** `A·c = b` for the unknown matrices `ψᵢ` (columns
`(i, m, k)`, `ψᵢ(z^k) = Σ_m c_{i,m,k} z^m`), one row per `(j, l)`: `Tr_{K_j/ℚ}(w^l·E(β_j)) =
Tr_{K_j/ℚ}(w^l·β_j) = p_{l+1}(R_j)` (`E(β_j) ∈ K_j` by equivariance, and the trace form is
nondegenerate). -/
def psiSystem (F : FactorDeliverable) (Rs : List PQ) : Array (Array ℚ) × Array ℚ := Id.run do
  let ds := Rs.map (·.natDegree)
  let n := Rs.length
  let colOff := (List.range n).map fun i => ((ds.take i).map fun d => d * d).sum
  let nc := (ds.map fun d => d * d).sum
  let mut A : Array (Array ℚ) := #[]
  let mut b : Array ℚ := #[]
  for j in [0:n] do
    let Rj := Rs.getD j 0
    let dj := Rj.natDegree
    let ps := psGen id ((List.range (dj + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray dj (dj + 1)
    let blks := (List.range n).map fun i => psiBlock F (Rs.getD i 0) Rj
    for l in [0:dj] do
      let mut row : Array ℚ := Array.replicate nc 0
      for i in [0:n] do
        let di := ds.getD i 0
        for mk in [0:di * di] do
          row := row.set! (colOff.getD i 0 + mk) ((((blks.getD i #[])[mk]?).getD #[])[l]?.getD 0)
      A := A.push row
      b := b.push ps[l + 1]!
  return (A, b)

/-- The unknown vector as `ψᵢ`'s coefficient lists `cs[i][k] = ψᵢ(z^k) ∈ ℚ[z]`. -/
def psiOfVec (Rs : List PQ) (x : Array ℚ) : List (List PQ) :=
  let ds := Rs.map (·.natDegree)
  (List.range Rs.length).map fun i =>
    let off := ((ds.take i).map fun d => d * d).sum
    let di := ds.getD i 0
    (List.range di).map fun k =>
      ((List.range di).map fun m => pC (x.getD (off + m * di + k) 0) * pX ^ m).sum

/-- The vector of `ψᵢ`'s coefficient lists. -/
def psiVec (Rs : List PQ) (cs : List (List PQ)) : Array ℚ :=
  let ds := Rs.map (·.natDegree)
  ((List.range Rs.length).flatMap fun i =>
    let di := ds.getD i 0
    (List.range (di * di)).map fun mk => ((cs.getD i []).getD (mk % di) 0).coeff (mk / di)).toArray

/-- **M2-D11c (v3; M-1, review 2's H-1). The check** (computable, no gcd): `cs` has the right
shape, every linear factor's map is `0` when some factor is nonlinear (H-1: linear factors then take
no divisor), and `cs` solves the trace equations. -/
def checkPsi (F : FactorDeliverable) (Rs : List PQ) (cs : List (List PQ)) : Bool :=
  let sys := psiSystem F Rs
  let x := psiVec Rs cs
  cs.length == Rs.length &&
  (!(Rs.any fun R => decide (2 ≤ R.natDegree)) ||
    (List.range Rs.length).all fun i => decide (2 ≤ (Rs.getD i 0).natDegree) || (cs.getD i []).all (· == 0)) &&
  (List.range Rs.length).all (fun i => (cs.getD i []).length == (Rs.getD i 0).natDegree &&
    (cs.getD i []).all fun c => decide (c.natDegree < (Rs.getD i 0).natDegree)) &&
  (List.range sys.1.size).all fun r =>
    ((List.range x.size).map fun c => (sys.1.getD r #[]).getD c 0 * x.getD c 0).sum == sys.2.getD r 0

/-- Gaussian elimination over ℚ: one solution of `A x = b`, if consistent (untrusted: its answer is
checked by `checkPsi`). -/
def solveQ (A : Array (Array ℚ)) (b : Array ℚ) : Option (Array ℚ) := Id.run do
  let rows := A.size
  let cols := (A.getD 0 #[]).size
  let mut M : Array (Array ℚ) := (List.range rows).toArray.map fun r => (A.getD r #[]).push (b.getD r 0)
  let mut piv : Array ℕ := #[]
  let mut r := 0
  for c in [0:cols] do
    if r < rows then
      match (List.range (rows - r)).find? (fun i => (M.getD (r + i) #[]).getD c 0 != 0) with
      | none => pure ()
      | some i =>
        let tmp := M.getD (r + i) #[]
        M := (M.set! (r + i) (M.getD r #[])).set! r tmp
        let inv := ((M.getD r #[]).getD c 0)⁻¹
        M := M.set! r ((M.getD r #[]).map (· * inv))
        for i2 in [0:rows] do
          if i2 != r then
            let f := (M.getD i2 #[]).getD c 0
            if f != 0 then
              M := M.set! i2 ((List.range (cols + 1)).toArray.map fun cc =>
                (M.getD i2 #[]).getD cc 0 - f * (M.getD r #[]).getD cc 0)
        piv := piv.push c
        r := r + 1
  if (List.range rows).any fun i => i ≥ r && (M.getD i #[]).getD cols 0 != 0 then return none
  let mut x : Array ℚ := Array.replicate cols 0
  for i in [0:r] do
    x := x.set! (piv.getD i 0) ((M.getD i #[]).getD cols 0)
  return some x

/-- The columns of the linear factors' unknowns (a linear factor has one unknown, at its offset). -/
def linCols (Rs : List PQ) : List ℕ :=
  let ds := Rs.map (·.natDegree)
  ((List.range Rs.length).filter fun i => ds.getD i 0 == 1).map fun i => ((ds.take i).map fun d => d * d).sum

/-- **M2-D11d (v3; M-1, review 2's H-1). The producer** (untrusted; `checkPsi` checks it): solve the
trace equations, with the linear factors' columns set to `0` when some factor is nonlinear (`solveQ`
then leaves those unknowns `0`). -/
def psiOf (F : FactorDeliverable) (Rs : List PQ) : Option (List (List PQ)) :=
  let sys := psiSystem F Rs
  let zs := if Rs.any (fun R => decide (2 ≤ R.natDegree)) then linCols Rs else []
  let A := sys.1.map fun row => (List.range row.size).toArray.map fun c =>
    if zs.contains c then 0 else row.getD c 0
  (solveQ A sys.2).map (psiOfVec Rs)

/-- **M2-S12a (new; M-1, the check is sound).** For monic irreducible `Rᵢ` and F2's deliverable
(its factors are monic irreducible over `Kᵢ` with product `R_j`: `FactorSystem.spec`), a passing
`cs` makes `E` the identity on the span of the roots (§4.3's trace argument: for `γ ∈ K_j`,
`Tr_{K_j/ℚ}(γ·E(β_j)) = Σᵢ Σ_c Tr_{Kᵢ/ℚ}(ψᵢ(π_c)·Tr_{S_c}(γ))`; `E(β_j) ∈ K_j` by M2-S8b). Every
nonlinear `Rᵢ`'s block is built (`psiBlock` is not `#[]`): `zcertOf_complete`
(`Fac/ZCertComplete.lean`) makes `checkIrrZ Rᵢ (zcertOf Rᵢ)` pass. -/
theorem checkPsi_sound (F : FactorDeliverable) (Rs : List PQ)
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R))
    (cs : List (List PQ)) (hc : checkPsi F Rs cs = true)
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (v : Ck)
    (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck))) :
    reconE Rs cs v = v := by
  sorry

/-- **M2-S12c (new; review 2's H-1: linear factors contribute nothing).** When some factor is
nonlinear, a passing `cs` gives every linear factor the map `0`: `E` reads only the nonlinear
factors, so the run needs per-factor divisors, torsion tests and log blocks for those only. -/
theorem checkPsi_linear_zero (F : FactorDeliverable) (Rs : List PQ) (cs : List (List PQ))
    (hc : checkPsi F Rs cs = true) (hnl : ∃ R ∈ Rs, 2 ≤ R.natDegree) (i : ℕ) (hi : i < Rs.length)
    (h1 : (Rs.getD i 0).natDegree = 1)
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (ρ w : Ck) :
    psiAt (cs.getD i []) 1 ρ w = 0 := by
  have hany : (Rs.any fun R => decide (2 ≤ R.natDegree)) = true := by
    obtain ⟨R, hR, h2⟩ := hnl; exact List.any_eq_true.2 ⟨R, hR, by simpa using h2⟩
  simp only [checkPsi, Bool.and_eq_true, hany, Bool.not_true, Bool.false_or, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨-, hlin⟩, -⟩, -⟩ := hc
  have hz : ∀ c ∈ cs.getD i [], c = 0 := by
    rcases hlin i hi with h2 | hz
    · omega
    · intro c hc'; simpa using hz c hc'
  have h0 : (cs.getD i []).getD 0 0 = 0 := by
    cases hcs : cs.getD i [] with
    | nil => rfl
    | cons c l => exact hz c (by rw [hcs]; exact List.mem_cons_self)
  simp [psiAt, cval]
  left
  simp only [List.getD_eq_getElem?_getD] at h0 ⊢
  rw [h0, CPolynomial.toPoly_zero, Polynomial.eval₂_zero]

/-- **M2-S12b (new; M-1, the producer answers and passes).** For distinct monic irreducible `Rᵢ`
(M2-S7c at the call site), `psiOf` finds a `cs` that passes (M2-S12's existence, with the linear maps `0`, makes the restricted system
consistent; `solveQ` is complete on consistent systems; with every factor linear the system is
`Σ cᵢ = 1`). -/
theorem psiOf_spec (F : FactorDeliverable) (Rs : List PQ) (hnd : Rs.Nodup)
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R)) :
    ∃ cs, psiOf F Rs = some cs ∧ checkPsi F Rs cs = true := by
  sorry

end Risch.AlgC.M2
