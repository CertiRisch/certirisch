import Risch.AlgC.M2.RB.ChainDefs
import Risch.AlgC.M1.PrinOf
import Risch.GC.K.G4a

/-!
# ADR 0058 part B, B3: M2-D16 `prinOfK`, the principality decision over `K` (body)

**The design (for the lead's sign-off with the stage).** Milestone 1's `prinOf` (M1-D13) with `K`
for `ℚ`, read in the power basis `powBK C.n` with the diagonal structure constants `mcPowK C`
(milestone 1's `mcPow` over `K`, from `superF C`): look for `a` with `div a = D` as `u/δ`,
`δ = Π π^{A}` (`clearExpK`), `u` within the exact degree bounds at infinity (`unknowns`); the
conditions at the listed finite places are linear over `K` (`condAllK`); a nonzero kernel vector
(`kernelF` over `K`) gives `u`; the inverse's coordinates are solved over `K` (`invOfK`,
`solveF`). It answers `some pc` only if `checkPrinRest` passes against the zero divisor in its own
basis (`powBK`, `mcPowK`), a self-check that needs no irreducibility certificates.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Risch.Linear

section Defs

variable {K : Type} [Field K] [DecidableEq K]

/-- `U / tᵉ` for `tᵉ ∣ U` (milestone 1's `pshift`). -/
def pshiftK (U : Poly K) (e : ℕ) : Poly K :=
  ((List.range (U.natDegree + 1 - e)).map fun i => pCK (U.coeff (i + e)) * pXK ^ i).sum

/-- The coordinate vector `c·e_k` of length `n`. -/
def uvecK (n k : ℕ) (c : Poly K) : List (Poly K) := (List.range n).map fun i => if i = k then c else 0

/-- Milestone 1's `mcDiag` over `K`. -/
def mcDiagK (n : ℕ) (U : Poly K) (a : List ℕ) : MaxCert K :=
  { (default : MaxCert K) with
    one := [1]
    m := (List.range n).map fun i => (List.range n).map fun j =>
      if i + j < n then uvecK n (i + j) (pXK ^ (a.getD (i + j) 0 - a.getD i 0 - a.getD j 0))
      else uvecK n (i + j - n) (pshiftK U (a.getD i 0 + a.getD j 0 - a.getD (i + j - n) 0)) }

/-- The power basis's structure constants on `yⁿ = f` (milestone 1's `mcPow` over `K`). -/
def mcPowK (C : Curve K) : MaxCert K :=
  match Risch.GC.K.superF C with
  | some T => mcDiagK C.n T (List.replicate C.n 0)
  | none => default

/-- `xʲ` at coordinate `i` (length `n`). -/
def monoUK (n i j : ℕ) : List (Poly K) := (List.range n).map fun k => if k = i then pXK ^ j else 0

variable {W : Type} [Inhabited W]

/-- The coordinates (over `K`) of the first `t` coefficients of `u`'s numerator series at `w`. -/
def condVecK (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (u : List (Poly K)) : List K :=
  let T := max (w.M + 1) (w.ys.length + 1)
  let num := (w.elemSeries C (powBK C.n) T u).1
  (List.range t).flatMap fun k => resCoords w.μ (lget num k)

/-- All the conditions: at every listed finite place `w` of fibre `k`, `t_w = d_w + e_w·A_k`. -/
def condAllK (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) (u : List (Poly K)) : List K :=
  (s.fins.zip mD.fin).flatMap fun fd =>
    (fd.1.places.zip fd.2).flatMap fun wd =>
      condVecK C wd.1 ((((clearExpK fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2).toNat) u

/-- `Σ_c v_c · monoU(us_c)`. -/
def combUK (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → K) : List (Poly K) :=
  (List.range us.length).foldl (fun acc c => ladd acc (lscale (pCK (v c)) (monoUK n (us.getD c (0, 0)).1
    (us.getD c (0, 0)).2))) ((List.range n).map fun _ => 0)

/-- The largest degree among a list of polynomials. -/
def maxDegK (l : List (Poly K)) : ℕ := (l.map (·.natDegree)).foldl max 0

/-- **The inverse's coordinates** `u′` (of `a⁻¹·δ′`), solved over `K` within the exact degree bounds
for `−D`. -/
def invOfK (C : Curve K) (u : List (Poly K)) (δ δ' : Poly K) (dinf : ℤ) : Option (List (Poly K)) :=
  let n := C.n
  let m := ((Risch.GC.K.superF C).getD 0).natDegree
  let us' := M1.unknowns n m δ'.natDegree (-dinf)
  let Ps : List (List (Poly K)) := us'.map fun c => prodCoords n (mcPowK C) u (monoUK n c.1 c.2)
  let rhs := lscale (δ * δ') (mcPowK C).one
  let D2 := max (Ps.foldl (fun a P => max a (maxDegK P)) 0) (maxDegK rhs)
  let rows := n * (D2 + 1)
  let A : Matrix (Fin rows) (Fin us'.length) K := fun r c =>
    (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1))
  let b : Fin rows → K := fun r => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))
  match solveF rows us'.length A b with
  | .inr _ => none
  | .inl x => some (combUK n us' fun c => if h : c < us'.length then x ⟨c, h⟩ else 0)

/-- The zero multiplicities on a support over `K`. -/
def zeroOnK (s : Risch.GC.K.WSuppK K W) : Mults :=
  ⟨s.fins.map (fun fw => fw.places.map fun _ => 0), s.inf.places.map fun _ => 0⟩

variable [CharZero K]


end Defs

/-- **M2-D16 (new). Principality over `K`** (`prinOf` over `K`: the `L(D)` system over `K`; S4's
GCInt over `K`). Body: milestone 1's `prinOf` over `K` (design above). -/
def prinOfK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let dinf := m.inf.getD 0 0
  let us := M1.unknowns n mdeg δ.natDegree dinf
  let rows := (condAllK C s m ((List.range n).map fun _ => 0)).length
  let cols : List (List K) := us.map fun c => condAllK C s m (monoUK n c.1 c.2)
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfK C u δ δ' dinf with
    | none => none
    | some u' =>
      let pc : Risch.GC.PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK C.n) (mcPowK C) s m (zeroOnK s) pc then some pc else none

end Risch.AlgC.M2
