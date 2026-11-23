import Risch.AlgC.M1.Transfer
import Risch.Linear.SolveF

/-!
# ADR 0054 stage M1e: M1-D13 `prinOf`, the principality decision over `ℚ` (amendment D's plan)

For a support `s` with multiplicities `mD` (the divisor `D`), `prinOf` looks for `a` with
`div a = D` as `u/δ`, where:
- `δ = Π π^{A_π}` (`clearExp`), and `u ∈ ℚ[x]ⁿ` are coordinates in the power basis;
- `deg uᵢ ≤ ⌊(n·deg δ − D(∞) − m·i)/n⌋` gives the exact bounds at infinity (L-2 (a); `m = deg T`).

The conditions are linear: at each listed finite place the first `d_w + e_w·A` coefficients of `u`'s
series vanish (as `θ`-coordinates). Their kernel over `ℚ` comes from `Risch.Linear.kernel`. For a
principal `D` of degree 0 the kernel is `ℚ·(a·δ)`, so any nonzero kernel vector gives a generator.
The inverse's coordinates `u′` (of `a⁻¹·δ′`) are solved over `ℚ` within the same bounds for `−D`
(L-2 (c), `solveF`). `prinOf` answers `some pc` only if `checkPrinP` passes against the zero divisor
(a self-check), so M1-S11's first conjunct holds by construction.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear

/-- `xʲ` at coordinate `i` (length `n`). -/
def monoU (n i j : ℕ) : List PQ := (List.range n).map fun k => if k = i then pX ^ j else 0

/-- The exact degree bound at infinity of coordinate `i`: `⌊(n·deg δ − D(∞) − m·i)/n⌋`. -/
def degBnd (n m dδ : ℕ) (dinf : ℤ) (i : ℕ) : ℤ := (((n * dδ : ℕ) : ℤ) - dinf - ((m * i : ℕ) : ℤ)) / (n : ℤ)

/-- The unknowns: `(i, j)` with `j ≤ degBnd i`. -/
def unknowns (n m dδ : ℕ) (dinf : ℤ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range (degBnd n m dδ dinf i + 1).toNat).map fun j => (i, j)

/-- The `θ`-coordinates of the first `t` coefficients of `u`'s numerator series at `w`. -/
def condVec (C : Curve) (w : PlaceW) (t : ℕ) (u : List PQ) : List ℚ :=
  let T := max (w.M + 1) (w.ys.length + 1)
  let num := (w.elemSeries C (powB C.n) T u).1
  (List.range t).flatMap fun k => resCoords w.μ (lget num k)

/-- All the conditions: at every listed finite place `w` of fibre `k`, `t_w = d_w + e_w·A_k`. -/
def condAll (C : Curve) (s : WSupp) (mD : Mults) (u : List PQ) : List ℚ :=
  (s.fins.zip mD.fin).flatMap fun fd =>
    (fd.1.places.zip fd.2).flatMap fun wd =>
      condVec C wd.1 ((((clearExp fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2).toNat) u

/-- `Σ_c v_c · monoU(us_c)`. -/
def combU (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → ℚ) : List PQ :=
  (List.range us.length).foldl (fun acc c => ladd acc (lscale (pC (v c)) (monoU n (us.getD c (0, 0)).1
    (us.getD c (0, 0)).2))) ((List.range n).map fun _ => 0)

/-- The negated multiplicities. -/
def negM (m : Mults) : Mults := ⟨m.fin.map (·.map (- ·)), m.inf.map (- ·)⟩

/-- The largest degree among a list of polynomials. -/
def maxDeg (l : List PQ) : ℕ := (l.map (·.natDegree)).foldl max 0

/-- **The inverse's coordinates** `u′` (of `a⁻¹·δ′`), solved over `ℚ` within the exact degree bounds
for `−D` (L-2 (c)): the coefficients of `prodCoords u u′ = δδ′·one`, a linear system in `u′`. -/
def invOf (C : Curve) (u : List PQ) (δ δ' : PQ) (dinf : ℤ) : Option (List PQ) :=
  let n := C.n
  let m := ((superF C).getD 0).natDegree
  let us' := unknowns n m δ'.natDegree (-dinf)
  let Ps : List (List PQ) := us'.map fun c => prodCoords n (mcPow C) u (monoU n c.1 c.2)
  let rhs := lscale (δ * δ') (mcPow C).one
  let D2 := max (Ps.foldl (fun a P => max a (maxDeg P)) 0) (maxDeg rhs)
  let rows := n * (D2 + 1)
  let A : Matrix (Fin rows) (Fin us'.length) ℚ := fun r c =>
    (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1))
  let b : Fin rows → ℚ := fun r => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))
  match solveF rows us'.length A b with
  | .inr _ => none
  | .inl x => some (combU n us' fun c => if h : c < us'.length then x ⟨c, h⟩ else 0)

/-- **M1-D13. The principality decision over `ℚ`** (`L(−D)` by linear algebra on the power basis;
the answer checked by `checkPrinP` against the zero divisor), returning a certificate or `none`. -/
def prinOf (C : Curve) (s : WSupp) (mD : Mults) : Option PCert :=
  let n := C.n
  let m := ((superF C).getD 0).natDegree
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip mD.fin).map fun fd => clearExp fd.1 fd.2
  let aexp' := (s.fins.zip (negM mD).fin).map fun fd => clearExp fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let dinf := mD.inf.getD 0 0
  let us := unknowns n m δ.natDegree dinf
  let rows := (condAll C s mD ((List.range n).map fun _ => 0)).length
  let cols : List (List ℚ) := us.map fun c => condAll C s mD (monoU n c.1 c.2)
  let A : Matrix (Fin rows) (Fin us.length) ℚ := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := combU n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOf C u δ δ' dinf with
    | none => none
    | some u' =>
      let pc : PCert := ⟨u, aexp, u', aexp'⟩
      if checkPrinP C s mD (Mults.zeroOn s) pc then some pc else none

end Risch.AlgC.M1
