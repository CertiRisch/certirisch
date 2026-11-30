import Risch.AlgC.M2.RB.PsiOf

/-!
# ADR 0058 part B, stage B2: the signed statements, machine-checked

Stage B2's texts of ADR 0058 part B v3's Appendix A (signed off 2026-11-30), as signed: B.4 (M2-D10
`resFactors`, M2-S7c; `avgOver`, M2-S8a/b, the sanity texts, M2-S10a, M2-S11) and B.5 (`coordAt`,
`psiAt`, M2-D11 `reconE`, M2-S12; the trace equations `psGen`, `psiBlockNF`, `psiBlockQ`, `psiBlock`,
M2-D11b `psiSystem`, `psiOfVec`, `psiVec`, M2-D11c `checkPsi`, `linCols`, M2-D11d `psiOf`; M2-S12a/b/c).
**`psiOf`'s body is the one amended at B2** (the lead's choice, 2026-11-30: the verified
`Risch.Linear.solveArr` for the draft's `solveQ`, which is gone); its header is the signed one. Each of
the theorem copies is proved by the repository lemma of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`; each definition copy is
`rfl`-equal to the repository's. Docstrings are not compared. Negative control:
`scripts/test_adr58bb2_statements.py`.
-/

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"



set_option linter.unusedVariables false
set_option autoImplicit false

namespace Adr58BB2Statements

open Risch CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

def c_resFactors (inp : AlgInput) : List PQ :=
  (factorQ (resPoly (upper (red inp)))).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1
example : @c_resFactors = @Risch.AlgC.M2.resFactors := rfl

section S_avgOver
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
noncomputable def c_avgOver (ρ v : Ck) : Ck :=
  (-((minpoly (IntermediateField.adjoin ℚ {ρ}) v).nextCoeff : Ck)) /
    ((minpoly (IntermediateField.adjoin ℚ {ρ}) v).natDegree : Ck)
example : @c_avgOver = @Risch.AlgC.M2.avgOver := rfl
end S_avgOver

section S_coordAt
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
noncomputable def c_coordAt (d : ℕ) (ρ w : Ck) (k : ℕ) : ℚ :=
  open Classical in
  if h : ∃ a : Fin d → ℚ, w = ∑ j, (a j : Ck) * ρ ^ (j : ℕ) then
    if hk : k < d then Classical.choose h ⟨k, hk⟩ else 0
  else 0
example : @c_coordAt = @Risch.AlgC.M2.coordAt := rfl
end S_coordAt

section S_psiAt
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
noncomputable def c_psiAt (c : List PQ) (d : ℕ) (ρ w : Ck) : Ck :=
  ∑ k ∈ Finset.range d, cval ρ (c.getD k 0) * (coordAt d ρ w k : Ck)
example : @c_psiAt = @Risch.AlgC.M2.psiAt := rfl
end S_psiAt

section S_reconE
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
noncomputable def c_reconE (Rs : List PQ) (cs : List (List PQ)) (v : Ck) : Ck :=
  ∑ i ∈ Finset.range Rs.length,
    ∑ ρ ∈ rootsZ Ck (Rs.getD i 0), psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v)
example : @c_reconE = @Risch.AlgC.M2.reconE := rfl
end S_reconE

def c_psGen {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d N : ℕ) : Array R :=
  Id.run do
  let mut p : Array R := #[]
  for m in [0:N] do
    if m = 0 then p := p.push (cast d) else
    let mut s : R := 0
    for k in [1:(min (m - 1) d) + 1] do
      s := s + a[d - k]! * p[m - k]!
    if m ≤ d then s := s + cast m * a[d - m]!
    p := p.push (-s)
  return p
example : @c_psGen = @Risch.AlgC.M2.psGen := rfl

def c_psiBlockNF (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (Ri Rj : PQ) : Array (Array ℚ) :=
  Id.run do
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
example : @c_psiBlockNF = @Risch.AlgC.M2.psiBlockNF := rfl

def c_psiBlockQ (Rj : PQ) : Array (Array ℚ) :=
  let dj := Rj.natDegree
  let a := ((List.range (dj + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray
  let pi := -(a[dj - 1]!) / (dj : ℚ)
  let ts := psGen id a dj dj
  #[(List.range dj).toArray.map fun l => pi * ts[l]!]
example : @c_psiBlockQ = @Risch.AlgC.M2.psiBlockQ := rfl

def c_psiBlock (F : FactorDeliverable) (Ri Rj : PQ) : Array (Array ℚ) :=
  if Ri.natDegree ≤ 1 then psiBlockQ Rj else
  if h : 2 ≤ Ri.natDegree ∧ checkIrrZ Ri (zcertOf Ri) = true then
    haveI := fact_irreducible_of_checkIrrZ Ri h.1 (zcertOf Ri) h.2
    psiBlockNF F (nfParams Ri h.1) Ri Rj
  else #[]
example : @c_psiBlock = @Risch.AlgC.M2.psiBlock := rfl

def c_psiSystem (F : FactorDeliverable) (Rs : List PQ) : Array (Array ℚ) × Array ℚ :=
  Id.run do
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
example : @c_psiSystem = @Risch.AlgC.M2.psiSystem := rfl

def c_psiOfVec (Rs : List PQ) (x : Array ℚ) : List (List PQ) :=
  let ds := Rs.map (·.natDegree)
  (List.range Rs.length).map fun i =>
    let off := ((ds.take i).map fun d => d * d).sum
    let di := ds.getD i 0
    (List.range di).map fun k =>
      ((List.range di).map fun m => pC (x.getD (off + m * di + k) 0) * pX ^ m).sum
example : @c_psiOfVec = @Risch.AlgC.M2.psiOfVec := rfl

def c_psiVec (Rs : List PQ) (cs : List (List PQ)) : Array ℚ :=
  let ds := Rs.map (·.natDegree)
  ((List.range Rs.length).flatMap fun i =>
    let di := ds.getD i 0
    (List.range (di * di)).map fun mk => ((cs.getD i []).getD (mk % di) 0).coeff (mk / di)).toArray
example : @c_psiVec = @Risch.AlgC.M2.psiVec := rfl

def c_checkPsi (F : FactorDeliverable) (Rs : List PQ) (cs : List (List PQ)) : Bool :=
  let sys := psiSystem F Rs
  let x := psiVec Rs cs
  cs.length == Rs.length &&
  (!(Rs.any fun R => decide (2 ≤ R.natDegree)) ||
    (List.range Rs.length).all fun i => decide (2 ≤ (Rs.getD i 0).natDegree) || (cs.getD i []).all (· == 0)) &&
  (List.range Rs.length).all (fun i => (cs.getD i []).length == (Rs.getD i 0).natDegree &&
    (cs.getD i []).all fun c => decide (c.natDegree < (Rs.getD i 0).natDegree)) &&
  (List.range sys.1.size).all fun r =>
    ((List.range x.size).map fun c => (sys.1.getD r #[]).getD c 0 * x.getD c 0).sum == sys.2.getD r 0
example : @c_checkPsi = @Risch.AlgC.M2.checkPsi := rfl

def c_linCols (Rs : List PQ) : List ℕ :=
  let ds := Rs.map (·.natDegree)
  ((List.range Rs.length).filter fun i => ds.getD i 0 == 1).map fun i => ((ds.take i).map fun d => d * d).sum
example : @c_linCols = @Risch.AlgC.M2.linCols := rfl

def c_psiOf (F : FactorDeliverable) (Rs : List PQ) : Option (List (List PQ)) :=
  let sys := psiSystem F Rs
  let nc := ((Rs.map (·.natDegree)).map fun d => d * d).sum
  let zs := if Rs.any (fun R => decide (2 ≤ R.natDegree)) then linCols Rs else []
  let A := sys.1.map fun row => (List.range row.size).toArray.map fun c =>
    if zs.contains c then 0 else row.getD c 0
  match Risch.Linear.solveArr sys.1.size nc A sys.2 with
  | .inl x => some (psiOfVec Rs ((List.range nc).toArray.map fun c => if zs.contains c then 0 else x.getD c 0))
  | .inr _ => none
example : @c_psiOf = @Risch.AlgC.M2.psiOf := rfl

theorem resFactors_spec (inp : AlgInput) (h : superM1 inp.C = true) (hd : inp.den ≠ 0) (hR : isMonoZ (resPoly (upper (red inp))) = false) : (resFactors inp).Nodup ∧ ∀ Ri ∈ resFactors inp, (CPolynomial.toPoly Ri).Monic ∧ Irreducible (CPolynomial.toPoly Ri) ∧ 1 ≤ Ri.natDegree ∧ ∀ {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (ρ : Ck), cval ρ Ri = 0 → cval ρ (resPoly (upper (red inp))) = 0 :=
  _root_.Risch.AlgC.M2.resFactors_spec inp h hd hR
example : type_of% @Adr58BB2Statements.resFactors_spec = type_of% @_root_.Risch.AlgC.M2.resFactors_spec := rfl
#same_binders Adr58BB2Statements.resFactors_spec Risch.AlgC.M2.resFactors_spec

section S_avgOver_add
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
theorem avgOver_add (ρ v w : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v) (hw : IsAlgebraic ℚ w) : avgOver ρ (v + w) = avgOver ρ v + avgOver ρ w :=
  _root_.Risch.AlgC.M2.avgOver_add ρ v w hρ hv hw
example : type_of% @Adr58BB2Statements.avgOver_add = type_of% @_root_.Risch.AlgC.M2.avgOver_add := rfl
#same_binders Adr58BB2Statements.avgOver_add Risch.AlgC.M2.avgOver_add
end S_avgOver_add

section S_avgOver_smul
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
theorem avgOver_smul (ρ v : Ck) (q : ℚ) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v) : avgOver ρ ((q : Ck) * v) = (q : Ck) * avgOver ρ v :=
  _root_.Risch.AlgC.M2.avgOver_smul ρ v q hρ hv
example : type_of% @Adr58BB2Statements.avgOver_smul = type_of% @_root_.Risch.AlgC.M2.avgOver_smul := rfl
#same_binders Adr58BB2Statements.avgOver_smul Risch.AlgC.M2.avgOver_smul
end S_avgOver_smul

section S_avgOver_map
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
theorem avgOver_map (σ : Ck ≃+* Ck) (ρ v : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v) : avgOver (σ ρ) (σ v) = σ (avgOver ρ v) :=
  _root_.Risch.AlgC.M2.avgOver_map σ ρ v hρ hv
example : type_of% @Adr58BB2Statements.avgOver_map = type_of% @_root_.Risch.AlgC.M2.avgOver_map := rfl
#same_binders Adr58BB2Statements.avgOver_map Risch.AlgC.M2.avgOver_map
end S_avgOver_map

section S_avgOver_rat
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
theorem avgOver_rat (ρ : Ck) (r : ℚ) : avgOver ρ (r : Ck) = r :=
  _root_.Risch.AlgC.M2.avgOver_rat ρ r
example : type_of% @Adr58BB2Statements.avgOver_rat = type_of% @_root_.Risch.AlgC.M2.avgOver_rat := rfl
#same_binders Adr58BB2Statements.avgOver_rat Risch.AlgC.M2.avgOver_rat
end S_avgOver_rat

section S_avgOver_self
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
theorem avgOver_self (ρ v : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : v ∈ IntermediateField.adjoin ℚ {ρ}) : avgOver ρ v = v :=
  _root_.Risch.AlgC.M2.avgOver_self ρ v hρ hv
example : type_of% @Adr58BB2Statements.avgOver_self = type_of% @_root_.Risch.AlgC.M2.avgOver_self := rfl
#same_binders Adr58BB2Statements.avgOver_self Risch.AlgC.M2.avgOver_self
end S_avgOver_self

section S_avgOver_zero_sqrt2
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
theorem avgOver_zero_sqrt2 (s : Ck) (hs : s ^ 2 = 2) : avgOver 0 s = 0 :=
  _root_.Risch.AlgC.M2.avgOver_zero_sqrt2 s hs
example : type_of% @Adr58BB2Statements.avgOver_zero_sqrt2 = type_of% @_root_.Risch.AlgC.M2.avgOver_zero_sqrt2 := rfl
#same_binders Adr58BB2Statements.avgOver_zero_sqrt2 Risch.AlgC.M2.avgOver_zero_sqrt2
end S_avgOver_zero_sqrt2

section S_avgOver_separates
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
theorem avgOver_separates (Rs : List PQ) (hRs : ∀ R ∈ Rs, CPolynomial.toPoly R ≠ 0) (v : Ck) (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck))) (h0 : ∀ R ∈ Rs, ∀ ρ ∈ rootsZ Ck R, avgOver ρ v = 0) : v = 0 :=
  _root_.Risch.AlgC.M2.avgOver_separates Rs hRs v hv h0
example : type_of% @Adr58BB2Statements.avgOver_separates = type_of% @_root_.Risch.AlgC.M2.avgOver_separates := rfl
#same_binders Adr58BB2Statements.avgOver_separates Risch.AlgC.M2.avgOver_separates
end S_avgOver_separates

section S_avgOver_mem
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
theorem avgOver_mem (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (τ : NF P →+* Ck) (v : Ck) (hv : IsAlgebraic ℚ v) : ∃ a : NF P, τ a = avgOver (τ NF.gen) v :=
  _root_.Risch.AlgC.M2.avgOver_mem P τ v hv
example : type_of% @Adr58BB2Statements.avgOver_mem = type_of% @_root_.Risch.AlgC.M2.avgOver_mem := rfl
#same_binders Adr58BB2Statements.avgOver_mem Risch.AlgC.M2.avgOver_mem
end S_avgOver_mem

section S_exists_recon
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
theorem exists_recon (Rs : List PQ) (hnd : Rs.Nodup) (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R)) (hnl : ∃ R ∈ Rs, 2 ≤ R.natDegree) : ∃ cs : List (List PQ), cs.length = Rs.length ∧ (∀ i < Rs.length, (cs.getD i []).length = (Rs.getD i 0).natDegree) ∧ (∀ i < Rs.length, (Rs.getD i 0).natDegree = 1 → ∀ c ∈ cs.getD i [], c = 0) ∧ ∀ v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)), reconE Rs cs v = v :=
  _root_.Risch.AlgC.M2.exists_recon Rs hnd hRs hnl
example : type_of% @Adr58BB2Statements.exists_recon = type_of% @_root_.Risch.AlgC.M2.exists_recon := rfl
#same_binders Adr58BB2Statements.exists_recon Risch.AlgC.M2.exists_recon
end S_exists_recon

theorem checkPsi_sound (F : FactorDeliverable) (Rs : List PQ) (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R)) (cs : List (List PQ)) (hc : checkPsi F Rs cs = true) {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (v : Ck) (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck))) : reconE Rs cs v = v :=
  _root_.Risch.AlgC.M2.checkPsi_sound F Rs hRs cs hc v hv
example : type_of% @Adr58BB2Statements.checkPsi_sound = type_of% @_root_.Risch.AlgC.M2.checkPsi_sound := rfl
#same_binders Adr58BB2Statements.checkPsi_sound Risch.AlgC.M2.checkPsi_sound

theorem checkPsi_linear_zero (F : FactorDeliverable) (Rs : List PQ) (cs : List (List PQ)) (hc : checkPsi F Rs cs = true) (hnl : ∃ R ∈ Rs, 2 ≤ R.natDegree) (i : ℕ) (hi : i < Rs.length) (h1 : (Rs.getD i 0).natDegree = 1) {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (ρ w : Ck) : psiAt (cs.getD i []) 1 ρ w = 0 :=
  _root_.Risch.AlgC.M2.checkPsi_linear_zero F Rs cs hc hnl i hi h1 ρ w
example : type_of% @Adr58BB2Statements.checkPsi_linear_zero = type_of% @_root_.Risch.AlgC.M2.checkPsi_linear_zero := rfl
#same_binders Adr58BB2Statements.checkPsi_linear_zero Risch.AlgC.M2.checkPsi_linear_zero

theorem psiOf_spec (F : FactorDeliverable) (Rs : List PQ) (hnd : Rs.Nodup) (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R)) : ∃ cs, psiOf F Rs = some cs ∧ checkPsi F Rs cs = true :=
  _root_.Risch.AlgC.M2.psiOf_spec F Rs hnd hRs
example : type_of% @Adr58BB2Statements.psiOf_spec = type_of% @_root_.Risch.AlgC.M2.psiOf_spec := rfl
#same_binders Adr58BB2Statements.psiOf_spec Risch.AlgC.M2.psiOf_spec

end Adr58BB2Statements
