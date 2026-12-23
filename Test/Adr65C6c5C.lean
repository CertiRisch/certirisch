import Risch.GC.C6c5.Defs
import Risch.GK.C6c7.Run

/-!
# ADR 0065 C6c-5: probes of the genus-≥-1 run (checklist items 2, 3, 5; rules 9, 9b); `integrateMC1` until its
removal (ADR 0065 §28.59), its port `integrateMC1K` at `ℚ` since (`mc1`)

The signed draft v2's probes (`~/scratch/adr65/c6c/d5/v2/ProbeTests.lean`, 34 `#guard`s, unchanged), run against
the built library (`Risch/GC/C6c5/Defs.lean`), split over four files so that each takes at most about 100 s alone
(the 300 s per-file limit, with a gate's parallel load roughly doubling times): `Test/Adr65C6c5.lean`,
`Test/Adr65C6c5B.lean`, `Test/Adr65C6c5C.lean`, `Test/Adr65C6c5D.lean`. The probe definitions are repeated in each
file.
This file has 7: the `Kᵢ` branch, the non-torsion residue-field probe `Ik` (`y² = x³ − 2`, `y/(x − 1)·dx`,
`Kᵢ = ℚ(i)`: coordinate orders 1 and 3, `N = 3`, `prinOfC` fails on the second coordinate, `rbBranchC1`'s
`notElementary` exit) and the run's `integral` answer on `y⁴ = x² + 1`, `dx/(x² + 1)`.

Negative control (scratch, not committed): two guards flipped give exactly two `#guard` errors.
-/

set_option autoImplicit false


/-! # Probes (checklist items 2, 3, 5; rules 9, 9b): the genus-≥-1 run (`mc1`) on real inputs -/

namespace C6c5Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.D5

/-- The genus-≥-1 run since the old ℚ run's retirement (ADR 0065 §28.59): `integrateMC1`'s port `integrateMC1K` at
`ℚ`, read back with `ofK` (the probes below called `integrateMC1`, removed with the old run). -/
def mc1 (inp : AlgInput) : AlgResult2 inp := Risch.AlgCK.ofK (Risch.GK.C6c.integrateMC1K (Risch.AlgCK.toK inp))

def X : PQ := CPolynomial.X
/-- `y² = x³ + 1` (genus 1; `(0, ±1)` have order 3). -/
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩
/-- `y² = x³ − 2` (genus 1, rank 1; `(3, ±5)` of infinite order). -/
def Cm : Curve := ⟨2, [-(X ^ 3) + 2, 0]⟩
/-- `y⁴ = x² + 1` (genus 1; `Bi ≠ Bs`, §28.27). -/
def Cq : Curve := ⟨4, [-(X ^ 2) - 1, 0, 0, 0]⟩
/-- `y² = x` (genus 0). -/
def C0 : Curve := ⟨2, [-X, 0]⟩

def Ie : AlgInput := ⟨Ce, [0, 1], X⟩
def Im : AlgInput := ⟨Cm, [0, 1], X - 3⟩
def Iq : AlgInput := ⟨Cq, [1, 0, 0, 0], X⟩
def Iq2 : AlgInput := ⟨Cq, [1, 0, 0, 0], X ^ 2 + 1⟩
def I0 : AlgInput := ⟨C0, [1, 0], X ^ 2 + 1⟩
def Iz : AlgInput := ⟨Ce, [0, 1], 0⟩

/-- The answer's kind: `0` integral, `1` notElementary, `2` refused. -/
def kind {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2

/-- The log blocks' constants of an integral answer (the `N` appears in the rational block's `g/(m·N)`). -/
def consts {inp : AlgInput} : AlgResult2 inp → List (List ℚ)
  | .integral a => a.blocks.map fun b => b.2.map fun e => (e.1.coeff 0)
  | _ => []

/-- The genus and whether `Bi = Bs`. -/
def info (inp : AlgInput) : Option (ℕ × Bool) :=
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept _ _ Bi mci δ, some (Bs, mcs) => some (C5c.genusC δ, decide (Bi.num = Bs.num ∧ Bi.den = Bs.den))
  | _, _ => none


open Risch.GC.C6c.Srch Risch.GC.C6c.Ord Risch.NumField in
/-- Probe-only replica of `ratBranchC1`'s order step: `(x_A, p, N)` (the base point's `x`, the searched prime, and
`ordAtC`'s answer), on the run's own data (`resDivC`, the pair `R2.finite C.atInf`, `ℚ(i)`). With `accPair := true`
the accepted pair `(Bi, mci)` is passed instead (the one-pair control, §28.27); `f` forges the multiplicities. -/
def stepQ (inp : AlgInput) (accPair : Bool := false) (f : Mults → Mults := id) : Option (ℕ × ℕ × Option ℕ) :=
  if hn : 2 ≤ inp.C.n then if hl : inp.C.low.length = inp.C.n then
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
    haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
    match C4.resDivC inp.C B mc (remC inp B mc), (if accPair then some (Bi, mci) else R2.finite inp.C.atInf) with
    | some (_, s, Δ), some (Bs, mcs) =>
      let m₁ := f (divMults (scaleOf Δ) Δ)
      if hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = true then
        let x := xASearch (P := Qi) inp.C hn hl hA
        let q := fibFacNF (P := Qi) inp.C (x : ℚ)
        if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then
          haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1
          let ι := (embOf q (C6a.flattenNF q) hfl).comp (algebraMap ℚ (NF Qi))
          haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_accept ι hA⟩
          let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)
          let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α
          let a := aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA
          if hbase : baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true then
            if hBs : Risch.GC.checkMaxAt inp.C.atInf Bs mcs = true then
            if hm : Risch.GC.K.checkMults s m₁ = true then
            if hdeg : degWK s m₁ = 0 then
            if hone : mc.one.length ≤ inp.C.n then
              let D' := Risch.GC.K.degOnePrimeNF (C6a.flatField (C6a.flattenNF q))
              let b := primeSearchC D' 1 ι C4.S inp.C hA s (Risch.GC.K.checkSupp_facts inp.C hcs) hBs m₁ hm hdeg
                hone xA yA a hbase
              some (x, (D'.find b 1).p, ordAtC D' ι C4.S inp.C hA s (Risch.GC.K.checkSupp_facts inp.C hcs) xA yA a
                hbase m₁)
            else none else none else none else none
          else none
        else none
      else none
    | _, _ => none
    else none
  | _ => none
  else none else none

/-- `prinOfC` on `k·m₁` over ℚ (the rational branch's last step, `k = 1..K`): `isSome` per `k`. -/
def prinAt (inp : AlgInput) (K : ℕ) : Option (List Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m₁ := divMults (scaleOf Δ) Δ
      some ((List.range K).map fun j =>
        let mN := Risch.AlgC.M1.Mults.smul ((j + 1 : ℕ) : ℤ) m₁
        (prinOfC inp.C B mc Bi δ (liftSuppC inp.C s (precNC inp.C B Bi δ s mN)) mN).isSome)
    | none => none
  | _ => none

/-- `rbAtC1` on factor `i` (behind the run's guards): `(isNoOrder, isNotPrin, N)`. -/
def rbN (inp : AlgInput) (i : ℕ) : Option (Bool × Bool × ℕ) :=
  if hn : 2 ≤ inp.C.n then if hl : inp.C.low.length = inp.C.n then if hd : inp.den ≠ 0 then
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      let r := rbAtC1 inp B mc Bi mci δ hA hn hl hd i
      some (r.isNoOrder, r.isNotPrin, r.NOf)
    else none
  | _ => none
  else none else none else none

/-- An invalid curve (`low` too short). -/
def Ibad : AlgInput := ⟨⟨2, [X]⟩, [0, 1], X⟩

end C6c5Probes

/-! (7, v2) The `Kᵢ` branch's `notPrin` exit (checklist item 5): `y² = x³ − 2`, `y/(x − 1)·dx` (residues ±i at
(1, ±i)), from the non-torsion residue-field probe `kineg/KiNegGuard.lean`. Factor 0 (`Kᵢ = ℚ(i)`, degree 2) has
coordinate orders 1 and 3 at their primes, `N = 3`, and `prinOfC` at `3·m_k` fails on the second coordinate: `notPrin`,
so `rbBranchC1` answers `notElementary` (independent screen `kineg/screen.py`). -/
namespace C6c5Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.D5

def Ik : AlgInput := ⟨Cm, [0, 1], X - 1⟩

/-- Which branch the genus-≥-1 run takes: `(resZeroC, resRatC, #resFactors, degrees)`. -/
def route (inp : AlgInput) : Option (Bool × Bool × List ℕ) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    some (C4.resZeroC inp.C B mc (remC inp B mc), C4.resRatC inp.C B mc (remC inp B mc),
      (C6a.resFactorsC inp.C B mc (remC inp B mc)).map (·.natDegree))
  | _ => none

#guard info Ik == some (1, true)
#guard route Ik == some (false, false, [2, 1])
#guard rbN Ik 0 == some (false, true, 1)
#guard rbN Ik 1 == some (false, false, 1)
#guard kind (mc1 Ik) == 1

open Risch.GC.C6c.D5 Risch.NumField Risch.GC.C6c.Ord Risch.GC.C6c.Srch in
open Risch.GC.K (degOnePrimeNF) in
/-- Probe-only copy of `rbFactorC1` returning its intermediate data: (the coordinates' degrees, `ordAtC` per
coordinate, `N` = their lcm, `prinOfC` at `N·m_k` `isSome` per coordinate). -/
def rbDiag (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (δ : List ℤ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)] : Option (List ℤ × List (Option ℕ) × ℕ × List Bool) :=
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  let P := C6a.resFieldC inp.C B mc (remC inp B mc) i
  haveI : Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK) := ⟨irreducible_bc_of_accept P hA⟩
  let CK := inp.C.baseChange (NF P)
  let BK : OrderBasis (NF P) := OrderBasis.bc B
  let mcK : MaxCert (NF P) := MaxCert.bc mc
  let BiK : OrderBasis (NF P) := OrderBasis.bc Bi
  match hr : C6a.resDivCK inp.C B mc (remC inp B mc) i with
  | none => none
  | some (m, s, mDs) =>
    let ds : List (ℕ × Mults) := mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
    let degs := ds.map fun gd => degWK s gd.2
    if ds.any (fun gd => degWK s gd.2 != 0) then some (degs, [], 0, [])
    else
      match hf : R2.finite inp.C.atInf with
      | none => none
      | some (Bs, mcs) =>
        let x := xASearch (P := P) inp.C hn hl hA
        let q := fibFacNF (P := P) inp.C (x : ℚ)
        if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then
          haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1
          let ι := embOf q (C6a.flattenNF q) hfl
          haveI : Fact (Irreducible (CM.mapC ι CK).toPolyK) := ⟨irr_mapC_bc_of_accept P ι hA⟩
          let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)
          let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α
          let a := aOfY (CM.mapC ι CK) (CM.mapB ι BK) xA yA
          if hbase : baseCheckC (CM.mapC ι CK) (CM.mapB ι BK) (CM.mapMC ι mcK) δ xA yA a = true then
          let Nks := ds.map fun gd =>
            ordAtC (degOnePrimeNF (C6a.flatField (C6a.flattenNF q))) ι (C4.F P).toIrrCert CK
              (checkAccept_runK P hA) s (suppFacts_runK hA hn hl hd i hi h2 hr hf) xA yA a hbase gd.2
          if Nks.all Option.isSome then
            let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
            let s' := liftSuppC CK s
              ((ds.map fun gd => precNC CK BK BiK δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).foldl max 0)
            let us := ds.map fun gd =>
              (prinOfC CK BK mcK BiK δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).map fun pc =>
                aeltOfBK inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
            some (degs, Nks, N, us.map Option.isSome)
          else some (degs, Nks, 0, [])
          else none
        else none


/-- `rbDiag` behind `rbAtC1`'s and the run's guards, on factor `i`. -/
def rbD (inp : AlgInput) (i : ℕ) : Option (List ℤ × List (Option ℕ) × ℕ × List Bool) :=
  if hn : 2 ≤ inp.C.n then if hl : inp.C.low.length = inp.C.n then if hd : inp.den ≠ 0 then
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
      if hi : i < Rs.length then
        if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ Risch.NumField.checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
          haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
          rbDiag inp B mc Bi mci δ hA hn hl hd i hi hc.1
        else none
      else none
    else none
  | _ => none
  else none else none else none

#guard rbD Ik 0 == some ([0, 0], [some 1, some 3], 3, [true, false])
end C6c5Probes

/-! Results. -/
namespace C6c5Probes
open Risch.GC.C6c.D5

-- (4) the `Kᵢ` branch, `y⁴ = x² + 1`, `dx/(x² + 1)` (residues ±1/(2i)): the run answers `integral`
#guard kind (mc1 Iq2) == 0

end C6c5Probes
