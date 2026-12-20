import Risch.GC.C6c5.Defs

/-!
# ADR 0065 C6c-5: probes of the genus-≥-1 run `integrateMC1` (checklist items 2, 3, 5; rules 9, 9b)

The signed draft v2's probes (`~/scratch/adr65/c6c/d5/v2/ProbeTests.lean`, 34 `#guard`s, unchanged), run against
the built library (`Risch/GC/C6c5/Defs.lean`). This file has 20 of them, the first of three (split for the 300 s per-file limit): v1's guards on `y² = x³ + 1` (torsion) and
`y² = x³ − 2`, `y/(x − 3)·dx` (non-torsion), the degenerate and refusing inputs, the forged multiplicities, and the
collision case (`y² = x³ + x − 25`, `dx/x`: conjugate places over `ℚ(i)` colliding at 5; the gate refuses at 5 and
passes at 13). `Test/Adr65C6c5B.lean` has the two pairs at infinity and the non-torsion residue-field probe `Ik`,
`Test/Adr65C6c5C.lean` the `Kᵢ` branch on `y⁴ = x² + 1`, `dx/(x² + 1)`.
The probe definitions are repeated in each file.

Negative control (scratch, not committed): two guards flipped give exactly two `#guard` errors.
-/

set_option autoImplicit false


/-! # Probes (checklist items 2, 3, 5; rules 9, 9b): the run `integrateMC1` on real inputs -/

namespace C6c5Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.D5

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

/-! Results. -/
namespace C6c5Probes
open Risch.GC.C6c.D5

-- (1) genus-1 torsion, `y² = x³ + 1`, `y/x·dx` (ℚ residues, base point through ℚ(i) at x = 0): the prime is 5,
-- the order 3; the run answers `integral` with the block constant `g/(m·N) = 1/3`
-- (∫ y/x dx = (2/3)·y + (1/3)·log((y − 1)/(y + 1)))
#guard stepQ Ie == some (0, 5, some 3)
#guard kind (integrateMC1 Ie) == 0
#guard consts (integrateMC1 Ie) == [[1 / 3]]
-- `prinOfC` on k·m₁, k = 1, 2, 3: only k = 3 is principal (the order is exactly 3; rule 9b: N − 1 is refused)
#guard prinAt Ie 4 == some [false, false, true, false]
-- (2) genus-1 non-torsion, `y² = x³ − 2`, `y/(x − 3)·dx`: K′ = ℚ(i, √2), prime 17, order 9 there (independent
-- Python: 2·(3, 5) has order 9 in E(𝔽₁₇), #E = 18); `prinOfC` at 9·m₁ fails, the run answers `notElementary`
#guard stepQ Im == some (0, 17, some 9)
#guard kind (integrateMC1 Im) == 1
-- equal bases: the two pairs agree
#guard info Ie == some (1, true)
#guard stepQ Ie (accPair := true) == some (0, 5, some 3)
-- (5) degenerate and refusing inputs: genus 0 (`y² = x`, `dx/(x² + 1)`) is refused by `integrateMC1` and answered
-- by `integrateMC0`; genus 1 is refused by `integrateMC0`; `den = 0` and an invalid curve are refused
#guard kind (integrateMC1 I0) == 2
#guard kind (Risch.GC.C6c.integrateMC0 I0) == 0
#guard kind (Risch.GC.C6c.integrateMC0 Ie) == 2
#guard kind (integrateMC1 Iz) == 2
#guard kind (integrateMC1 Ibad) == 2
-- (6) forged multiplicities: a divisor of nonzero degree (negative multiplicities dropped) is refused by the
-- coordinate guards before any search (in the run the degree gate answers first); the zero divisor has order 1
#guard stepQ Ie (f := fun m => ⟨m.fin.map (·.map fun a => max a 0), m.inf⟩) == none
#guard stepQ Ie (f := fun m => Risch.AlgC.M1.Mults.smul 0 m) == some (0, 5, some 1)

end C6c5Probes

/-!
## (8, v2) Checklist item 2, the collision case (from the S8 design check, `s8/Collision.lean`): conjugate places
colliding at a prime, and the gate refusing it

`y² = x³ + x − 25` (genus 1; `x³ + x` is squarefree mod 5, so the curve has good reduction at 5), integrand `dx/x`
(residue 1 at the places over `x = 0`, `−2` at infinity; ∫ = log x). Over `ℚ` the fibre `x = 0` is one place `P₀`
of degree 2 (`y² + 25`, `−25` not a square). Over `K' = ℚ(i)` it splits into `(0, 5i)` and `(0, −5i)`; at the
degree-one prime of `ℚ(i)` over 5 with `i ↦ 2` (or 3) both reduce to `(0, 0)`: two conjugate places, one reduced
point. The gate at the restricted prime (5 over `ℚ`) must refuse, and does; at 13 (`5i ↦ ±25 ≡ ∓1`, distinct
reductions) it passes.
-/

namespace S8Coll

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.C6c.Ord Risch.GC.C6c

def X : PQ := CPolynomial.X
/-- `y² = x³ + x − 25`. -/
def Cc : Curve := ⟨2, [-(X ^ 3) - X + 25, 0]⟩
/-- `dx/x`. -/
def Ic : AlgInput := ⟨Cc, [1, 0], X⟩

/-- The run's own data for the gate: `(genus, the gate's conjuncts at the ℚ-prime `find b 1`)`, conjuncts in
`redGateC`'s order: `p ≠ 2`, `p ∤ n`, `goodRedCK`, `intSuppC`, then (behind `redAll`) `mc0.one` length,
`checkSuppK irrZp` on the reduced support, `checkMults`, `deg = 0`; and the whole gate. -/
def gateParts (inp : AlgInput) (b : ℕ) : Option (ℕ × ℕ × List Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
    haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
    match C4.resDivC inp.C B mc (remC inp B mc), R2.finite inp.C.atInf with
    | some (_, s, Δ), some (Bs, mcs) =>
      let m := divMults (scaleOf Δ) Δ
      let R := Risch.GC.K.degOnePrimeQ.find b 1
      haveI : Fact R.p.Prime := ⟨Risch.GC.K.degOnePrimeQ.prime b 1⟩
      let pre := [R.p != 2, inp.C.n % R.p != 0, Risch.GC.C6.goodRedCK R inp.C B mc Bi mci δ, intSuppC R s]
      let post := match redAll R inp.C B mc Bi mci Bs mcs with
        | some (C0, B0, mc0, _, _, Bs0, mcs0) =>
          let sm := redSuppC R C0.n mc0 mcs0 s m
          [decide (mc0.one.length ≤ C0.n), Risch.GC.K.checkSuppK (irrZp R.p) C0 B0 mc0 Bs0 mcs0 sm.1,
            Risch.GC.K.checkMults sm.1 sm.2, degWK sm.1 sm.2 == 0]
        | none => []
      some (Risch.GC.C5c.genusC δ, R.p, pre ++ post, redGateC R inp.C B mc Bi mci Bs mcs δ s m)
    | _, _ => none
    else none
  | _ => none

/-- The support: the finite fibres' `π` (as coefficient lists) and, per place, the residue polynomial `μ`. -/
def suppInfo (inp : AlgInput) : Option (List (List ℚ × List (List ℚ)) × List ℤ × List (List ℤ)) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
    haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := divMults (scaleOf Δ) Δ
      some (s.fins.map (fun fw => ((List.range (fw.π.natDegree + 1)).map fw.π.coeff,
        fw.places.map fun w => (List.range (w.μ.natDegree + 1)).map w.μ.coeff)), m.inf, m.fin)
    | none => none
    else none
  | _ => none

end S8Coll

namespace S8Coll

-- the collision itself, by hand: in ℚ(i) at the prime over 5 with i ↦ 2 (2² = −1 mod 5), 5i ↦ 0 and −5i ↦ 0
#guard ((2 : ZMod 5) ^ 2 = -1) && ((5 : ZMod 5) * 2 = 0) && ((-5 : ZMod 5) * 2 = 0)
-- at 13 with i ↦ 5 (5² = −1 mod 13): 5i ↦ 25 ≡ −1 and −5i ↦ 1, distinct
#guard ((5 : ZMod 13) ^ 2 = -1) && ((5 : ZMod 13) * 5 = -1) && ((-5 : ZMod 13) * 5 = 1)

#guard suppInfo Ic == some ([([0, 1], [[25, 0, 1]]), ([-25, 1, 0, 1], [[-25, 1, 0, 1]])], [-2], [[1], [0]])
-- the gate at p = 5 (b = 4) refuses: `intSuppC` fails, `redAll` is not reached
#guard gateParts Ic 4 == some (1, 5, [true, true, true, false], false)
-- at p = 13 (b = 12) all eight conjuncts pass, and the gate
#guard gateParts Ic 12 == some (1, 13, [true, true, true, true, true, true, true, true], true)

end S8Coll
