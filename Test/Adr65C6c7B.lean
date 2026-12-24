import Risch.GC.C6c7.Main
import Risch.GC.C6c7.InSC

/-!
# ADR 0065 C6c-7: probes of the run `integrateMC` (checklist items 2, 3, 5, 11; rules 9, 9b)

The signed draft v1's probes (`~/scratch/adr65/c6c/d7/ProbeTests.lean`, `ProbeTestsB.lean`, `ProbeTestsC.lean`,
40 `#guard`s, unchanged), run against the built library (`Risch/GC/C6c7/`), split over three files as in the draft so
that each takes at most about 110 s alone (the 300 s per-file limit, with a gate's parallel load roughly doubling
times): `Test/Adr65C6c7.lean`, `Test/Adr65C6c7B.lean`, `Test/Adr65C6c7C.lean`.
This file has 3: the log part through the genus-≥-1 run (`integrateMC1` until removed in ADR 0065 §28.59) on `y³ − y = x²` (rational residues, the torsion case
`y/x`, the `Kᵢ` branch).
-/

set_option autoImplicit false

/-! # Probes B: genus 1 outside K1 and class P, the log part through the genus-≥-1 run (rational residues; `Kᵢ`) -/

namespace C6c7ProbesB
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c7

def X : PQ := CPolynomial.X
def kind {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2
/-- Per block: `μ`'s coefficients and the constants' constant terms. -/
def consts {inp : AlgInput} : AlgResult2 inp → List (List ℚ × List ℚ)
  | .integral a => a.blocks.map fun b => ((List.range (b.1.natDegree + 1)).map b.1.coeff, b.2.map fun e => (e.1.coeff 0))
  | _ => []
def Cb : Curve := ⟨3, [-(X ^ 2), -1, 0]⟩

def Ib3 : AlgInput := ⟨Cb, [1, 0, 0], X⟩            -- dx/x: rational residues
def Ib4 : AlgInput := ⟨Cb, [0, 1, 0], X⟩            -- y/x: residues 0, 1, −1 over x = 0 (torsion)
def Ib7 : AlgInput := ⟨Cb, [1, 0, 0], X ^ 2 + 1⟩     -- residues over x = ±i (the `Kᵢ` branch)

#guard consts (integrateMC Ib3) == [([0, 1], [1])]           -- log x
#guard consts (integrateMC Ib4) == [([0, 1], [1 / 2])]       -- g/(m·N) = 1/2: a multiple 2·D is principal
#guard consts (integrateMC Ib7) == [([1 / 4, 0, 1], [0, 0])] -- one block over z² + 1/4 (the `Kᵢ` branch)

end C6c7ProbesB
