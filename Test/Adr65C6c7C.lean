import Risch.GC.C6c7.Main
import Risch.GC.C6c7.InSC

/-!
# ADR 0065 C6c-7: probes of the run `integrateMC` (checklist items 2, 3, 5, 11; rules 9, 9b)

The signed draft v1's probes (`~/scratch/adr65/c6c/d7/ProbeTests.lean`, `ProbeTestsB.lean`, `ProbeTestsC.lean`,
40 `#guard`s, unchanged), run against the built library (`Risch/GC/C6c7/`), split over three files as in the draft so
that each takes at most about 110 s alone (the 300 s per-file limit, with a gate's parallel load roughly doubling
times): `Test/Adr65C6c7.lean`, `Test/Adr65C6c7B.lean`, `Test/Adr65C6c7C.lean`.
This file has 1: the non-torsion residue-field input `y/(x + 1)` on `y³ − y = x²` (`notElementary`).
-/

set_option autoImplicit false

/-! # Probes C: genus 1 outside K1 and class P, a non-torsion residue-field input (`notElementary`) -/

namespace C6c7ProbesC
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c7

def X : PQ := CPolynomial.X
def kind {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2
def Cb : Curve := ⟨3, [-(X ^ 2), -1, 0]⟩

def Ib6 : AlgInput := ⟨Cb, [0, 1, 0], X + 1⟩        -- y/(x + 1): residues y(P) over the cubic y³ − y − 1

#guard kind (integrateMC Ib6) == 1

end C6c7ProbesC
