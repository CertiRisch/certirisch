import Risch.GC.C6c7.Main
import Risch.GC.C6c7.InSC

/-!
# ADR 0065 C6c-7: probes of the run `integrateMC` (checklist items 2, 3, 5, 11; rules 9, 9b)

The signed draft v1's probes (`~/scratch/adr65/c6c/d7/ProbeTests.lean`, `ProbeTestsB.lean`, `ProbeTestsC.lean`,
40 `#guard`s, unchanged), run against the built library (`Risch/GC/C6c7/`), split over three files as in the draft so
that each takes at most about 110 s alone (the 300 s per-file limit, with a gate's parallel load roughly doubling
times): `Test/Adr65C6c7.lean`, `Test/Adr65C6c7B.lean`, `Test/Adr65C6c7C.lean`.
This file has the draft's 36 fast probes: classes and scope (R1, through `inSCB`), genus 0 through
`integrateMC0`, genus 1 outside K1 and class P through the genus-≥-1 run (`integrateMC1` until removed in ADR 0065 §28.59; `mc1` since), K1 through milestone 3, class P through
milestone 4, K1 ∩ class P (milestone 3 first, with the paired `≠` guards), refusals, and C7a's switch (item 11).

Negative control (scratch, not committed): two guards flipped give exactly two `#guard` errors.
-/

set_option autoImplicit false

/-! # Probes (R2 of `CompleteOn`'s sign-off rules; checklist items 2, 3, 5, 11): `integrateMC` on real inputs

Fast file (≲ 110 s alone). Genus 0 through `integrateMC0`; genus 1 outside K1 and class P through the genus-≥-1 run (`integrateMC1` until removed in ADR 0065 §28.59; `mc1` since)
(C4b exits); K1 through milestone 3; class P through milestone 4; K1 ∩ class P (milestone 3 first); refusals;
C7a's switch (item 11). The slow genus-1 log-part exits are in `ProbeTestsB.lean` and `ProbeTestsC.lean`. -/

namespace C6c7Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c7

def X : PQ := CPolynomial.X
def pq (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff
abbrev AD := List (List (List ℚ)) × List (List ℚ)
def ae (e : AElt) : AD := (e.num.map (·.map pq), e.den.map pq)
/-- The genus-≥-1 run since the old ℚ run's retirement (ADR 0065 §28.59): `integrateMC1`'s port `integrateMC1K` at
`ℚ`, read back with `ofK` (the probes below called `integrateMC1`, removed with the old run). -/
def mc1 (inp : AlgInput) : AlgResult2 inp := Risch.AlgCK.ofK (Risch.GK.C6c.integrateMC1K (Risch.AlgCK.toK inp))

/-- An answer as data (for comparing two runs' answers). -/
def dat {inp : AlgInput} : AlgResult2 inp → String
  | .integral a => s!"int {repr (ae a.v, a.blocks.map fun b => (pq b.1, b.2.map fun cu => (pq cu.1, ae cu.2)))}"
  | .notElementary => "notElem"
  | .refused w => s!"ref {repr w}"
/-- `0` integral, `1` notElementary, `2` refused. -/
def kind {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2
def refWhy {inp : AlgInput} : AlgResult2 inp → Option AlgRefuse
  | .refused w => some w
  | _ => none
/-- Which classes take the curve: (milestone 2's, K1, class P, genus). -/
def cls (C : Curve) : Bool × Bool × Bool × ℕ :=
  (Risch.AlgC.M1.superM1 C, Risch.AlgC.M3.kumIn C, Risch.AlgC.M4.classPB C, genusMC ⟨C, [1], 1⟩)

/-- `y² = x` (genus 0). -/
def Cy : Curve := ⟨2, [-X, 0]⟩
/-- The node `y² + x²(1 + x) = 0` (genus 0). -/
def Cn : Curve := ⟨2, [X ^ 2 + X ^ 3, 0]⟩
/-- `y² = −x² − 1` (genus 0, no rational point). -/
def Cc : Curve := ⟨2, [X ^ 2 + 1, 0]⟩
/-- `y³ − y − x² = 0`: genus 1, not milestone 2's class, not K1, not class P (`F_n(1, Y) = Y³`). -/
def Cb : Curve := ⟨3, [-(X ^ 2), -1, 0]⟩
/-- `y² = x³ + 1` (K1, genus 1). -/
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩
/-- `y³ + x·y + x³ + 1 = 0` (class P, not K1, genus 1). -/
def Cp : Curve := ⟨3, [X ^ 3 + 1, X, 0]⟩
/-- `y³ + x³ = 1` (K1 and class P, genus 1). -/
def Cf : Curve := ⟨3, [X ^ 3 - 1, 0, 0]⟩
/-- `y² − x²`: reducible over `ℚ(x)` (not `Valid`). -/
def Cr : Curve := ⟨2, [-(X ^ 2), 0]⟩
/-- `y² + x²`: irreducible over `ℚ(x)`, not absolutely irreducible (`Valid`, not `SC`). -/
def Ci : Curve := ⟨2, [X ^ 2, 0]⟩

def I1 : AlgInput := ⟨Cy, [1], X ^ 2 + 1⟩                                   -- (i/2)·log((x+i)/(x−i))
def In : AlgInput := ⟨Cn, [0, 1], X ^ 2⟩
def Icc : AlgInput := ⟨Cc, [0, 1], X ^ 2 + 1⟩
def Ib1 : AlgInput := ⟨Cb, [8 * X, 18 * X ^ 3, -12 * X], 27 * X ^ 4 - 4⟩   -- y′ (C4b, integral)
def Ib2 : AlgInput := ⟨Cb, [4, 9 * X ^ 2, -6], 27 * X ^ 4 - 4⟩              -- dx/(3y² − 1), first kind
def Ie : AlgInput := ⟨Ce, [0, 1], X⟩
def Ie2 : AlgInput := ⟨Ce, [0, 1], X ^ 3 + 1⟩                             -- dx/y, first kind
def Ip1 : AlgInput := ⟨Cp, [1, 0, 0], X⟩
def Ip3 : AlgInput := ⟨Cp, [0, 1, 0], 1⟩
def If1 : AlgInput := ⟨Cf, [1, 0, 0], X⟩

/-! ## (1) Classes and scope (R1: valid inputs in `SC`, exhibited through `SC_of_inSCB`) -/
#guard cls Cy == (false, false, false, 0)
#guard cls Cb == (false, false, false, 1)
#guard cls Cp == (false, false, true, 1)
#guard cls Cf == (false, true, true, 1)
#guard cls Ce == (true, true, false, 1)
#guard inSCB I1 && inSCB In && inSCB Icc
#guard inSCB Ib1 && inSCB Ie && inSCB Ip1 && inSCB If1
#guard !inSCB ⟨Ci, [1], X⟩ && !inSCB ⟨Cr, [1], X⟩ && !inSCB ⟨Cb, [1], 0⟩

/-! ## (2) Genus 0: `integrateMC0` (milestones 3 and 4 refuse) -/
#guard kind (integrateMC I1) == 0
#guard dat (integrateMC I1) == dat (integrateMC0 I1)
#guard kind (Risch.AlgC.M3.integrateM3 I1) == 2 && kind (Risch.AlgC.M4.P8.integrateM4 I1) == 2
#guard kind (integrateMC In) == 0
#guard kind (integrateMC Icc) == 0

/-! ## (3) Genus 1, outside K1 and class P: the genus-≥-1 run `mc1` (C4b's two exits) -/
#guard kind (integrateMC Ib1) == 0
#guard dat (integrateMC Ib1) == dat (mc1 Ib1)
#guard kind (integrateMC Ib2) == 1
#guard kind (integrateMC ⟨Cb, [], 1⟩) == 0                                -- `R = 0`
#guard kind (integrateMC ⟨Cb, [0, -1, 0, 1], 1⟩) == 0                     -- unreduced: `y³ − y = x²`

/-! ## (4) K1: milestone 3 answers first; class P: milestone 4; K1 ∩ class P: milestone 3 -/
#guard kind (integrateMC Ie) == 0
#guard dat (integrateMC Ie) == dat (Risch.AlgC.M3.integrateM3 Ie)
#guard dat (integrateMC Ie) != dat (mc1 Ie)                   -- the forms differ (non-vacuity)
#guard kind (integrateMC Ie2) == 1
#guard kind (integrateMC Ip1) == 0
#guard dat (integrateMC Ip1) == dat (Risch.AlgC.M4.P8.integrateM4 Ip1)
#guard kind (integrateMC Ip3) == 1
#guard dat (integrateMC If1) == dat (Risch.AlgC.M3.integrateM3 If1)
#guard dat (integrateMC If1) != dat (Risch.AlgC.M4.P8.integrateM4 If1)   -- the forms differ (non-vacuity)

/-! ## (5) Refusals (`refused_of_invalid`, `refused_meaning`) -/
#guard refWhy (integrateMC ⟨Cb, [1], 0⟩) == some .zeroDenominator
#guard refWhy (integrateMC ⟨⟨2, [X]⟩, [1], 1⟩) == some .invalidCurve
#guard refWhy (integrateMC ⟨Cr, [1], X⟩) == some .outOfScope               -- not `Valid`
#guard refWhy (integrateMC ⟨Ci, [1], X⟩) == some .outOfScope               -- `Valid`, not `SC`

/-! ## (6) C7a's switch (item 11): where `runC7a` answers, the same answer; genus 1 gains -/
#guard dat (integrateMC I1) == dat (Risch.C7a.runC7a I1)
#guard dat (integrateMC Ie) == dat (Risch.C7a.runC7a Ie)
#guard dat (integrateMC Ip1) == dat (Risch.C7a.runC7a Ip1)
#guard dat (integrateMC If1) == dat (Risch.C7a.runC7a If1)
-- Before C7a's switch (ADR 0065 §29.15) `runC7a` refused `Ib1` and `Ib2` (kind 2); since the switch it is `integrateMC`.
-- The old body's refusals are pinned in `Test/Adr65C7aMC.lean` against a verbatim copy.
#guard kind (Risch.C7a.runC7a Ib1) == 0 && kind (Risch.C7a.runC7a Ib2) == 1
#guard dat (integrateMC Ib1) == dat (Risch.C7a.runC7a Ib1)

end C6c7Probes
