import Risch.AlgC.M2.RB.Run2

/-!
# ADR 0058 part B, B5: `integrateM2` on an unreduced input (the soundness bug's guard)

B4's `rbBranch2` read `inp`, not `J = red inp`, for its R-B pieces. On an unreduced input
(`num.length > C.n`) `gOf inp` keeps a `y⁰` term from reducing `y^{≥n}`, so the residue divisors were
not `J`'s. Found at B5's M2-S1 assembly (2026-12-01): on Rubi 1.3.2 #145 (elementary), the same
function written unreduced (`unred`: `t` added at `yⁿ`, `t·lowᵢ` at `yⁱ`, `t = x`) answered
`notElementary`, while the reduced input answers `integral`. Fixed: `rbBranch2` reads `J` throughout.
Standing rule (the lead, 2026-12-01): every run entry point has a guard on an unreduced input.
-/

open Risch CompPoly Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

namespace Risch.AlgC.M2.Test.Unreduced

def qL (cs : List ℚ) : PQ := ((List.range cs.length).map fun i => pC (cs.getD i 0) * pX ^ i).sum

/-- Rubi 1.3.2 #145: `(1 − x)/((x³ + 2x² − x − 2)·√(1 + x³))` style entry, `y² = 1 + x³`
(the corpus's R-B entry, verbatim from the T11 run's table). -/
def inp145 : AlgInput :=
  ⟨⟨2, [qL [((-(-1)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(1)) : ℚ)], 0]⟩,
    [qL [((0) : ℚ)], qL [((1) : ℚ), ((-1) : ℚ)]],
    qL [((-2) : ℚ), ((-1) : ℚ), ((0) : ℚ), ((2) : ℚ), ((1) : ℚ)]⟩

/-- The same function, unreduced: `t` at `yⁿ` and `t·lowᵢ` at `yⁱ` (`yⁿ + Σ lowᵢ yⁱ = 0`). -/
def unred (t : PQ) (inp : AlgInput) : AlgInput :=
  { inp with num := ((List.range inp.C.n).map fun i => inp.num.getD i 0 + t * inp.C.low.getD i 0) ++ [t] }

def kind {inp : AlgInput} : AlgResult2 inp → String
  | .integral a => s!"integral {a.blocks.length}"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

-- the input really is unreduced, and represents the same function as `inp145`
#guard (unred pX inp145).num.length > (unred pX inp145).C.n
#guard decide ((red (unred pX inp145)).num = (red inp145).num)
-- negative control on the guard's own reading: the unreduced input differs from the reduced one
#guard !decide ((unred pX inp145).num = inp145.num)
-- the answers agree (before the fix the unreduced one was `notElementary`)
#guard kind (integrateM2 inp145) == "integral 3"
#guard kind (integrateM2 (unred pX inp145)) == "integral 3"
#guard kind (integrateM2 (unred (pX + pC 2) inp145)) == "integral 3"

/-- The answer's data, exactly (B5's mutation run: `kind` alone missed a remainder built from `inp`). -/
def aeltEq (a b : AElt) : Bool := decide (a.num = b.num) && decide (a.den = b.den)

def sameAns {i j : AlgInput} : AlgResult2 i → AlgResult2 j → Bool
  | .integral a, .integral b =>
    aeltEq a.v b.v && a.blocks.length == b.blocks.length &&
      (a.blocks.zip b.blocks).all fun (x, y) =>
        decide (x.1 = y.1) && x.2.length == y.2.length &&
          (x.2.zip y.2).all fun (c, d) => decide (c.1 = d.1) && aeltEq c.2 d.2
  | .notElementary, .notElementary => true
  | .refused _, .refused _ => true
  | _, _ => false

-- negative control on `sameAns`: different answers differ
#guard !sameAns (integrateM2 inp145) (.notElementary : AlgResult2 inp145)
#guard sameAns (integrateM2 (unred pX inp145)) (integrateM2 inp145)
#guard sameAns (integrateM2 (unred (pX + pC 2) inp145)) (integrateM2 inp145)

/-- Rubi 1.2.1.2 #1107, `1/((2 + 3x)²·(4 + 27x²)^{1/3})` (special): an R-B `notElementary`
(the corpus's input, verbatim from the T11 run's table). -/
def inp1107 : AlgInput :=
  ⟨⟨3, [qL [((-(4)) : ℚ), ((-(0)) : ℚ), ((-(27)) : ℚ)], 0, 0]⟩, [qL [((0) : ℚ)], qL [((0) : ℚ)],
    qL [((1) : ℚ)]], qL [((16) : ℚ), ((48) : ℚ), ((144) : ℚ), ((324) : ℚ), ((243) : ℚ)]⟩

#guard kind (integrateM2 inp1107) == "notElementary"
#guard kind (integrateM2 (unred pX inp1107)) == "notElementary"

/-- Rubi 1.3.2 #44, `1/((3 + x)·√(1 + x³))` (the corpus's input, verbatim from the T11 run's table): an
R-B `notElementary` through a `notPrin` factor. 1107's comes through `solveRest2`, so before this guard
no test caught B5's mutant (a `notPrin` factor refusing; ADR 0058 part B §11m, lead 2026-12-02). -/
def inp44 : AlgInput :=
  ⟨⟨2, [qL [((-(1)) : ℚ), ((-(0)) : ℚ), ((-(0)) : ℚ), ((-(1)) : ℚ)], 0]⟩, [qL [((0) : ℚ)], qL [((1) : ℚ)]],
    qL [((3) : ℚ), ((1) : ℚ), ((0) : ℚ), ((3) : ℚ), ((1) : ℚ)]⟩

/-- `rbBranch2`'s per-factor outcomes on `red inp` (`none` off the R-B path), as tags. -/
def rbTags (inp : AlgInput) : Option (List String) :=
  let J := red inp
  if h : superM1 J.C = true then
    match hf : superF J.C with
    | none => none
    | some f => some ((List.range (resFactors J).length).map fun i =>
        match rbAt J h f hf i with | .ok .. => "ok" | .noOrder => "noOrder" | .notPrin => "notPrin")
  else none

-- the path: factor 0 (degree 2) is `notPrin`, the linear factor `ok`
#guard rbTags inp44 == some ["notPrin", "ok"]
#guard rbTags (unred pX inp44) == some ["notPrin", "ok"]
#guard kind (integrateM2 inp44) == "notElementary"
#guard kind (integrateM2 (unred pX inp44)) == "notElementary"
-- control: 145's R-B factors are not `notPrin` (its answer is `integral`)
#guard rbTags inp145 == some ["ok", "ok"]

/-! ### The other run entry points (standing rule): milestone 1's `integrateM1`, part A's `integrateA`,
and `integrateM2`'s rational-residue path, each on an unreduced copy of a reduced input. -/

def C3 : Curve := ⟨2, [ofList [-1, 0, 0, -1], 0]⟩
def Cm : Curve := ⟨2, [ofList [1, 0, 0, -1], 0]⟩

def kind1 {inp : AlgInput} : AlgResult inp → String
  | .integral a => s!"integral {a.logs.length}"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

def iM1 : AlgInput := ⟨C3, [0, ofList [3]], ofList [0, 2, 0, 0, 2]⟩
def iM1n : AlgInput := ⟨C3, [0, 1], ofList [1, 0, 0, 1]⟩
def iA : AlgInput := ⟨Cm, [0, ofList [0, 0, 3]], ofList [4, 0, 0, -6, 0, 0, 2]⟩
def iAn : AlgInput := ⟨Cm, [0, 1], ofList [1, 0, 0, -1]⟩

#guard [iM1, iM1n, iA, iAn].all fun i => decide ((red (unred pX i)).num = (red i).num) &&
  decide ((unred pX i).num.length > (unred pX i).C.n)
#guard kind1 (integrateM1 (unred pX iM1)) == kind1 (integrateM1 iM1)
#guard kind1 (integrateM1 (unred pX iM1n)) == kind1 (integrateM1 iM1n)
#guard kind1 (integrateM1 iM1n) == "notElementary"
#guard kind1 (integrateA (unred pX iA)) == kind1 (integrateA iA)
#guard kind1 (integrateA (unred pX iAn)) == kind1 (integrateA iAn)
#guard kind1 (integrateA iAn) == "notElementary"
#guard kind (integrateM2 (unred pX iA)) == kind (integrateM2 iA)
#guard kind (integrateM2 (unred pX iAn)) == kind (integrateM2 iAn)

end Risch.AlgC.M2.Test.Unreduced
