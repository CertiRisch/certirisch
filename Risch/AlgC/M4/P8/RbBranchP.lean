import Risch.AlgC.M4.P8.ShareP
import Risch.AlgC.M4.P8.RemBlocksP
import Risch.AlgC.M4.P8.PrimeRBP
import Risch.AlgC.M4.P8.PrecNPK
import Risch.AlgC.M4.P7.RunM41
import Risch.AlgC.M2.RB.Run2
import Risch.AlgC.M2.RB.Psi

/-!
# ADR 0062 P8-D6 `rbFactorP`, `rbBranchP` and P8-D8 `integrateM4` (bodies for sign-off)

Milestone 3's `rbFactor3`/`rbAt3`/`rbBranch3`/`logBlocks3` on class P:
* **`rbFactorP`** (one nonlinear factor `Rᵢ`, `Kᵢ = NF (resFieldP inp i)`): `resDivPK` at precision `0`; per coordinate
  `k` the scale `g_k` and `m_k = Δ_k/g_k`; **the degree test of §2.28.25 per coordinate** (`degWK ≠ 0` ↦ `notPrin`, so
  `notElementary`); `primeRBP`; `ordRedP` per coordinate (`none` ↦ `noOrder`), `N` their lcm; `supportPK` at the
  largest `precNPK` of `N·m_k`; `prinOfP` per coordinate over `C_K` (`none` ↦ `notPrin`), read as `AElt`s by `aeltOfK`.
* **`rbAtP`**: a nonlinear factor with a checked irreducibility certificate goes to `rbFactorP`; a linear factor gives
  an empty `ok` (its `ψ` is `0`, M2-S12c); anything else `noOrder`.
* **`rbBranchP`**: `psiOf` over `resFactorsP` (`none` ↦ refused); any `noOrder` ↦ refused, any `notPrin` ↦
  `notElementary`; else the log blocks (`logBlocksP`, nonlinear factors only) and the remainder `remBlocksP`, reduced
  (`bReduce`, `remIn`) and finished by P5's `residueFreeP`, as P7's `ratTailP`.
* **`integrateM4`**: on class P with `den ≠ 0`: residue-free ↦ P5, all residues rational ↦ P7's `ratBranchP`,
  otherwise `rbBranchP`; every other input ↦ `integrateM3`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.NumField

/-- **P8-D6a `rbFactorP` (body for sign-off).** -/
def rbFactorP (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) [Fact (Irreducible (resFieldP inp i).poly)] : RBOut :=
  let F := Risch.AlgC.F2.factorSystemNF
  let S₀ := Risch.GC.K.irrQZ
  let P := resFieldP inp i
  let CK := inp.C.baseChange (NF P)
  let r := resDivPK F S₀ inp i 0
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  if ds.any (fun gd => degWK r.2.1 gd.2 != 0) then .notPrin
  else
    let R := primeRBP F P S₀ inp hC
    let Nks := ds.map fun gd => ordRedP R CK r.2.1 gd.2 (ordFuelP R.p CK.n)
    if Nks.all Option.isSome then
      let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
      let prec := (ds.map fun gd => precNPK F P S₀ inp (Mults.smul (N : ℤ) gd.2)).foldl max 0
      let s' := supportPK F P S₀ inp prec
      let us := ds.map fun gd =>
        (prinOfP CK s' (Mults.smul (N : ℤ) gd.2)).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
      if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
    else .noOrder

/-- **P8-D6b `rbAtP`.** -/
def rbAtP (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) : RBOut :=
  if hc : 2 ≤ ((resFactorsP inp).getD i 0).natDegree ∧
      checkIrrZ ((resFactorsP inp).getD i 0) (zcertOf ((resFactorsP inp).getD i 0)) = true then
    haveI := factResFieldP inp i hc.1 hc.2
    rbFactorP inp hC i
  else if ((resFactorsP inp).getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder

/-- **P8-D6c `logBlocksP`** (`logBlocks3` over `resFactorsP`): one block per nonlinear factor. -/
def logBlocksP (inp : AlgInput) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=
  (List.range (resFactorsP inp).length).filterMap fun i =>
    if 2 ≤ ((resFactorsP inp).getD i 0).natDegree then
      some ((resFactorsP inp).getD i 0, logEntries ((resFactorsP inp).getD i 0).natDegree (cs.getD i [])
        (ms.getD i 1) (Ns.getD i 1) (gs.getD i []) (us.getD i []))
    else none

/-- **P8-D6d `rbBranchP` (body for sign-off). The R-B path on class P.** -/
def rbBranchP (inp : AlgInput) (hC : ClassP inp.C) : AlgResult2 inp :=
  match psiOf Risch.AlgC.F2.factorSystemNF (resFactorsP inp) with
  | none => .refused .outOfScope
  | some cs =>
    let outs := (List.range (resFactorsP inp).length).map (rbAtP inp hC)
    if outs.any RBOut.isNoOrder then .refused .outOfScope
    else if outs.any RBOut.isNotPrin then .notElementary
    else
      let lb := logBlocksP inp cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
        (outs.map RBOut.usOf)
      match P5.residueFreeP (M1.remIn inp (bReduce (remBlocksP inp lb))) with
      | .integral a => .integral ⟨a.v, a.blocks ++ lb⟩
      | .notElementary => .notElementary
      | .refused why => .refused why

/-- **P8-D8 `integrateM4` (body for sign-off). The milestone 4 run.** -/
def integrateM4 (inp : AlgInput) : AlgResult2 inp :=
  if classPB inp.C && inp.den != 0 && P4.resZeroP inp then P5.residueFreeP inp
  else if h : (classPB inp.C && inp.den != 0 && P4.resRatP inp) = true then
    ratBranchP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp ((guard2_iff inp).1 h).1
  else if h : (classPB inp.C && inp.den != 0) = true then
    rbBranchP inp ((classPB_iff inp.C).1 (by simp only [Bool.and_eq_true] at h; exact h.1))
  else Risch.AlgC.M3.integrateM3 inp

end Risch.AlgC.M4.P8
