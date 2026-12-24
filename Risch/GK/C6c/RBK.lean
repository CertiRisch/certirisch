import Risch.GK.C6a.ResDivK
import Risch.GK.M2.RB.PsiK
import Risch.GK.M2.RB.Run2
import Risch.Algebraic.Generic.AlgC.M2.Defs
import Risch.Algebraic.Generic.AlgC.M2.RB.Run2
import Risch.GC.C4.LiftFast  -- class C speed-up D1: @[csimp] liftWN_eq_F (compiled code only)
import Risch.GC.C6c.PrinFast  -- class C speed-up: @[csimp] prinOfC_eq_F (compiled code only)

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the root-block run at genus 0 over `K`

Port of C6c-2-D7a–D7d (`rbFactorC0`, `rbAtC0`, `logBlocksC0`, `rbBranchC0`; `Risch/GC/C6c/Defs.lean`) over `K` with
decisions (5)–(7) (lead, 2026-12-22, §28.53):

* **`rbFactorC0K`** (one nonlinear factor `Rᵢ` over `K`, its residue field `Kᵢ = NF (presField w)` presented by a
  passing `w`): the curve, basis and certificates mapped along `ι = presHom` (decision 7, `CM.mapC`/`mapB`/`mapMC`);
  `resDivCK`'s `deg Rᵢ · d` divisors (decision 5); per divisor the scale and the degree gate; the support lifted to
  `precNC`; `prinOfC` over `C_{Kᵢ}`; the certificates read back over `K` (`aeltOfK`, `backOf`);
* **`rbAtC0K`**: a nonlinear factor (over `K`) whose presentation passes goes to `rbFactorC0K`; a linear factor
  gives an empty `ok` (its `ψ` is `0` when some factor is nonlinear: H-1, decision 6); otherwise `noOrder`;
* **`logEntriesK`**, **`logBlocksC0K`**: factor `Rᵢ`'s block, entry `(k, j)` with coefficient
  `basis_j·gₖⱼ/(m·N)·c_k` (decision 5);
* **`rbCoreC0K`**: `psiOf` over `K` on the factors, then every factor's outcome: `refused` (no `ψ`, or a `noOrder`),
  `notElem` (a `notPrin`), or the log blocks. The branch's tail (`remBlocksP`, `bReduce`, `residueFreeC`) and the
  dispatch (decision 6: the generalized rational branch when every residue lies in `K`, this run otherwise) take the
  blocks; they live with group 5's tail (`Risch.GK.C6c.finishC`).

The remainder `R` is an argument (the run passes its Hermite remainder `remC`). Definitions only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- The empty log argument as the default (for `getD`). -/
local instance instInhabitedAEltK : Inhabited (AEltK K) := ⟨⟨[], []⟩⟩

/-- `δ⁻¹ Σⱼ uⱼ Bⱼ` over `Kᵢ = NF (presField w)` as an `AEltK` over `K` (`m = deg Rᵢ`): `numPolyL(u)/(δ·Π dⱼ)`, read
back through `backOf`. -/
def aeltOfBKK (m : ℕ) (w : PresW) [Fact (Irreducible (presField w).poly)] (n : ℕ) (B : OrderBasis (NF (presField w)))
    (u : List (Poly (NF (presField w)))) (δ : Poly (NF (presField w))) : AEltK K :=
  Risch.GK.M2.aeltOfK m w (numPolyL B n u) (δ * denExcept B n n)

/-- **`rbFactorC0K`** (C6c-2-D7a over `K`; see the module docstring). -/
def rbFactorC0K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ)
    (R : BElt K) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc R).getD i 0) w = true) : Risch.GK.M2.RBOut K :=
  haveI := Risch.GK.M2.fact_presField _ w h
  let ι := Risch.GK.M2.presHom _ w h
  let dR := ((Risch.GK.C6a.resFactorsC inp.C B mc R).getD i 0).natDegree
  let CK := CM.mapC ι inp.C
  let BK : OrderBasis (NF (presField w)) := CM.mapB ι B
  let mcK : MaxCert (NF (presField w)) := CM.mapMC ι mc
  let BiK : OrderBasis (NF (presField w)) := CM.mapB ι Bi
  match Risch.GK.C6a.resDivCK inp.C B mc R i w h with
  | none => .noOrder
  | some (m, s, mDs) =>
    let ds : List (ℕ × Mults) := mDs.map fun Δ => (Risch.AlgC.M2.scaleOf Δ, Risch.AlgC.M2.divMults (Risch.AlgC.M2.scaleOf Δ) Δ)
    if ds.any (fun gd => Risch.AlgC.M2.degWK s gd.2 != 0) then .notPrin
    else
      let s' := liftSuppC CK s ((ds.map fun gd => precNC CK BK BiK δ s gd.2).foldl max 0)
      let us := ds.map fun gd => (prinOfC CK BK mcK BiK δ s' gd.2).map fun pc =>
        aeltOfBKK dR w inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
      if us.all Option.isSome then .ok m 1 (ds.map (·.1)) (us.map (·.getD default)) else .notPrin

/-- **`rbAtC0K`** (C6c-2-D7b over `K`): a factor nonlinear over `K` whose presentation passes `checkPres` goes to
`rbFactorC0K`; a linear factor gives an empty `ok`; otherwise `noOrder` (unreachable under `PresComplete`). -/
def rbAtC0K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ) (R : BElt K)
    (i : ℕ) : Risch.GK.M2.RBOut K :=
  let Rs := Risch.GK.C6a.resFactorsC inp.C B mc R
  if hc : Risch.GK.C6a.resOkC inp.C B mc R i then rbFactorC0K inp B mc Bi δ R i _ hc.2
  else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder

/-- **Factor `Rᵢ`'s log entries over `K`** (`d = deg Rᵢ`): entry `(k, j)` (index `k·d_K + j`) is
`(basis_j·g/(m·N)·c_k, u)`. -/
def logEntriesK (d : ℕ) (c : List (Poly K)) (m N : ℕ) (g : List ℕ) (u : List (AEltK K)) :
    List (Poly K × AEltK K) :=
  (List.range d).flatMap fun k => (List.finRange (ClassCBase.d K)).map fun j =>
    (pCK (ClassCBase.basis j * (((g.getD (Risch.GK.C6a.crdIdx k j) 1 : ℚ) / ((m : ℚ) * (N : ℚ)) : ℚ) : K)) *
        c.getD k 0, u.getD (Risch.GK.C6a.crdIdx k j) default)

/-- **`logBlocksC0K`** (C6c-2-D7c over `K`): one block per factor nonlinear over `K`. -/
def logBlocksC0K (Rs : List (Poly K)) (cs : List (List (Poly K))) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List (AEltK K))) : List (Poly K × List (Poly K × AEltK K)) :=
  (List.range Rs.length).filterMap fun i =>
    if 2 ≤ (Rs.getD i 0).natDegree then
      some (Rs.getD i 0, logEntriesK (Rs.getD i 0).natDegree (cs.getD i []) (ms.getD i 1) (Ns.getD i 1)
        (gs.getD i []) (us.getD i []))
    else none

/-- The root-block run's outcome before its tail. -/
inductive RBCoreOut (K : Type) [Field K] where
  | refused
  | notElem
  | blocks (lb : List (Poly K × List (Poly K × AEltK K)))

/-- **`rbCoreC0K`** (C6c-2-D7d over `K`, up to the tail): `psiOf` over `K` on the residue factors over `K`; any
`noOrder` ↦ `refused`, any `notPrin` ↦ `notElem`; else the log blocks. -/
def rbCoreC0K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ)
    (R : BElt K) : RBCoreOut K :=
  let Rs := Risch.GK.C6a.resFactorsC inp.C B mc R
  match Risch.GK.M2.psiOf Rs with
  | none => .refused
  | some cs =>
    let outs := (List.range Rs.length).map (rbAtC0K inp B mc Bi δ R)
    if outs.any Risch.GK.M2.RBOut.isNoOrder then .refused
    else if outs.any Risch.GK.M2.RBOut.isNotPrin then .notElem
    else .blocks (logBlocksC0K Rs cs (outs.map Risch.GK.M2.RBOut.mOf) (outs.map Risch.GK.M2.RBOut.NOf)
      (outs.map Risch.GK.M2.RBOut.gsOf) (outs.map Risch.GK.M2.RBOut.usOf))

end Risch.GK.C6c
