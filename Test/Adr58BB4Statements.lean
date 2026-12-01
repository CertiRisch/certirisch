import Risch.AlgC.M2.RB.LogBlocks
import Risch.AlgC.M2.RB.RemBlocks
import Risch.AlgC.M2.RB.Run2Eq

/-!
# ADR 0058 part B, stage B4: the signed statements, machine-checked

Stage B4's texts of ADR 0058 part B v3's Appendix A (signed off 2026-11-30): **M2-S17 as amended in §11i**
(the scales `gs`; signed off 2026-12-01) **with §11i's addition** (`hm`, `hN`; signed off 2026-12-01), M2-S18
`gVal_remBlocks`, M2-S13 `integrateM2_eq`, and M2-D2 `integrateM2` (signed body, `rfl`). M2-S22a
`exists_primeOKRBA`, which B4's run uses, is pinned by B5's file with its proof. Each theorem copy is proved by the repository lemma of
the same name, with `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`. **`logBlocks`
(§11i's header), `remBlocks`, `resBranch2`**: the ADR leaves the body open ("S5's"), for sign-off with the
stage; their headers are pinned (`type_of%` `rfl`, `#same_binders`). Docstrings and the `noncomputable`
modifier are not compared. Negative control: `scripts/test_adr58bb4_statements.py`.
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

namespace Adr58BB4Statements

open Risch CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField
open scoped Differential

def c_integrateM2 (inp : AlgInput) : AlgResult2 inp :=
  if h : superM1 inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else if isMonoZ (resPoly (upper (red inp))) then solveRest2 inp (red inp) []
    else resBranch2 inp (red inp) h
  else .refused .outOfScope
example : @c_integrateM2 = @Risch.AlgC.M2.integrateM2 := rfl

noncomputable def c_logBlocks (inp : AlgInput) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ)) (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=
  Risch.AlgC.M2.logBlocks inp cs ms Ns gs us
example : type_of% @Adr58BB4Statements.c_logBlocks = type_of% @Risch.AlgC.M2.logBlocks := rfl
#same_binders Adr58BB4Statements.c_logBlocks Risch.AlgC.M2.logBlocks

noncomputable def c_remBlocks (J : AlgInput) (blocks : List (PQ × List (PQ × AElt))) : BElt :=
  Risch.AlgC.M2.remBlocks J blocks
example : type_of% @Adr58BB4Statements.c_remBlocks = type_of% @Risch.AlgC.M2.remBlocks := rfl
#same_binders Adr58BB4Statements.c_remBlocks Risch.AlgC.M2.remBlocks

noncomputable def c_resBranch2 (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult2 inp :=
  Risch.AlgC.M2.resBranch2 inp J h
example : type_of% @Adr58BB4Statements.c_resBranch2 = type_of% @Risch.AlgC.M2.resBranch2 := rfl
#same_binders Adr58BB4Statements.c_resBranch2 Risch.AlgC.M2.resBranch2

theorem logBlocks_res (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n) (cs : List (List PQ)) (hcs : checkPsi F (resFactors inp) cs = true) (hnl : ∃ R ∈ resFactors inp, 2 ≤ R.natDegree) (ms Ns : List ℕ) (gs : List (List ℕ)) (us : List (List AElt)) (hm : ∀ i, ms.getD i 1 ≠ 0) (hN : ∀ i, Ns.getD i 1 ≠ 0) (hu : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (i : ℕ), i < (resFactors inp).length → 2 ≤ ((resFactors inp).getD i 0).natDegree → ∀ k < ((resFactors inp).getD i 0).natDegree, ∀ ρ ∈ rootsZ Ck ((resFactors inp).getD i 0), ∀ p : DPlace Ck L, ((gs.getD i []).getD k 1 : ℚ) * ((p.φ (R.eval ρ ((us.getD i []).getD k default))).order : ℚ) = (ms.getD i 1 : ℚ) * (Ns.getD i 1 : ℚ) * coordAt ((resFactors inp).getD i 0).natDegree ρ (avgOver ρ (p.res (R.gVal - g0Val R))) k) {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.res (R.gVal - g0Val R - ((logBlocks inp cs ms Ns gs us).map (blockVal R)).sum) = 0 :=
  _root_.Risch.AlgC.M2.logBlocks_res F inp hS hlen cs hcs hnl ms Ns gs us hm hN hu R p
example : type_of% @Adr58BB4Statements.logBlocks_res = type_of% @_root_.Risch.AlgC.M2.logBlocks_res := rfl
#same_binders Adr58BB4Statements.logBlocks_res Risch.AlgC.M2.logBlocks_res

theorem gVal_remBlocks {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (hlen : J.num.length ≤ J.C.n) (bs : List (PQ × List (PQ × AElt))) {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) : (R.toRem (remBlocks J bs)).gVal =
      R.gVal - (bs.map (blockVal R)).sum - (g0Val R - (R.eval 0 (ratV2 J))′) :=
  _root_.Risch.AlgC.M2.gVal_remBlocks hS hd hlen bs R hb
example : type_of% @Adr58BB4Statements.gVal_remBlocks = type_of% @_root_.Risch.AlgC.M2.gVal_remBlocks := rfl
#same_binders Adr58BB4Statements.gVal_remBlocks Risch.AlgC.M2.gVal_remBlocks

theorem integrateM2_eq (inp : AlgInput) (h : S1 inp) : integrateM2 inp = toR2 (integrateA inp) :=
  _root_.Risch.AlgC.M2.integrateM2_eq inp h
example : type_of% @Adr58BB4Statements.integrateM2_eq = type_of% @_root_.Risch.AlgC.M2.integrateM2_eq := rfl
#same_binders Adr58BB4Statements.integrateM2_eq Risch.AlgC.M2.integrateM2_eq

end Adr58BB4Statements
