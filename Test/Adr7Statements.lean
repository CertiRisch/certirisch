import Risch

/-!
# ADR 0007's signed-off statements, machine-checked against the repository (stage P1)

The statements of ADR 0007 (signed off 2026-11-07, draft v3) that stage P1 ports into `Risch/B1/`:
S1–S5, whose texts are unchanged since draft v1 and are copied from v1, and S6, S7,
`combFam_undecided` and R2 (`noRoot_no`), copied from v3. Each copy is proved by the repository
lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`
(binder count, kinds and names, instance binders' generated names excepted: `rfl` ignores binder
kinds, ADR 0007 re-review L-2). If a repository statement drifts from its signed-off text, this file
stops compiling. Negative control: `scripts/test_adr7_statements.py`. Docstrings are not compared.
The headline statements (H-B1–H-B13 and the helpers on `rischN`) join in stage P2.
-/

universe u

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1
open scoped Differential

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

namespace Risch.Test.Adr7Statements

-- notElem_exit: text of draft v1 (unchanged in v2, v3)
theorem notElem_exit (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j) (cη : TowerIntegralCert T η)
    (hη : integrateWith orc T η = .int cη) (hα : integrateWith orc T α = .no) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  (_root_.Risch.B1.notElem_exit orc hc T hreg η α cη hη hα)

example : type_of% @notElem_exit = type_of% @_root_.Risch.B1.notElem_exit := rfl
#same_binders notElem_exit _root_.Risch.B1.notElem_exit

-- b1Target_none: text of draft v1 (unchanged in v2, v3)
theorem b1Target_none {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1Target T cη cα = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  (_root_.Risch.B1.b1Target_none T hreg η α hηr cη cα hcη hcα hrη hrα h)

example : type_of% @b1Target_none = type_of% @_root_.Risch.B1.b1Target_none := rfl
#same_binders b1Target_none _root_.Risch.B1.b1Target_none

-- b1Core_correct: text of draft v1 (unchanged in v2, v3)
theorem b1Core_correct (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    match b1Core T η α (integrateWith orc T η) (integrateWith orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True :=
  (_root_.Risch.B1.b1Core_correct orc hc T hreg η α hηr)

example : type_of% @b1Core_correct = type_of% @_root_.Risch.B1.b1Core_correct := rfl
#same_binders b1Core_correct _root_.Risch.B1.b1Core_correct

-- b1Fam_correct: text of draft v1 (unchanged in v2, v3)
theorem b1Fam_correct : OracleCorrectAll b1Fam :=
  (_root_.Risch.B1.b1Fam_correct )

example : type_of% @b1Fam_correct = type_of% @_root_.Risch.B1.b1Fam_correct := rfl
#same_binders b1Fam_correct _root_.Risch.B1.b1Fam_correct

-- b1At_undecided: text of draft v1 (unchanged in v2, v3)
theorem b1At_undecided {j : ℕ} (T : Tower j) (η α : Lvl j) (h : b1At j T η α = .undecided) :
    α ≠ 0 ∧
    ((∀ c, integrateWith (b1Below j) T η ≠ .int c) ∨
     (∃ c, integrateWith (b1Below j) T η = .int c ∧ c.roots ≠ []) ∨
     integrateWith (b1Below j) T α = .other ∨
     (∃ c, integrateWith (b1Below j) T α = .int c ∧ c.roots ≠ []) ∨
     (∃ cη cα m N u, integrateWith (b1Below j) T η = .int cη ∧
        integrateWith (b1Below j) T α = .int cα ∧ b1Target T cη cα = some (m, N, u) ∧
        ∀ z, nthRootC j N u = some z →
          ¬ (z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z))) :=
  (_root_.Risch.B1.b1At_undecided T η α h)

example : type_of% @b1At_undecided = type_of% @_root_.Risch.B1.b1At_undecided := rfl
#same_binders b1At_undecided _root_.Risch.B1.b1At_undecided

-- combFam_correct: text of draft v3
theorem combFam_correct : OracleCorrectAll combFam :=
  (_root_.Risch.B1.combFam_correct )

example : type_of% @combFam_correct = type_of% @_root_.Risch.B1.combFam_correct := rfl
#same_binders combFam_correct _root_.Risch.B1.combFam_correct

-- combFam_decides: text of draft v3
theorem combFam_decides {j : ℕ} (T : Tower j) (η α : Lvl j) :
    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) ∧
    (expFam T η α ≠ .undecided ∨ b1Fam T η α ≠ .undecided → combFam T η α ≠ .undecided) :=
  (_root_.Risch.B1.combFam_decides T η α)

example : type_of% @combFam_decides = type_of% @_root_.Risch.B1.combFam_decides := rfl
#same_binders combFam_decides _root_.Risch.B1.combFam_decides

-- combFam_undecided: text of draft v3
theorem combFam_undecided {j : ℕ} {T : Tower j} {η α : Lvl j} (h : combFam T η α = .undecided) :
    expFam T η α = .undecided ∧ b1Fam T η α = .undecided :=
  (_root_.Risch.B1.combFam_undecided h)

example : type_of% @combFam_undecided = type_of% @_root_.Risch.B1.combFam_undecided := rfl
#same_binders combFam_undecided _root_.Risch.B1.combFam_undecided

-- noRoot_no: text of draft v3
theorem noRoot_no (hR : NthRootComplete) {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)
    (η α : Lvl j) (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)
    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  (_root_.Risch.B1.noRoot_no hR T hreg η α hηr cη cα hcη hcα hrη hrα m N u ht hn)

example : type_of% @noRoot_no = type_of% @_root_.Risch.B1.noRoot_no := rfl
#same_binders noRoot_no _root_.Risch.B1.noRoot_no

end Risch.Test.Adr7Statements
