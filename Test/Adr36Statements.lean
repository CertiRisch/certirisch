import Risch.Spec.Tower.Headlines
import Risch.Spec.Tower.Descent
import Risch.Spec.Tower.RdeExpObl
import Risch.Spec.Tower.P11bFields

/-!
# ADR 0036's signed-off statements (S1), machine-checked against the repository

The headline statements of ADR 0036 (signed off by the lead 2026-11-16, draft v3's Appendix A, as
amended during M4 on 2026-11-17: §14.12 states S23, S25 and S26 for the concrete `p11bLevel`; S24
stays over every `LevelImpl`) and S28 with its per-level form. Each copy is the signed-off text,
proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` (at
universe 0) and `#same_binders copy repo` (as ADR 0026's and ADR 0037's checks). If a repository
statement drifts from its signed-off text, this file stops compiling. Negative control:
`scripts/test_adr36_statements.py`. Docstrings are not compared.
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


set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace Adr36Check

open Risch Risch.S0 Risch.S1
open scoped Differential

universe u

-- S23 risch_verdict_eq_spec: ADR 0036 §14.12 (stated for p11bLevel; signed off 2026-11-17)
theorem risch_verdict_eq_spec {n : ℕ} (T : Tower n) (f : Lvl n) :
    verdictR (risch T f) = verdictA (specAnswer p11bLevel.{u}.toLevelImpl T f) := by
  apply _root_.Risch.S1.risch_verdict_eq_spec

example : type_of% @risch_verdict_eq_spec.{0} = type_of% @_root_.Risch.S1.risch_verdict_eq_spec.{0} :=
  rfl
#same_binders risch_verdict_eq_spec _root_.Risch.S1.risch_verdict_eq_spec

-- S24 specAnswer_sound: ADR 0036 Appendix A (signed off 2026-11-16; every LevelImpl)
theorem specAnswer_sound (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) {C L' : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    (specAnswer L T f).Holds (fun c => checkTowerIntegral T f c = true)
      (¬ HasElementaryIntegralAnyConstants L' (R.ρ f)) (fun _ => ¬ IsRegularTower T)
      (Comp.{u} T).Pess := by
  apply _root_.Risch.S1.specAnswer_sound

example : type_of% @specAnswer_sound.{0} = type_of% @_root_.Risch.S1.specAnswer_sound.{0} := rfl
#same_binders specAnswer_sound _root_.Risch.S1.specAnswer_sound

-- S26 specAnswer_ne_unknown: ADR 0036 §14.12 (stated for p11bLevel; signed off 2026-11-17)
theorem specAnswer_ne_unknown {n : ℕ} (T : Tower n) (f : Lvl n) :
    ∀ qs, specAnswer p11bLevel.{u}.toLevelImpl T f ≠ .unknown qs := by
  apply _root_.Risch.S1.specAnswer_ne_unknown

example : type_of% @specAnswer_ne_unknown.{0} = type_of% @_root_.Risch.S1.specAnswer_ne_unknown.{0} :=
  rfl
#same_binders specAnswer_ne_unknown _root_.Risch.S1.specAnswer_ne_unknown

-- S25 specAnswer_unknown_iff: ADR 0036 §14.12 (stated for p11bLevel; signed off 2026-11-17)
theorem specAnswer_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n)
    {qs : List (Comp.{u} T).Q} (h : specAnswer p11bLevel.{u}.toLevelImpl T f = .unknown qs)
    {C L' : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∀ τ : Strategy (Comp.{u} T), Correct τ → DecisiveOn τ (spec p11bLevel.{u}.toLevelImpl T f) →
        ∃ c, (spec p11bLevel.{u}.toLevelImpl T f).eval τ = .pos c) ∧
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∃ τ : Strategy (Comp.{u} T), Correct τ ∧ (∀ q, τ q ≠ none) ∧
        (∀ q, stratOf (libOracle T) q ≠ none → τ q = stratOf (libOracle T) q) ∧
        ∃ c, (spec p11bLevel.{u}.toLevelImpl T f).eval τ = .pos c) := by
  apply _root_.Risch.S1.specAnswer_unknown_iff <;> assumption

example : type_of% @specAnswer_unknown_iff.{0} =
    type_of% @_root_.Risch.S1.specAnswer_unknown_iff.{0} := rfl
#same_binders specAnswer_unknown_iff _root_.Risch.S1.specAnswer_unknown_iff

-- S28 comp_okComplete: ADR 0036 Appendix A (E9, signed off 2026-11-16)
theorem comp_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :
    OkComplete (Comp.{u} T) := by
  apply _root_.Risch.S1.comp_okComplete <;> assumption

example : type_of% @comp_okComplete.{0} = type_of% @_root_.Risch.S1.comp_okComplete.{0} := rfl
#same_binders comp_okComplete _root_.Risch.S1.comp_okComplete

-- levelClass_okComplete (E9, per level): ADR 0036 Appendix A (signed off 2026-11-16)
theorem levelClass_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :
    OkComplete (levelClass.{u} T) := by
  apply _root_.Risch.S1.levelClass_okComplete <;> assumption

example : type_of% @levelClass_okComplete.{0} =
    type_of% @_root_.Risch.S1.levelClass_okComplete.{0} := rfl
#same_binders levelClass_okComplete _root_.Risch.S1.levelClass_okComplete

end Adr36Check
