import Risch.S2b.RanRad
import Risch.S2b.Conservative
import Risch.S2b.PtDyn
import Risch.S2b.FreeRun
import Risch.S2b.CompleteOn
import Risch.S2b.CanonRun
import Risch.S2b.NoLedgerCert
import Risch.S2b.NoWitCert
import Risch.S2b.Final
import Risch.S2b.HypReal
import Risch.S2b.HypIndep
import Risch.S2b.IntegrateESound
import Risch.S2b.Conservative
import Risch.S2b.RanRelInt
import Risch.S2b.PointSound
import Risch.S2b.RanRel
import Risch.S2b.Irr
import Risch.S2b.ConstExt
import Risch.S2b.RelFreeC
import Risch.S2b.Kummer
import Risch.S2b.RelSound
import Risch.S2b.RelFree
import Risch.S2b.E2.DynOrcSound
import Risch.S2b.E2.WeakNormN4
import Risch.S2b.K1.OfQKind
import Risch.S2b.K1.TargetOfQ
import Risch.S2b.K1.NotC1
import Risch.S2b.DynK
import Risch.S2b.K1.Joint
import Risch.S2b.K1.Total
import Risch.S2b.K1.B1Correct
import Risch.S2b.K1.Drv
import Risch.S2b.K1.Target
import Risch.S2b.K1.B1Spec
import Risch.S2b.OfQSound
import Risch.S2b.Ops
import Risch.S2b.Int
import Risch.S2b.PosIntRoots
import Risch.S2b.LiNonLog
import Risch.S2b.B1System

/-!
# ADR 0051 (S2b), stages S2b-F and S2b-A: Parts B and A's signed statements and definitions, machine-checked

Parts B and A of ADR 0051 v3.4 (signed off by the lead 2026-12-01; `notes/decisions/0051-draft/v3.4/Draft.lean`).
**Theorems** (B-S2 `rischK₀E_sound`, B-S3 `rischK₀E_total`, B-S4 `runXE_log`, B-S4′ `rischK₀E_log`, B-S9
`realizationK_exists_exp`, `ofQ_agree`, B-S5a `RunParamsE.ofQ_sound`, B-S5b `RunParamsE.ofQ_total`, B-S5
`rischK₀E_ofQ`, B-S5c `WeakNormEvXG.check_ofQ`; Part A: A-S1 `spanToRat_lawful`, A-S2 `eval_eq_zero_iff`,
`ne_zero_iff`, `noPosIntRoot_iff`, A-S3 `noPosIntRootK_iff`, A-S3b `noPosIntRootK_ofQ`, A-S4
`NoPosIntRootEvK.sound`, A-S4b `NoPosIntRootEvK.ofQ`): each copy is the signed draft's text, proved by the
repository theorem of the same name, with `type_of% copy = type_of% repo := rfl` and `#same_binders`.
**Definitions** (B-D1–B-D7, the obligations B-S1/B-S1′, B-D5′, B-D9, B-D10; A-D1–A-D3): each copy is the
repository's body under a `_C` name, referring to the repository's names, so each copy pins one body:
by `rfl` (`pin_def` for the recursive `runXE`); the inductives and structures by `#same_inductive`
(parameters, indices, constructors' names, binder kinds and types). Docstrings are not compared.
If a repository statement or definition drifts from its pinned text, this file stops compiling.
Negative control: `scripts/test_s2b_statements.py`. Maintained by hand since ADR 0063 step 4: the
generator `scripts/gen_s2b_statements.py` no longer reproduced it and was retired (ADR 0064 §8,
2026-12-11); the negative control checks every pin of this file as it stands.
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

open Lean Elab Command Meta in
/-- Fail unless two constants have the same type (`type_of% @a = type_of% @b := rfl`, with the
universe parameters identified in order: a `type_of%` comparison of universe-polymorphic constants
would elaborate them at distinct universe variables). -/
elab "#same_type " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let ia ← getConstInfo na
  let ib ← getConstInfo nb
  unless ia.levelParams.length == ib.levelParams.length do
    throwError "{a} and {b}: universe parameters differ in number"
  let tb := ib.type.instantiateLevelParams ib.levelParams (ia.levelParams.map Level.param)
  let ok ← liftTermElabM <| isDefEq ia.type tb
  unless ok do throwError "types differ:\n  {a}: {ia.type}\n  {b}: {tb}"

open Lean Elab Command Meta in
/-- Fail unless two inductive types (structures included) agree: the same parameters and indices,
the same type, and the same constructors (names' last components, binders' kinds, names and types),
the copy's own name read as the original's. The names of the binders after the parameters are
compared (a structure's field names), not the parameters' (PROPOSED, ADR 0062 P2's pin finding:
a renamed field passed). -/
elab "#same_inductive " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let env ← getEnv
  let some (.inductInfo ia) := env.find? na | throwError "{a} is not an inductive type"
  let some (.inductInfo ib) := env.find? nb | throwError "{b} is not an inductive type"
  unless ia.numParams == ib.numParams && ia.numIndices == ib.numIndices &&
      ia.ctors.length == ib.ctors.length && ia.levelParams.length == ib.levelParams.length do
    throwError "{a} and {b}: parameters, indices or constructors differ in number"
  let ren (e : Expr) : Expr := e.replace fun t => match t with
    | .const n ls =>
      if n == na then some (.const nb ls)
      else match ia.ctors.idxOf? n with
        | some i => some (.const (ib.ctors.getD i n) ls)
        | none => none
    | _ => none
  let binders (e : Expr) : List BinderInfo :=
    let rec go (e : Expr) (acc : List BinderInfo) : List BinderInfo :=
      match e with
      | .forallE _ _ body bi => go body (acc ++ [bi])
      | _ => acc
    go e []
  let argNames (e : Expr) (skip : Nat) : List Name :=
    let rec goN (e : Expr) (i : Nat) (acc : List Name) : List Name :=
      match e with
      | .forallE nm _ body _ => goN body (i + 1) (if skip ≤ i then acc ++ [nm] else acc)
      | _ => acc
    goN e 0 []
  unless ren ia.type == ib.type do throwError "{a} and {b}: the types differ"
  for (ca, cb) in ia.ctors.zip ib.ctors do
    unless ca.getString! == cb.getString! do throwError "constructor names differ: {ca}, {cb}"
    let ta := ren (← getConstInfo ca).type
    let tb := (← getConstInfo cb).type
    unless binders ta == binders tb do throwError "{ca}, {cb}: binder kinds differ"
    unless argNames ta ia.numParams == argNames tb ib.numParams do
      throwError "{ca}, {cb}: argument (field) names differ: {argNames ta ia.numParams}, {argNames tb ib.numParams}"
    let ok ← liftTermElabM <| isDefEq ta tb
    unless ok do throwError "constructor types differ:\n  {ca}: {ta}\n  {cb}: {tb}"

/-- Pin a definition's copy to the repository's: `rfl`, or (a recursive definition) the original's
equation lemma, pointwise. -/
syntax "pin_def " ident ident : tactic
macro_rules
  | `(tactic| pin_def $c $f) => do
    let e := Lean.mkIdent (f.getId.str "eq_def")
    `(tactic| first
      | rfl
      | ((repeat' (apply funext; intro)); rw [$e:ident]; unfold $c:ident;
          first | rfl | (split <;> rfl) | (split <;> (try split) <;> rfl) |
            (split <;> (try split) <;> (try split) <;> rfl)))

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

universe u

namespace S2bStatements

open Risch Risch.S2 Risch.Run Risch.S2b
open scoped Differential

/-! ## The theorems (the signed draft's text) -/

section T_rischK₀E_sound
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
theorem rischK₀E_sound (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.SoundE.{u} check) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] {n : ℕ} (T : TowerK K₀ n)
    (f : LvlK K₀ n) (ρ : RealizationK T C L) : (rischK₀E P check T f).Holds ρ :=
  by
  first | (apply _root_.Risch.S2b.rischK₀E_sound <;> assumption) | exact _root_.Risch.S2b.rischK₀E_sound
example : type_of% @S2bStatements.rischK₀E_sound.{u} = type_of% @_root_.Risch.S2b.rischK₀E_sound.{u} := rfl
#same_binders S2bStatements.rischK₀E_sound Risch.S2b.rischK₀E_sound
end T_rischK₀E_sound

section T_rischK₀E_total
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
theorem rischK₀E_total (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.TotalE check) (hreg : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T)
    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) : rischK₀E P check T f ≠ .unknown :=
  by
  first | (apply _root_.Risch.S2b.rischK₀E_total <;> assumption) | exact _root_.Risch.S2b.rischK₀E_total
example : type_of% @S2bStatements.rischK₀E_total = type_of% @_root_.Risch.S2b.rischK₀E_total := rfl
#same_binders S2bStatements.rischK₀E_total Risch.S2b.rischK₀E_total
end T_rischK₀E_total

section T_runXE_log
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
theorem runXE_log (P : RunParamsE K₀) (Q : RunParamsK K₀) (hag : AgreeOnLog P Q) {n : ℕ}
    (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) : runXE P T f = runXK Q T f :=
  by
  first | (apply _root_.Risch.S2b.runXE_log <;> assumption) | exact _root_.Risch.S2b.runXE_log
example : type_of% @S2bStatements.runXE_log = type_of% @_root_.Risch.S2b.runXE_log := rfl
#same_binders S2bStatements.runXE_log Risch.S2b.runXE_log
end T_runXE_log

section T_rischK₀E_log
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
theorem rischK₀E_log (P : RunParamsE K₀) (Q : RunParamsK K₀) (hag : AgreeOnLog P Q)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) :
    rischK₀E P check T f = rischK₀ Q check T f :=
  by
  first | (apply _root_.Risch.S2b.rischK₀E_log <;> assumption) | exact _root_.Risch.S2b.rischK₀E_log
example : type_of% @S2bStatements.rischK₀E_log = type_of% @_root_.Risch.S2b.rischK₀E_log := rfl
#same_binders S2bStatements.rischK₀E_log Risch.S2b.rischK₀E_log
end T_rischK₀E_log

section T_realizationK_exists_exp
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
theorem realizationK_exists_exp {n : ℕ} (T : TowerK K₀ n) (hT : IsRegularTowerK T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),
      ρ.κ = κ :=
  by
  first | (apply _root_.Risch.S2b.realizationK_exists_exp <;> assumption) | exact _root_.Risch.S2b.realizationK_exists_exp
example : type_of% @S2bStatements.realizationK_exists_exp.{u} = type_of% @_root_.Risch.S2b.realizationK_exists_exp.{u} := rfl
#same_binders S2bStatements.realizationK_exists_exp Risch.S2b.realizationK_exists_exp
end T_realizationK_exists_exp

section T_ofQ_agree

theorem ofQ_agree : AgreeOnLog RunParamsE.ofQ RunParamsK.ofQ :=
  by
  first | (apply _root_.Risch.S2b.ofQ_agree <;> assumption) | exact _root_.Risch.S2b.ofQ_agree
example : type_of% @S2bStatements.ofQ_agree = type_of% @_root_.Risch.S2b.ofQ_agree := rfl
#same_binders S2bStatements.ofQ_agree Risch.S2b.ofQ_agree
end T_ofQ_agree

section T_RunParamsE_ofQ_sound

theorem RunParamsE.ofQ_sound : RunParamsE.ofQ.SoundE.{0} checkQ :=
  by
  first | (apply _root_.Risch.S2b.RunParamsE.ofQ_sound <;> assumption) | exact _root_.Risch.S2b.RunParamsE.ofQ_sound
example : type_of% @S2bStatements.RunParamsE.ofQ_sound = type_of% @_root_.Risch.S2b.RunParamsE.ofQ_sound := rfl
#same_binders S2bStatements.RunParamsE.ofQ_sound Risch.S2b.RunParamsE.ofQ_sound
end T_RunParamsE_ofQ_sound

section T_RunParamsE_ofQ_total

theorem RunParamsE.ofQ_total : RunParamsE.ofQ.TotalE checkQ :=
  by
  first | (apply _root_.Risch.S2b.RunParamsE.ofQ_total <;> assumption) | exact _root_.Risch.S2b.RunParamsE.ofQ_total
example : type_of% @S2bStatements.RunParamsE.ofQ_total = type_of% @_root_.Risch.S2b.RunParamsE.ofQ_total := rfl
#same_binders S2bStatements.RunParamsE.ofQ_total Risch.S2b.RunParamsE.ofQ_total
end T_RunParamsE_ofQ_total

section T_rischK₀E_ofQ

theorem rischK₀E_ofQ {n : ℕ} (T : Tower n) (f : Lvl n) :
    kindK (rischK₀E RunParamsE.ofQ checkQ T f) = kindQ (Risch.risch T f) :=
  by
  first | (apply _root_.Risch.S2b.rischK₀E_ofQ <;> assumption) | exact _root_.Risch.S2b.rischK₀E_ofQ
example : type_of% @S2bStatements.rischK₀E_ofQ = type_of% @_root_.Risch.S2b.rischK₀E_ofQ := rfl
#same_binders S2bStatements.rischK₀E_ofQ Risch.S2b.rischK₀E_ofQ
end T_rischK₀E_ofQ

section T_WeakNormEvXG_check_ofQ
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
theorem WeakNormEvXG.check_ofQ [Risch.Run.ToRat K] [FastResultant K] (η : Poly K) (f : Frac K)
    (e : Risch.Exp.WeakNormEvX K) :
    WeakNormEvXG.check (ExpOps.ofQ K) η f ⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, e.r₀, e.A, e.B⟩ =
      e.check η f :=
  by
  first | (apply _root_.Risch.S2b.WeakNormEvXG.check_ofQ <;> assumption) | exact _root_.Risch.S2b.WeakNormEvXG.check_ofQ
example : type_of% @S2bStatements.WeakNormEvXG.check_ofQ = type_of% @_root_.Risch.S2b.WeakNormEvXG.check_ofQ := rfl
#same_binders S2bStatements.WeakNormEvXG.check_ofQ Risch.S2b.WeakNormEvXG.check_ofQ
end T_WeakNormEvXG_check_ofQ

section T_spanToRat_lawful
open Polynomial
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
theorem spanToRat_lawful : @ToRatLawful K₀ _ _ (spanToRatInst K₀) :=
  by
  first | (apply _root_.Risch.S2b.spanToRat_lawful <;> assumption) | exact _root_.Risch.S2b.spanToRat_lawful
example : type_of% @S2bStatements.spanToRat_lawful = type_of% @_root_.Risch.S2b.spanToRat_lawful := rfl
#same_binders S2bStatements.spanToRat_lawful Risch.S2b.spanToRat_lawful
end T_spanToRat_lawful

section T_eval_eq_zero_iff
open Polynomial
variable {K : Type} [Field K] [CharZero K] [ConstSpan K]
theorem eval_eq_zero_iff (g : K[X]) (q : ℚ) :
    g.eval (q : K) = 0 ↔ ∀ j, (coordPoly g j).eval q = 0 :=
  by
  first | (apply _root_.Risch.S2b.eval_eq_zero_iff <;> assumption) | exact _root_.Risch.S2b.eval_eq_zero_iff
example : type_of% @S2bStatements.eval_eq_zero_iff = type_of% @_root_.Risch.S2b.eval_eq_zero_iff := rfl
#same_binders S2bStatements.eval_eq_zero_iff Risch.S2b.eval_eq_zero_iff
end T_eval_eq_zero_iff

section T_ne_zero_iff
open Polynomial
variable {K : Type} [Field K] [CharZero K] [ConstSpan K]
theorem ne_zero_iff (g : K[X]) : g ≠ 0 ↔ ∃ j, coordPoly g j ≠ 0 :=
  by
  first | (apply _root_.Risch.S2b.ne_zero_iff <;> assumption) | exact _root_.Risch.S2b.ne_zero_iff
example : type_of% @S2bStatements.ne_zero_iff = type_of% @_root_.Risch.S2b.ne_zero_iff := rfl
#same_binders S2bStatements.ne_zero_iff Risch.S2b.ne_zero_iff
end T_ne_zero_iff

section T_noPosIntRoot_iff
open Polynomial
variable {K : Type} [Field K] [CharZero K] [ConstSpan K]
theorem noPosIntRoot_iff (g : K[X]) :
    (g ≠ 0 ∧ ∀ n : ℕ, 0 < n → g.eval (n : K) ≠ 0) ↔
      ((∃ j, coordPoly g j ≠ 0) ∧ ∀ n : ℕ, 0 < n → ∃ j, (coordPoly g j).eval (n : ℚ) ≠ 0) :=
  by
  first | (apply _root_.Risch.S2b.noPosIntRoot_iff <;> assumption) | exact _root_.Risch.S2b.noPosIntRoot_iff
example : type_of% @S2bStatements.noPosIntRoot_iff = type_of% @_root_.Risch.S2b.noPosIntRoot_iff := rfl
#same_binders S2bStatements.noPosIntRoot_iff Risch.S2b.noPosIntRoot_iff
end T_noPosIntRoot_iff

section T_noPosIntRootK_iff
open Polynomial
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
theorem noPosIntRootK_iff (g : Poly K₀) :
    noPosIntRootK g = true ↔
      CompPoly.CPolynomial.toPoly g ≠ 0 ∧
        ∀ n : ℕ, 0 < n → (CompPoly.CPolynomial.toPoly g).eval (n : K₀) ≠ 0 :=
  by
  first | (apply _root_.Risch.S2b.noPosIntRootK_iff <;> assumption) | exact _root_.Risch.S2b.noPosIntRootK_iff
example : type_of% @S2bStatements.noPosIntRootK_iff = type_of% @_root_.Risch.S2b.noPosIntRootK_iff := rfl
#same_binders S2bStatements.noPosIntRootK_iff Risch.S2b.noPosIntRootK_iff
end T_noPosIntRootK_iff

section T_noPosIntRootK_ofQ
open Polynomial
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
theorem noPosIntRootK_ofQ (r : Poly ℚ) : noPosIntRootK r = Risch.Exp.noPosIntRootX r :=
  by
  first | (apply _root_.Risch.S2b.noPosIntRootK_ofQ <;> assumption) | exact _root_.Risch.S2b.noPosIntRootK_ofQ
example : type_of% @S2bStatements.noPosIntRootK_ofQ = type_of% @_root_.Risch.S2b.noPosIntRootK_ofQ := rfl
#same_binders S2bStatements.noPosIntRootK_ofQ Risch.S2b.noPosIntRootK_ofQ
end T_noPosIntRootK_ofQ

section T_NoPosIntRootEvK_sound
open Polynomial
variable {K₀ : Type} [Field K₀] [CharZero K₀]
variable {k : Type} [Field k] [Differential k]
theorem NoPosIntRootEvK.sound (ι : K₀ →+* k) {r : k[X]} (e : NoPosIntRootEvK K₀ k)
    (h : e.Check ι r) (n : ℕ) (hn : 0 < n) : r.eval (n : k) ≠ 0 :=
  _root_.Risch.S2b.NoPosIntRootEvK.sound ι e h n hn
example : type_of% @S2bStatements.NoPosIntRootEvK.sound = type_of% @_root_.Risch.S2b.NoPosIntRootEvK.sound := rfl
#same_binders S2bStatements.NoPosIntRootEvK.sound Risch.S2b.NoPosIntRootEvK.sound
end T_NoPosIntRootEvK_sound

section T_NoPosIntRootEvK_ofQ
open Polynomial
variable {K₀ : Type} [Field K₀] [CharZero K₀]
variable {k : Type} [Field k] [Differential k]
theorem NoPosIntRootEvK.ofQ [CharZero k] {r : k[X]} (e : Risch.Rde.NoPosIntRootEv k)
    (h : e.Check r) : NoPosIntRootEvK.Check (K₀ := ℚ) (algebraMap ℚ k) r ⟨e.r₀, e.A, e.B⟩ :=
  by
  first | (apply _root_.Risch.S2b.NoPosIntRootEvK.ofQ <;> assumption) | exact _root_.Risch.S2b.NoPosIntRootEvK.ofQ
example : type_of% @S2bStatements.NoPosIntRootEvK.ofQ = type_of% @_root_.Risch.S2b.NoPosIntRootEvK.ofQ := rfl
#same_binders S2bStatements.NoPosIntRootEvK.ofQ Risch.S2b.NoPosIntRootEvK.ofQ
end T_NoPosIntRootEvK_ofQ

/-! ## The definitions (the repository's bodies, pinned) -/

section D_ExpResC_C

inductive ExpResC_C (K₀ K : Type) [Field K₀] [Field K] [DecidableEq K] where
  | ok (v₀ : Frac K) (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))
  | no
  | err
#same_inductive S2bStatements.ExpResC_C Risch.S2b.ExpResC
end D_ExpResC_C

section D_RdeAnsK_C

inductive RdeAnsK_C (K : Type) where
  | sol (y : K)
  | no
  | err
#same_inductive S2bStatements.RdeAnsK_C Risch.S2b.RdeAnsK
end D_RdeAnsK_C

section D_remEK_C
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
def remEK_C (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Frac K :=
  letI : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum -
    (roots.map (contribK (Frac.C.comp ι))).sum
example : @S2bStatements.remEK_C = @Risch.S2b.remEK := rfl
end D_remEK_C

section D_checkOkEK_C
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
def checkOkEK_C (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Option (Finset ℤ × (ℤ → K)) :=
  letI : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  if roots.all (rootOkC (Frac.C.comp ι)) then Risch.Exp.laurentEntryX (remEK ι η₀ f v₀ logs roots)
  else none
example : @S2bStatements.checkOkEK_C = @Risch.S2b.checkOkEK := rfl
end D_checkOkEK_C

section D_rdeCheckK_C
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
def rdeCheckK_C (fc g y : K) : Bool := decide (y′ + fc * y = g)
example : @S2bStatements.rdeCheckK_C = @Risch.S2b.rdeCheckK := rfl
end D_rdeCheckK_C

section D_stepExpK_C
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
def stepExpK_C (ι : K₀ →+* K) (stage : ExpResC K₀ K) (η₀ : K) (f : Frac K)
    (rde : K → K → RdeAnsK K) (down : K → RunResC K₀ K) : RunResC K₀ (Frac K) :=
  match stage with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots =>
    match checkOkEK ι η₀ f v₀ logs roots with
    | none => .internalError
    | some (s, a) =>
      let rs : List (ℤ × RdeAnsK K) :=
        (s.sort (· ≤ ·)).map fun i => (i, rde ((i : K) * η₀) (a i))
      let bad := rs.any fun r => match r.2 with
        | .err => true
        | .sol y => !rdeCheckK ((r.1 : K) * η₀) (a r.1) y
        | .no => false
      if bad then .internalError else
      match down (a 0) with
      | .int v' logs' roots' =>
        if rs.any (fun r => match r.2 with | .no => true | _ => false) then .no else
        .int (v₀ + (rs.map fun r => match r.2 with
              | .sol y => Frac.C y * Frac.X ^ r.1
              | _ => 0).sum + Frac.C v')
          (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumC.map Frac.C))
      | .no => .no
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented
example : @S2bStatements.stepExpK_C = @Risch.S2b.stepExpK := rfl
end D_stepExpK_C

section D_RunParamsE_C

structure RunParamsE_C (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] extends RunParamsK K₀ where
  /-- the exp level's stage at `T.snoc (exp b)`, `Dt = Db·t` (Hermite, residues, log part) -/
  stageE : {n : ℕ} → (T : TowerK K₀ n) → (b : LvlK K₀ n) → LvlK K₀ (n + 1) →
    ExpResC K₀ (LvlK K₀ n)
  /-- the coefficient RDE `Dy + fc·y = g` on level `T` below an exp step `b` -/
  rdeE : {n : ℕ} → (T : TowerK K₀ n) → (b : LvlK K₀ n) → LvlK K₀ n → LvlK K₀ n →
    RdeAnsK (LvlK K₀ n)
#same_inductive S2bStatements.RunParamsE_C Risch.S2b.RunParamsE
end D_RunParamsE_C

section D_runXE_C
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def runXE_C (P : RunParamsE K₀) : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → RunResC K₀ (LvlK K₀ n)
  | 0, .base, f => baseRunK P.stage0 f
  | _, .snoc T (.log u _), f =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f (fun lc => P.LI T lc (T.D u / u))
      (runXE P T)
  | _, .snoc T (.exp b), f =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    stepExpK (LvlK.cst _) (P.stageE T b f) (T.D b) f (P.rdeE T b) (runXE P T)
example : @S2bStatements.runXE_C = @Risch.S2b.runXE := by pin_def S2bStatements.runXE_C Risch.S2b.runXE
end D_runXE_C

section D_rischK₀E_C
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def rischK₀E_C (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) {n : ℕ}
    (T : TowerK K₀ n) (f : LvlK K₀ n) : RischResultK T f :=
  match check T with
  | .relation w => .invalidTower w
  | .failed => .unknown
  | .regular =>
    match runXE P T f with
    | .int v logs roots =>
      if h : checkTowerIntegralK T f ⟨v, logs, roots⟩ = true then .integral ⟨v, logs, roots⟩ h
      else .unknown
    | .no => .notElementary
    | _ => .unknown
example : @S2bStatements.rischK₀E_C = @Risch.S2b.rischK₀E := rfl
end D_rischK₀E_C

section D_SoundE_C
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
structure SoundE_C (P : RunParamsE K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_no : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.log u hu)) → P.stage T u f = .no →
    ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.log u hu)) C L),
      ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  LI_no : ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), IsRegularTowerK T →
    P.LI T lc w = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK T C L),
      ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w
  stageE_no : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.exp b)) → P.stageE T b f = .no →
    ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.exp b)) C L),
      ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  rdeE_no : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →
    IsRegularTowerK (T.snoc (.exp b)) → P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .no →
    ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK T C L),
      ¬ ∃ y : L, y′ + ρ.ρ ((i : LvlK K₀ n) * T.D b) * y = ρ.ρ g
  check_relation : ∀ {n} (T : TowerK K₀ n) (w : TowerRelationK T), check T = .relation w →
    ¬ IsRegularTowerK T
  check_regular : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T
#same_inductive S2bStatements.SoundE_C Risch.S2b.RunParamsE.SoundE
end D_SoundE_C

section D_TotalE_C
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
structure TotalE_C (P : RunParamsE K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.log u hu)) →
    P.stage T u f = .no ∨ ∃ v₀ logs roots p, P.stage T u f = .ok v₀ logs roots ∧
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  stage0_ok : ∀ f : Frac K₀, ∃ v₀ logs roots p, P.stage0 f = .ok v₀ logs roots ∧
    (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧
    ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  LI_ne_fail : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (lc : LvlK K₀ n),
    IsRegularTowerK (T.snoc (.log u hu)) → P.LI T lc (T.D u / u) ≠ .fail
  LI_sol_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n))
    (b c : LvlK K₀ n), IsRegularTowerK (T.snoc (.log u hu)) →
    P.LI T p.leadingCoeff (T.D u / u) = .sol b c →
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true
  stageE_ok : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)),
    IsRegularTowerK (T.snoc (.exp b)) →
    P.stageE T b f = .no ∨ ∃ v₀ logs roots sa, P.stageE T b f = .ok v₀ logs roots ∧
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots) = some sa ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  rdeE_ok : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →
    IsRegularTowerK (T.snoc (.exp b)) →
    P.rdeE T b ((i : LvlK K₀ n) * T.D b) g ≠ .err ∧
      ∀ y, P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .sol y →
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; rdeCheckK ((i : LvlK K₀ n) * T.D b) g y) = true
  check_ne_failed : ∀ {n} (T : TowerK K₀ n), check T ≠ .failed
#same_inductive S2bStatements.TotalE_C Risch.S2b.RunParamsE.TotalE
end D_TotalE_C

section D_AgreeOnLog_C
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def AgreeOnLog_C (P : RunParamsE K₀) (Q : RunParamsK K₀) : Prop :=
  P.stage0 = Q.stage0 ∧
  ∀ {n} (T : TowerK K₀ n), T.IsLogTower →
    (∀ u f, P.stage T u f = Q.stage T u f) ∧ ∀ lc w, P.LI T lc w = Q.LI T lc w
example : @S2bStatements.AgreeOnLog_C = @Risch.S2b.AgreeOnLog := rfl
end D_AgreeOnLog_C

section D_LogResE_toC_C

def LogResE_toC_C {K : Type} [Field K] [DecidableEq K] :
    Risch.Exp.LogResE K → ExpResC ℚ K
  | .ok v₀ logs roots _ _ => .ok v₀ logs (roots.map RootSumC.ofQ)
  | .no => .no
  | .err => .err
example : @S2bStatements.LogResE_toC_C = @Risch.Exp.LogResE.toC := rfl
end D_LogResE_toC_C

section D_RunParamsE_ofQ_C

def RunParamsE_ofQ_C : RunParamsE ℚ := { RunParamsK.ofQ with
  LI := fun T lc w => match (Risch.P11b.drvs Risch.B1.combFam T).li lc w with
    | some (a, []) => a
    | _ => .fail,
  stageE := fun T b f => letI : Differential (Lvl _) := ⟨T.D⟩
    (Risch.Exp.expLogStage (T.D b) (fun R => [R]) f).toC,
  rdeE := fun T _ fc g => match Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param fc g with
    | .sol y => .sol y
    | .no => .no
    | _ => .err }
example : @S2bStatements.RunParamsE_ofQ_C = @Risch.S2b.RunParamsE.ofQ := rfl
end D_RunParamsE_ofQ_C

section D_kindK_C

def kindK_C {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral"
  | .notElementary => "notElementary"
  | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"
example : @S2bStatements.kindK_C = @Risch.S2b.kindK := rfl
end D_kindK_C

section D_kindQ_C

def kindQ_C {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral .. => "integral"
  | .notElementary => "notElementary"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"
example : @S2bStatements.kindQ_C = @Risch.S2b.kindQ := rfl
end D_kindQ_C

section D_ExpOps_C

structure ExpOps_C (K₀ K : Type) [Field K₀] [Field K] where
  /-- rational reader (integer tests: `intOfG`, `intLimFrom`, `stripG`'s residues) -/
  toRat? : K → Option ℚ
  /-- the monic resultant's coefficients read into `K₀` (`logPartT`, the weak normalizer) -/
  readMonic : Poly K → Option (Poly K₀)
  /-- "nonzero, no positive integer root" over `K₀` (the weak normalizer's check) -/
  posInt : Poly K₀ → Bool
  /-- `K₀[z] → K[z]` -/
  liftP : Poly K₀ → Poly K
  /-- the positive integer roots of a polynomial over `K₀` (the weak normalizer's exponents;
  B-D10 amendment, the lead 2026-12-01; lawful: `ExpOps.PosIntRootsLawful`) -/
  posIntRoots : Poly K₀ → List ℚ
#same_inductive S2bStatements.ExpOps_C Risch.S2b.ExpOps
end D_ExpOps_C

section D_ExpOps_ofQ_C

def ExpOps_ofQ_C (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.Run.ToRat K] :
    ExpOps ℚ K :=
  ⟨Risch.Run.ToRat.toRat?, Risch.Run.readMonic, Risch.Exp.noPosIntRootX, toK K, posIntRootsQ⟩
example : @S2bStatements.ExpOps_ofQ_C = @Risch.S2b.ExpOps.ofQ := rfl
end D_ExpOps_ofQ_C

section D_WeakNormEvXG_C

structure WeakNormEvXG_C (K₀ K : Type) [Field K₀] [Field K] where
  sp : SplitEvX K
  g1 : GcdEvX K
  g2 : GcdEvX K
  c : Poly K
  a : Poly K
  b : Poly K
  rs : GcdEvX K
  r₀ : Poly K₀
  A : Poly K
  B : Poly K
#same_inductive S2bStatements.WeakNormEvXG_C Risch.S2b.WeakNormEvXG
end D_WeakNormEvXG_C

section D_WeakNormEvXG_check_C
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
def WeakNormEvXG_check_C {K₀ : Type} [Field K₀] [FastResultant K] (ops : ExpOps K₀ K) (η : Poly K)
    (f : Frac K) (e : WeakNormEvXG K₀ K) : Bool :=
  e.sp.check η f.1.den && e.g1.check e.sp.dn (Poly.polyDM η e.sp.dn) &&
    e.g2.check e.g1.qa e.g1.g && decide (f.1.den = e.g2.qa * e.c) &&
    decide (f.1.num = e.a * e.c + e.b * e.g2.qa) &&
    e.rs.check (rtResultantF e.a (Poly.polyDM η e.g2.qa) e.g2.qa)
      (CompPoly.CPolynomial.derivative (rtResultantF e.a (Poly.polyDM η e.g2.qa) e.g2.qa)) &&
    decide (ops.liftP e.r₀ = e.A * e.rs.qa + e.B * dz e.rs.qa) && ops.posInt e.r₀
example : @S2bStatements.WeakNormEvXG_check_C = @Risch.S2b.WeakNormEvXG.check := rfl
end D_WeakNormEvXG_check_C

section D_spanToRat_C
open Polynomial
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
def spanToRat_C (c : K₀) : Option ℚ :=
  let F : List K₀ := [1, c]
  let v1 := ConstSpan.frame F 1
  let vc := ConstSpan.frame F c
  match (List.finRange (ConstSpan.width F)).find? (fun j => v1 j ≠ 0) with
  | none => none
  | some j =>
    let q := vc j / v1 j
    if (List.finRange (ConstSpan.width F)).all (fun i => vc i = q * v1 i) then some q else none
example : @S2bStatements.spanToRat_C = @Risch.S2b.spanToRat := rfl
end D_spanToRat_C

section D_fam_C
open Polynomial
variable {K : Type} [Field K] [CharZero K] [ConstSpan K]
noncomputable def fam_C (g : K[X]) : List K := (List.range (g.natDegree + 1)).map g.coeff
example : @S2bStatements.fam_C = @Risch.S2b.fam := rfl
end D_fam_C

section D_coordPoly_C
open Polynomial
variable {K : Type} [Field K] [CharZero K] [ConstSpan K]
noncomputable def coordPoly_C (g : K[X]) (j : Fin (ConstSpan.width (fam g))) : ℚ[X] :=
  ∑ i ∈ Finset.range (g.natDegree + 1), C (ConstSpan.frame (fam g) (g.coeff i) j) * X ^ i
example : @S2bStatements.coordPoly_C = @Risch.S2b.coordPoly := rfl
end D_coordPoly_C

section D_coeffFam_C
open Polynomial
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
def coeffFam_C (g : Poly K₀) : List K₀ := (List.range (g.natDegree + 1)).map g.coeff
example : @S2bStatements.coeffFam_C = @Risch.S2b.coeffFam := rfl
end D_coeffFam_C

section D_coordPolys_C
open Polynomial
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
def coordPolys_C (g : Poly K₀) : List (Poly ℚ) :=
  (List.finRange (ConstSpan.width (coeffFam g))).map fun j =>
    CompPoly.CPolynomial.ofArray
      ((List.range (g.natDegree + 1)).map fun i => ConstSpan.frame (coeffFam g) (g.coeff i) j).toArray
example : @S2bStatements.coordPolys_C = @Risch.S2b.coordPolys := rfl
end D_coordPolys_C

section D_noPosIntRootK_C
open Polynomial
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
def noPosIntRootK_C (g : Poly K₀) : Bool :=
  match (coordPolys g).find? (· ≠ 0) with
  | none => false
  | some g₀ => (List.range (Risch.Exp.cauchyBoundX g₀)).all fun i =>
      (coordPolys g).any fun gj => gj.eval ((i + 1 : ℕ) : ℚ) ≠ 0
example : @S2bStatements.noPosIntRootK_C = @Risch.S2b.noPosIntRootK := rfl
end D_noPosIntRootK_C

section D_NoPosIntRootEvK_C
open Polynomial
structure NoPosIntRootEvK_C (K₀ k : Type) [Field K₀] [Field k] where
  r₀ : K₀[X]
  A : k[X]
  B : k[X]
#same_inductive S2bStatements.NoPosIntRootEvK_C Risch.S2b.NoPosIntRootEvK
end D_NoPosIntRootEvK_C

section D_NoPosIntRootEvK_Check_C
open Polynomial
variable {K₀ : Type} [Field K₀] [CharZero K₀]
variable {k : Type} [Field k] [Differential k]
def NoPosIntRootEvK_Check_C (ι : K₀ →+* k) (r : k[X]) (e : NoPosIntRootEvK K₀ k) : Prop :=
  e.r₀.map ι = e.A * r + e.B * Differential.mapCoeffs r ∧ e.r₀ ≠ 0 ∧
    ∀ n : ℕ, 0 < n → e.r₀.eval (n : K₀) ≠ 0
example : @S2bStatements.NoPosIntRootEvK_Check_C = @Risch.S2b.NoPosIntRootEvK.Check := rfl
end D_NoPosIntRootEvK_Check_C

section D_ExpOps_span_C

def ExpOps_span_C (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ToConst K₀ K] (ι : K₀ →+* K) : ExpOps K₀ K :=
  ⟨fun x => (ToConst.toConst? x : Option K₀).bind spanToRat, readMonicK,
    noPosIntRootK, CompPoly.CPolynomial.mapRingHom ι, posIntRootsK⟩
example : @S2bStatements.ExpOps_span_C = @Risch.S2b.ExpOps.span := rfl
end D_ExpOps_span_C

/-! B-D10's amendment (the lead, 2026-12-01; stage S2b-E): `posIntRoots`, its two instances, its
lawfulness and the lawfulness of both instances. The amendment's text was signed off in the lead's
message, not in the v3.4 draft; these copies are the repository's text as signed. -/

section D_posIntRootsQ_C
def posIntRootsQ_C (r₀ : Poly ℚ) : List ℚ :=
  let fast := Poly.fastRationalRoots r₀
  let p₁ := Poly.deflateRoots r₀ fast
  let slow := if p₁.natDegree = 0 ∨ (Poly.noRootPrime p₁).isSome then [] else Poly.rationalRoots p₁
  (fast ++ slow).dedup.filter fun (n : ℚ) => decide (0 < n ∧ n.den = 1)
example : @S2bStatements.posIntRootsQ_C = @Risch.S2b.posIntRootsQ := rfl
end D_posIntRootsQ_C

section D_posIntRootsK_C
def posIntRootsK_C {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    (g : Poly K₀) : List ℚ :=
  match (coordPolys g).find? (· ≠ 0) with
  | none => []
  | some g₀ => (List.range (Risch.Exp.cauchyBoundX g₀)).filterMap fun i =>
      if (coordPolys g).all (fun gj => decide (gj.eval ((i + 1 : ℕ) : ℚ) = 0)) then
        some ((i + 1 : ℕ) : ℚ)
      else none
example : @S2bStatements.posIntRootsK_C = @Risch.S2b.posIntRootsK := rfl
end D_posIntRootsK_C

section D_ExpOps_PosIntRootsLawful_C
structure ExpOps_PosIntRootsLawful_C {K₀ K : Type} [Field K₀] [DecidableEq K₀] [Field K]
    (ops : ExpOps K₀ K) : Prop where
  sound : ∀ (g : Poly K₀) (q : ℚ), q ∈ ops.posIntRoots g →
    0 < q ∧ q.den = 1 ∧ (CompPoly.CPolynomial.toPoly g).eval (q : K₀) = 0
  complete : ∀ (g : Poly K₀), (CompPoly.CPolynomial.toPoly g).eval 0 ≠ 0 →
    ∀ n : ℕ, 0 < n → (CompPoly.CPolynomial.toPoly g).eval (n : K₀) = 0 →
      (n : ℚ) ∈ ops.posIntRoots g
#same_inductive S2bStatements.ExpOps_PosIntRootsLawful_C Risch.S2b.ExpOps.PosIntRootsLawful
end D_ExpOps_PosIntRootsLawful_C

section T_ExpOps_ofQ_lawful
theorem ExpOps.ofQ_lawful (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.Run.ToRat K] :
    (ExpOps.ofQ K).PosIntRootsLawful :=
  by
  first | (apply _root_.Risch.S2b.ExpOps.ofQ_lawful <;> assumption) | exact _root_.Risch.S2b.ExpOps.ofQ_lawful K
example : type_of% @S2bStatements.ExpOps.ofQ_lawful = type_of% @_root_.Risch.S2b.ExpOps.ofQ_lawful := rfl
#same_binders S2bStatements.ExpOps.ofQ_lawful Risch.S2b.ExpOps.ofQ_lawful
end T_ExpOps_ofQ_lawful

section T_ExpOps_span_lawful
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
theorem ExpOps.span_lawful (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ToConst K₀ K]
    (ι : K₀ →+* K) : (ExpOps.span K₀ K ι).PosIntRootsLawful :=
  by
  first | (apply _root_.Risch.S2b.ExpOps.span_lawful <;> assumption) | exact _root_.Risch.S2b.ExpOps.span_lawful K ι
example : type_of% @S2bStatements.ExpOps.span_lawful = type_of% @_root_.Risch.S2b.ExpOps.span_lawful := rfl
#same_binders S2bStatements.ExpOps.span_lawful Risch.S2b.ExpOps.span_lawful
end T_ExpOps_span_lawful

/-! Stage S2b-E1 (the lead's decision (R3), 2026-12-01): limited integration on non-log towers generic
in the oracle (`liNonLogOrcK`, with `paramPrimXK`), and the B1 system over `K₀` (necessity by
`cc_tower` with a general `γ`, sufficiency, the uniqueness of `m` and `r`, `w_linIndep`). The
theorems' text is `notes/decisions/0051-draft/v3.4/E1.lean`, signed off at E1's gate; four of them
(`sumLogsK_split`, `b1_systemK_suff`, `b1_systemK_m_unique`, `b1_systemK`) as amended by S2b-E1b's
decision 1 (`hco` on the logs' coefficients; the lead, 2026-12-02), from
`notes/decisions/0051-draft/e1b/Draft.lean`. -/

section D_sumLogsK_C
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
def sumLogsK_C {n : ℕ} (T : TowerK K n) (ls : List (K × LvlK K n)) : LvlK K n :=
  (ls.map fun p => LvlK.cst n p.1 * (T.D p.2 / p.2)).sum
example : @S2bStatements.sumLogsK_C = @Risch.S2b.sumLogsK := rfl
end D_sumLogsK_C

section D_compLogs_C
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
def compLogs_C {n s : ℕ} (T : TowerK K n) (co : K → Fin s → ℚ) (l : Fin s)
    (ls : List (K × LvlK K n)) : LvlK K n :=
  (ls.map fun p => ((co p.1 l : ℚ) : LvlK K n) * (T.D p.2 / p.2)).sum
example : @S2bStatements.compLogs_C = @Risch.S2b.compLogs := rfl
end D_compLogs_C

section D_liNonLogOrcK_C
open Risch.P11b Risch.Exp
def liNonLogOrcK_C {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀]
    [FastResultant K₀] [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]
    (ops0 : ExpOps K₀ K₀) (ops : ∀ n, ExpOps K₀ (LvlK K₀ n))
    (liLog : ∀ {n : ℕ}, TowerK K₀ n → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n))
    (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) :
    LIAnswer (LvlK K₀ n) :=
  match (drvsK ops0 ops (fun T => Risch.PF.logTowerB T) liLog orc T).li lc w with
  | some (a, []) => a
  | _ => .fail
example : @S2bStatements.liNonLogOrcK_C = @Risch.S2b.liNonLogOrcK := rfl
end D_liNonLogOrcK_C

section D_paramPrimXK_C
open Risch.P11b Risch.Exp Risch.Rde CompPoly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
def paramPrimXK_C {K₀ : Type} [Field K₀] [DecidableEq K₀] [FastResultant K]
    (ops : Risch.S2b.ExpOps K₀ K) (η₀ : K) (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) : Option (ParamRdeAns (Frac K) m × List Q) :=
  let tp : Poly K := CPolynomial.C η₀
  let q := (Risch.S2b.weakNormWitGK ops tp (splitWit tp) f).1
  viaWeak tp q (fun f' _ g' => paramPrimX0 η₀ li ld below f' g') f g
example : @S2bStatements.paramPrimXK_C = @Risch.P11b.paramPrimXK := rfl
end D_paramPrimXK_C

section T_sumLogsK_split
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem sumLogsK_split {n s : ℕ} (T : TowerK K n) (γ : Fin s → K) (co : K → Fin s → ℚ)
    (ls : List (K × LvlK K n)) (hco : ∀ p ∈ ls, p.1 = ∑ l, (co p.1 l : K) * γ l) :
    sumLogsK T ls = ∑ l, LvlK.cst n (γ l) * compLogs T co l ls :=
  by
  first | (apply _root_.Risch.S2b.sumLogsK_split <;> assumption) | exact _root_.Risch.S2b.sumLogsK_split
example : type_of% @S2bStatements.sumLogsK_split = type_of% @_root_.Risch.S2b.sumLogsK_split := rfl
#same_binders S2bStatements.sumLogsK_split Risch.S2b.sumLogsK_split
end T_sumLogsK_split

section T_w_linIndep
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem w_linIndep : ∀ {n : ℕ} (T : TowerK K n), IsRegularTowerK T → ∀ q : Fin n → ℚ,
    combQK q T.w = 0 → q = 0 :=
  by
  first | (apply _root_.Risch.S2b.w_linIndep <;> assumption) | exact _root_.Risch.S2b.w_linIndep
example : type_of% @S2bStatements.w_linIndep = type_of% @_root_.Risch.S2b.w_linIndep := rfl
#same_binders S2bStatements.w_linIndep Risch.S2b.w_linIndep
end T_w_linIndep

section T_b1_systemK_suff
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem b1_systemK_suff {n s : ℕ} (T : TowerK K n)
    (γ : Fin (s + 1) → K) (hγ0 : γ 0 = 1) (co : K → Fin (s + 1) → ℚ)
    (η α vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (m : ℤ) (r : Fin (s + 1) → Fin n → ℚ) (z : LvlK K n)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hC : compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w = T.D z / z) :
    α = (m : LvlK K n) * η + T.D z / z :=
  by
  first | (apply _root_.Risch.S2b.b1_systemK_suff <;> assumption) | exact _root_.Risch.S2b.b1_systemK_suff
example : type_of% @S2bStatements.b1_systemK_suff = type_of% @_root_.Risch.S2b.b1_systemK_suff := rfl
#same_binders S2bStatements.b1_systemK_suff Risch.S2b.b1_systemK_suff
end T_b1_systemK_suff

section T_b1_systemK_r_unique
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem b1_systemK_r_unique {n s : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (γ : Fin (s + 1) → K) (hγ : LinearIndependent ℚ γ)
    (co : K → Fin (s + 1) → ℚ) (vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (m : ℚ) (r r' : Fin (s + 1) → Fin n → ℚ)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hA' : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r' l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hB' : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r' l) T.w = 0) :
    r = r' :=
  _root_.Risch.S2b.b1_systemK_r_unique T hT γ hγ co vη vα Lη Lα m r r' hA hA' hB hB'
example : type_of% @S2bStatements.b1_systemK_r_unique = type_of% @_root_.Risch.S2b.b1_systemK_r_unique := rfl
#same_binders S2bStatements.b1_systemK_r_unique Risch.S2b.b1_systemK_r_unique
end T_b1_systemK_r_unique

section T_b1_systemK_m_unique
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem b1_systemK_m_unique {n s : ℕ} (T : TowerK K n)
    (γ : Fin (s + 1) → K) (hγ0 : γ 0 = 1) (co : K → Fin (s + 1) → ℚ)
    (η vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l) (hLη : ∀ p ∈ Lη, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη)
    (hηr : letI : Differential (LvlK K n) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (m m' : ℚ) (r r' : Fin (s + 1) → Fin n → ℚ)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hA' : T.D vα - (m' : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r' l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hB' : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m' : LvlK K n) * compLogs T co l Lη + combQK (r' l) T.w = 0) :
    m = m' :=
  _root_.Risch.S2b.b1_systemK_m_unique T γ hγ0 co η vη vα Lη Lα hco hLη hη hηr m m' r r' hA hA' hB hB'
example : type_of% @S2bStatements.b1_systemK_m_unique = type_of% @_root_.Risch.S2b.b1_systemK_m_unique := rfl
#same_binders S2bStatements.b1_systemK_m_unique Risch.S2b.b1_systemK_m_unique
end T_b1_systemK_m_unique

section T_b1_systemK
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
theorem b1_systemK {n s : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (γ : Fin (s + 1) → K) (hγ : LinearIndependent ℚ γ) (hγ0 : γ 0 = 1)
    (co : K → Fin (s + 1) → ℚ)
    (η α vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l)
    (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (m : ℤ) (z : LvlK K n) (hz : z ≠ 0) (hsol : α = (m : LvlK K n) * η + T.D z / z) :
    ∃ r : Fin (s + 1) → Fin n → ℚ,
      T.D vα - (m : LvlK K n) * T.D vη =
          ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w ∧
      (∀ l : Fin (s + 1), l ≠ 0 →
          compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0) ∧
      compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w = T.D z / z :=
  by
  first | (apply _root_.Risch.S2b.b1_systemK <;> assumption) | exact _root_.Risch.S2b.b1_systemK
example : type_of% @S2bStatements.b1_systemK = type_of% @_root_.Risch.S2b.b1_systemK := rfl
#same_binders S2bStatements.b1_systemK Risch.S2b.b1_systemK
end T_b1_systemK

section T_liNonLogOrcK_ofQ
open Risch.P11b Risch.Exp
theorem liNonLogOrcK_ofQ (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (lc w : Lvl n) :
    liNonLogOrcK (ExpOps.ofQ ℚ) (fun n => ExpOps.ofQ (Lvl n)) (fun T => limitedIntegrateX T) orc T
        lc w =
      match (drvs orc T).li lc w with
      | some (a, []) => a
      | _ => .fail :=
  by
  first | (apply _root_.Risch.S2b.liNonLogOrcK_ofQ <;> assumption) | exact _root_.Risch.S2b.liNonLogOrcK_ofQ
example : type_of% @S2bStatements.liNonLogOrcK_ofQ = type_of% @_root_.Risch.S2b.liNonLogOrcK_ofQ := rfl
#same_binders S2bStatements.liNonLogOrcK_ofQ Risch.S2b.liNonLogOrcK_ofQ
end T_liNonLogOrcK_ofQ

/-! Stage S2b-E1b-K1 (the lead, 2026-12-02): `IsK₀LogForm` (ADR 0051 M-2), E1b-K-D1 `PLDQ.K0Log`,
E1b-K-D2 `DrvQK`, B1 over `K₀`'s definitions E1b-D1–D12 (`Risch/S2b/B1K.lean`, moved verbatim from the
signed draft), and the theorems E1b-K-S1 `drvsK_k0log`, E1b-S2 `b1TargetK_some`, E1b-S4
`nthRootCK_sound` in their signed text (`notes/decisions/0051-draft/e1b/SignedK1.lean`); stage E1b-K2's
E1b-S1 `b1TargetK_none`, E1b-S5 `nthRootCK_complete`, E1b-S6 `b1CoreK_correct`, E1b-S7 `b1FamK_correct`
(`notes/decisions/0051-draft/e1b/SignedK2.lean`); stage E1b-T2's `DecidesBelowK` (pinned from the
repository), E1b-T-S1 `drvsK_total_k0`, E1b-T-S2 `runXE_dynOrc_int_or_no`
(`notes/decisions/0051-draft/e1b/SignedT2.lean`); stage E1b-T3's amended B-D8a/b/d and B-D8
(`liNonLogK`, `liDyn`, `rdeDynK`, `RunParamsE.dyn`, pinned from the repository), E1b-K-S2 `b1AtK_k0log`,
B-S7 `RunParamsE.dyn_total` and `dyn_total_FQ` (`notes/decisions/0051-draft/e1b/SignedT3.lean`); stage
E1b-i′'s E1b-S3 `b1TargetK_ofQ` and `isK₀LogForm_not_c1` (`notes/decisions/0051-draft/e1b/SignedI1.lean`); stage E1b-ii′'s `LIKind`, `liKind` (pinned from the
repository), B-S5d `liNonLogK_ofQ` and B-S5e `rdeDynK_ofQ` (`notes/decisions/0051-draft/e1b/SignedII.lean`); E2-c's N4
`weakNormEvForGK_r0_eval_zero`, E2-e's E2-S1 `RunParamsE.dynOrc_sound` and B-S6 `RunParamsE.dyn_sound`
(`notes/decisions/0051-draft/e1b/SignedE2.lean`). -/

section D_IsK₀LogForm_C
variable {K₀ : Type*} [Field K₀] {k : Type*} [Field k] [Differential k]
def IsK₀LogForm_C (ι : K₀ →+* k) (α : k) : Prop :=
  ∃ (c : k) (hs : List (K₀ × k)), (∀ p ∈ hs, p.2 ≠ 0) ∧
    α = c′ + (hs.map fun p => ι p.1 * (p.2′ / p.2)).sum
example : @S2bStatements.IsK₀LogForm_C = @Risch.QLog.IsK₀LogForm := rfl
end D_IsK₀LogForm_C

section D_PLDQ_K0Log_C
open Risch.QLog
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def PLDQ_K0Log_C {n : ℕ} {T : TowerK K₀ n} (q : PLDQ T) : Prop :=
  letI : Differential (LvlK K₀ q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  IsK₀LogForm (LvlK.cst q.j) q.α
example : @S2bStatements.PLDQ_K0Log_C = @Risch.PLDQ.K0Log := rfl
end D_PLDQ_K0Log_C

section D_lvlToRatK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
@[instance_reducible] def lvlToRatK_C (n : ℕ) : ToRat (LvlK K₀ n) :=
  ⟨fun x => (ToConst.toConst? x : Option K₀).bind spanToRat⟩
example : @S2bStatements.lvlToRatK_C = @Risch.S2b.E1b.lvlToRatK := rfl
end D_lvlToRatK_C

section D_OracleCorrectAllK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def OracleCorrectAllK_C (orc : ElemOracleFamK K₀) : Prop :=
  ∀ {j : ℕ} (T : TowerK K₀ j), IsRegularTowerK T → ∀ η α : LvlK K₀ j,
    (letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    match orc T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : LvlK K₀ j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True
example : @S2bStatements.OracleCorrectAllK_C = @Risch.S2b.E1b.OracleCorrectAllK := rfl
end D_OracleCorrectAllK_C

section D_drvsOrcK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def drvsOrcK_C (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) :=
  drvsK (ExpOps.span K₀ K₀ (RingHom.id K₀)) (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n))
    (fun T => Risch.PF.logTowerB T) (fun T lc w => limitedIntegrateXK T lc w) orc T
example : @S2bStatements.drvsOrcK_C = @Risch.S2b.E1b.drvsOrcK := rfl
end D_drvsOrcK_C

section D_rdeDynOrcK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def rdeDynOrcK_C (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) (_b fc g : LvlK K₀ n) :
    RdeAnsK (LvlK K₀ n) :=
  match rdeFromParamK (ToRat.toRat? (K := LvlK K₀ n)) (drvsOrcK orc T).param fc g with
  | .sol y => .sol y
  | .no => .no
  | _ => .err
example : @S2bStatements.rdeDynOrcK_C = @Risch.S2b.E1b.rdeDynOrcK := rfl
end D_rdeDynOrcK_C

section D_liDynOrcK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def liDynOrcK_C (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) :
    LIAnswer (LvlK K₀ n) :=
  if Risch.PF.logTowerB T then limitedIntegrateXK T lc w
  else liNonLogOrcK (ExpOps.span K₀ K₀ (RingHom.id K₀))
    (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n)) (fun T lc w => limitedIntegrateXK T lc w)
    orc T lc w
example : @S2bStatements.liDynOrcK_C = @Risch.S2b.E1b.liDynOrcK := rfl
end D_liDynOrcK_C

section D_RunParamsE_dynOrc_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def RunParamsE_dynOrc_C (F : RootFinder K₀) (orc : ElemOracleFamK K₀) : RunParamsE K₀ where
  toRunParamsK := RunParamsK.ofFP (@FactorProducer.dynR K₀ _ _ K₀ _ _ (selfConst K₀) F)
    (fun n => FactorProducer.dynR K₀ (LvlK K₀ n) F) (fun T lc w => liDynOrcK orc T lc w)
  stageE T b f :=
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    expLogStageK (LvlK.cst _) (FactorProducer.dynR K₀ (LvlK K₀ _) F) (T.D b) f
  rdeE T b fc g := rdeDynOrcK orc T b fc g
example : @S2bStatements.RunParamsE_dynOrc_C = @Risch.S2b.E1b.RunParamsE.dynOrc := rfl
end D_RunParamsE_dynOrc_C

section D_IntOutK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
inductive IntOutK_C {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) where
  | int (c : TowerIntegralCertK T f)
  | no
  | other
#same_inductive S2bStatements.IntOutK_C Risch.S2b.E1b.IntOutK
end D_IntOutK_C

section D_integrateWithK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def integrateWithK_C (F : RootFinder K₀) (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n)
    (f : LvlK K₀ n) : IntOutK T f :=
  match runXE (RunParamsE.dynOrc F orc) T f with
  | .int v logs roots =>
    if checkTowerIntegralK T f ⟨v, logs, roots⟩ = true then .int ⟨v, logs, roots⟩ else .other
  | .no => .no
  | _ => .other
example : @S2bStatements.integrateWithK_C = @Risch.S2b.E1b.integrateWithK := rfl
end D_integrateWithK_C

section D_selBasisK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def selBasisK_C (cs : List K₀) : List K₀ :=
  let F := 1 :: cs
  let vec (c : K₀) : Array ℚ := Array.ofFn (ConstSpan.frame F c)
  F.foldl (fun acc c =>
    let A : Array (Array ℚ) :=
      (Array.range (ConstSpan.width F)).map fun i => (acc.map fun a => (vec a).getD i 0).toArray
    match Risch.Linear.solveArr (ConstSpan.width F) acc.length A (vec c) with
    | .inl _ => acc
    | .inr _ => acc ++ [c]) []
example : @S2bStatements.selBasisK_C = @Risch.S2b.E1b.selBasisK := rfl
end D_selBasisK_C

section D_coordsK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def coordsK_C (cs B : List K₀) (c : K₀) : Fin B.length → ℚ :=
  let F := 1 :: cs
  let vec (x : K₀) : Array ℚ := Array.ofFn (ConstSpan.frame F x)
  let A : Array (Array ℚ) :=
    (Array.range (ConstSpan.width F)).map fun i => (B.map fun a => (vec a).getD i 0).toArray
  match Risch.Linear.solveArr (ConstSpan.width F) B.length A (vec c) with
  | .inl x => Risch.Linear.Arr.toVec B.length x
  | .inr _ => 0
example : @S2bStatements.coordsK_C = @Risch.S2b.E1b.coordsK := rfl
end D_coordsK_C

section D_compB_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def compB_C {n : ℕ} (T : TowerK K₀ n) (cs B : List K₀) (l : Fin B.length) (ls : List (K₀ × LvlK K₀ n)) :
    LvlK K₀ n :=
  (ls.map fun p => ((coordsK cs B p.1 l : ℚ) : LvlK K₀ n) * (T.D p.2 / p.2)).sum
example : @S2bStatements.compB_C = @Risch.S2b.E1b.compB := rfl
end D_compB_C

section D_b1RowsK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def b1RowsK_C {n : ℕ} (T : TowerK K₀ n) (cs B : List K₀) (vη vα : LvlK K₀ n)
    (Lη Lα : List (K₀ × LvlK K₀ n)) : List (Fin (1 + B.length * n + 1) → ℚ) :=
  let famA : Fin (1 + B.length * n) → LvlK K₀ n := fun k =>
    if (k : ℕ) = 0 then T.D vη else
      let q := ((k : ℕ) - 1) / n
      let i := ((k : ℕ) - 1) % n
      if h : q < B.length ∧ i < n then LvlK.cst n (B.get ⟨q, h.1⟩) * T.w ⟨i, h.2⟩ else 0
  let rowsA := flatQS n (Fin.snoc famA (T.D vα))
  let rowsB := ((List.finRange B.length).filter (fun l : Fin B.length => decide (l.val ≠ 0))).flatMap fun l =>
    let famB : Fin (1 + B.length * n) → LvlK K₀ n := fun k =>
      if (k : ℕ) = 0 then compB T cs B l Lη else
        let q := ((k : ℕ) - 1) / n
        let i := ((k : ℕ) - 1) % n
        if h : q = (l : ℕ) ∧ i < n then -T.w ⟨i, h.2⟩ else 0
    flatQS n (Fin.snoc famB (compB T cs B l Lα))
  rowsA ++ rowsB
example : @S2bStatements.b1RowsK_C = @Risch.S2b.E1b.b1RowsK := rfl
end D_b1RowsK_C

section D_b1TargetK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def b1TargetK_C {j : ℕ} (T : TowerK K₀ j) {η α : LvlK K₀ j} (cη : TowerIntegralCertK T η)
    (cα : TowerIntegralCertK T α) : Option (ℤ × ℕ × LvlK K₀ j) :=
  let cs := (cη.logs ++ cα.logs).map (·.1)
  let B := selBasisK cs
  let M := 1 + B.length * j
  let rows := b1RowsK T cs B cη.v cα.v cη.logs cα.logs
  let A : Array (Array ℚ) := (rows.map fun row => Array.ofFn fun k : Fin M => row k.castSucc).toArray
  let b : Array ℚ := (rows.map fun row => row (Fin.last M)).toArray
  match Risch.Linear.solveArr rows.length M A b with
  | .inr _ => none
  | .inl x =>
    let sol := Risch.Linear.Arr.toVec M x
    let m : ℚ := sol ⟨0, by omega⟩
    if m.den ≠ 1 then none else
    let r0 : Fin j → ℚ := fun i => if h : 1 + (i : ℕ) < M then sol ⟨1 + i, h⟩ else 0
    let c0 (c : K₀) : ℚ := if h : 0 < B.length then coordsK cs B c ⟨0, h⟩ else 0
    let qs := (List.ofFn r0) ++ cα.logs.map (fun p => c0 p.1) ++ cη.logs.map (fun p => m * c0 p.1)
    let N : ℕ := Risch.B1.denList qs
    let e : ℚ → ℤ := fun q => ((N : ℚ) * q).num
    let pw (p : ℤ × LvlK K₀ j) : LvlK K₀ j := p.2 ^ p.1
    some (m.num, N, (((List.ofFn fun i => (e (r0 i), T.rad i)) ++
      cα.logs.map (fun p => (e (c0 p.1), p.2)) ++
      cη.logs.map (fun p => (e (-(m * c0 p.1)), p.2))).map pw).prod)
example : @S2bStatements.b1TargetK_C = @Risch.S2b.E1b.b1TargetK := rfl
end D_b1TargetK_C

section D_nthRootCK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def nthRootCK_C : (k : ℕ) → ℕ → LvlK K₀ k → Option (LvlK K₀ k)
  | 0, N, u => (Risch.B1.rootFrac N (fun _ => some 1) (ofL0K u)).map toL0K
  | k + 1, N, u => (Risch.B1.rootFrac N (nthRootCK k N) (ofLK u)).map toLK
example : @S2bStatements.nthRootCK_C = @Risch.S2b.E1b.nthRootCK := by pin_def S2bStatements.nthRootCK_C Risch.S2b.E1b.nthRootCK
end D_nthRootCK_C

section D_b1CoreK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def b1CoreK_C {j : ℕ} (T : TowerK K₀ j) (η α : LvlK K₀ j) (iη : IntOutK T η) (iα : IntOutK T α) :
    ExpLogDerivAns (LvlK K₀ j) :=
  if α = 0 then .yes 0 1 else
  match iη with
  | .int cη =>
    if cη.roots ≠ [] then .undecided else
    match iα with
    | .no => .no
    | .int cα =>
      if cα.roots ≠ [] then .undecided else
      match b1TargetK T cη cα with
      | none => .no
      | some (m, N, u) =>
        match nthRootCK j N u with
        | some z => if z ≠ 0 ∧ α = (m : LvlK K₀ j) * η + T.D z / z then .yes m z else .undecided
        | none => .no
    | .other => .undecided
  | _ => .undecided
example : @S2bStatements.b1CoreK_C = @Risch.S2b.E1b.b1CoreK := rfl
end D_b1CoreK_C

section D_b1AtK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def b1AtK_C (F : RootFinder K₀) : (j : ℕ) → TowerK K₀ j → LvlK K₀ j → LvlK K₀ j →
    ExpLogDerivAns (LvlK K₀ j)
  | j, T, η, α =>
    let below : ElemOracleFamK K₀ := fun {i} T' η' α' =>
      if h : i < j then b1AtK F i T' η' α' else .undecided
    if α = 0 then .yes 0 1 else
    b1CoreK T η α (integrateWithK F below T η) (integrateWithK F below T α)
example : @S2bStatements.b1AtK_C = @Risch.S2b.E1b.b1AtK := by pin_def S2bStatements.b1AtK_C Risch.S2b.E1b.b1AtK
end D_b1AtK_C

section D_b1BelowK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def b1BelowK_C (F : RootFinder K₀) (j : ℕ) : ElemOracleFamK K₀ := fun {i} T' η' α' =>
  if i < j then b1AtK F i T' η' α' else .undecided
example : @S2bStatements.b1BelowK_C = @Risch.S2b.E1b.b1BelowK := rfl
end D_b1BelowK_C

section D_b1FamK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def b1FamK_C (F : RootFinder K₀) : ElemOracleFamK K₀ := fun {j} T => b1AtK F j T
example : @S2bStatements.b1FamK_C = @Risch.S2b.E1b.b1FamK := rfl
end D_b1FamK_C

section D_combFamK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def combFamK_C (F : RootFinder K₀) : ElemOracleFamK K₀ := b1FamK F
example : @S2bStatements.combFamK_C = @Risch.S2b.E1b.combFamK := rfl
end D_combFamK_C

section D_DrvQK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def DrvQK_C (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) : Prop :=
  (∀ f M g a qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      (drvsOrcK orc T).param f M g = some (a, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ f w r qs, (drvsOrcK orc T).li f w = some (r, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ α r qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) α) →
      logDeriv3K orc T α = some (r, qs) → ∀ q ∈ qs, q.K0Log)
example : @S2bStatements.DrvQK_C = @Risch.S2b.E1b.DrvQK := rfl
end D_DrvQK_C

section D_DecidesBelowK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def DecidesBelowK_C (orc : ElemOracleFamK K₀) (j : ℕ) : Prop :=
  ∀ i < j, ∀ (T' : TowerK K₀ i), IsRegularTowerK T' → ∀ b α : LvlK K₀ i,
    (letI : Differential (LvlK K₀ i) := ⟨T'.D⟩; IsK₀LogForm (LvlK.cst i) α) →
    orc T' (T'.D b) α ≠ .undecided
example : @S2bStatements.DecidesBelowK_C = @Risch.S2b.E1b.DecidesBelowK := rfl
end D_DecidesBelowK_C

section D_liNonLogK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def liNonLogK_C (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) : LIAnswer (LvlK K₀ n) :=
  liNonLogOrcK (ExpOps.span K₀ K₀ (RingHom.id K₀)) (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n))
    (fun T lc w => limitedIntegrateXK T lc w) (combFamK F) T lc w
example : @S2bStatements.liNonLogK_C = @Risch.S2b.E1b.liNonLogK := rfl
end D_liNonLogK_C

section D_liDyn_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def liDyn_C (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) : LIAnswer (LvlK K₀ n) :=
  if Risch.PF.logTowerB T then limitedIntegrateXK T lc w else liNonLogK F T lc w
example : @S2bStatements.liDyn_C = @Risch.S2b.E1b.liDyn := rfl
end D_liDyn_C

section D_rdeDynK_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def rdeDynK_C (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (b fc g : LvlK K₀ n) : RdeAnsK (LvlK K₀ n) :=
  rdeDynOrcK (combFamK F) T b fc g
example : @S2bStatements.rdeDynK_C = @Risch.S2b.E1b.rdeDynK := rfl
end D_rdeDynK_C

section D_RunParamsE_dyn_C
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
def RunParamsE_dyn_C (F : RootFinder K₀) : RunParamsE K₀ where
  stage0 := (Risch.PF.PD : RunParamsK K₀).stage0
  stage := (Risch.PF.PD : RunParamsK K₀).stage
  LI := liDyn F
  stageE T b f :=
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    expLogStageK (LvlK.cst _) (FactorProducer.dyn K₀ (LvlK K₀ _)) (T.D b) f
  rdeE T b fc g := rdeDynK F T b fc g
example : @S2bStatements.RunParamsE_dyn_C = @Risch.S2b.E1b.RunParamsE.dyn := rfl
end D_RunParamsE_dyn_C

section D_LIKind_C
open Risch.S2b.E1b
inductive LIKind_C where
  | sol
  | no
  | fail
  deriving DecidableEq
#same_inductive S2bStatements.LIKind_C Risch.S2b.E1b.LIKind
end D_LIKind_C

section D_liKind_C
open Risch.S2b.E1b
def liKind_C {k : Type*} : LIAnswer k → LIKind
  | .sol .. => .sol
  | .no => .no
  | .fail => .fail
example : @S2bStatements.liKind_C = @Risch.S2b.E1b.liKind := rfl
end D_liKind_C

section T_drvsK_k0log
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem drvsK_k0log (orc : ElemOracleFamK K₀) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → DrvQK orc T :=
  by
  first | (apply _root_.Risch.S2b.E1b.drvsK_k0log <;> assumption) | exact _root_.Risch.S2b.E1b.drvsK_k0log
example : type_of% @S2bStatements.drvsK_k0log = type_of% @_root_.Risch.S2b.E1b.drvsK_k0log := rfl
#same_binders S2bStatements.drvsK_k0log Risch.S2b.E1b.drvsK_k0log
end T_drvsK_k0log

section T_nthRootCK_sound
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem nthRootCK_sound (k N : ℕ) (u z : LvlK K₀ k) (h : nthRootCK k N u = some z) :
    ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst k c * u :=
  by
  first | (apply _root_.Risch.S2b.E1b.nthRootCK_sound <;> assumption) | exact _root_.Risch.S2b.E1b.nthRootCK_sound
example : type_of% @S2bStatements.nthRootCK_sound = type_of% @_root_.Risch.S2b.E1b.nthRootCK_sound := rfl
#same_binders S2bStatements.nthRootCK_sound Risch.S2b.E1b.nthRootCK_sound
end T_nthRootCK_sound

section T_b1TargetK_some
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem b1TargetK_some {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : LvlK K₀ j)
    (h : b1TargetK T cη cα = some (m, N, u)) (m' : ℤ) (z : LvlK K₀ j) (hz : z ≠ 0)
    (hsol : α = (m' : LvlK K₀ j) * η + T.D z / z) :
    m' = m ∧ 0 < N ∧ u ≠ 0 ∧ ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst j c * u :=
  by
  first | (apply _root_.Risch.S2b.E1b.b1TargetK_some <;> assumption) | exact _root_.Risch.S2b.E1b.b1TargetK_some
example : type_of% @S2bStatements.b1TargetK_some = type_of% @_root_.Risch.S2b.E1b.b1TargetK_some := rfl
#same_binders S2bStatements.b1TargetK_some Risch.S2b.E1b.b1TargetK_some
end T_b1TargetK_some

section T_b1TargetK_none
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem b1TargetK_none {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1TargetK T cη cα = none) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  by
  first | (apply _root_.Risch.S2b.E1b.b1TargetK_none <;> assumption) | exact _root_.Risch.S2b.E1b.b1TargetK_none
example : type_of% @S2bStatements.b1TargetK_none = type_of% @_root_.Risch.S2b.E1b.b1TargetK_none := rfl
#same_binders S2bStatements.b1TargetK_none Risch.S2b.E1b.b1TargetK_none
end T_b1TargetK_none

section T_nthRootCK_complete
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem nthRootCK_complete (k N : ℕ) (u : LvlK K₀ k) (hN : 0 < N) (hu : u ≠ 0)
    (h : ∃ (z : LvlK K₀ k) (c : K₀), c ≠ 0 ∧ z ^ N = LvlK.cst k c * u) :
    ∃ z, nthRootCK k N u = some z :=
  by
  first | (apply _root_.Risch.S2b.E1b.nthRootCK_complete <;> assumption) | exact _root_.Risch.S2b.E1b.nthRootCK_complete
example : type_of% @S2bStatements.nthRootCK_complete = type_of% @_root_.Risch.S2b.E1b.nthRootCK_complete := rfl
#same_binders S2bStatements.nthRootCK_complete Risch.S2b.E1b.nthRootCK_complete
end T_nthRootCK_complete

section T_b1CoreK_correct
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem b1CoreK_correct (F : RootFinder K₀) (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc)
    (hS : (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)
    (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    match b1CoreK T η α (integrateWithK F orc T η) (integrateWithK F orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : LvlK K₀ j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True :=
  by
  first | (apply _root_.Risch.S2b.E1b.b1CoreK_correct <;> assumption) | exact _root_.Risch.S2b.E1b.b1CoreK_correct
example : type_of% @S2bStatements.b1CoreK_correct = type_of% @_root_.Risch.S2b.E1b.b1CoreK_correct := rfl
#same_binders S2bStatements.b1CoreK_correct Risch.S2b.E1b.b1CoreK_correct
end T_b1CoreK_correct

section T_b1FamK_correct
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem b1FamK_correct (F : RootFinder K₀)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :
    OracleCorrectAllK (b1FamK F) :=
  by
  first | (apply _root_.Risch.S2b.E1b.b1FamK_correct <;> assumption) | exact _root_.Risch.S2b.E1b.b1FamK_correct
example : type_of% @S2bStatements.b1FamK_correct = type_of% @_root_.Risch.S2b.E1b.b1FamK_correct := rfl
#same_binders S2bStatements.b1FamK_correct Risch.S2b.E1b.b1FamK_correct
end T_b1FamK_correct

section T_drvsK_total_k0
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem drvsK_total_k0 (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (j : ℕ)
    (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n ≤ j) (T : TowerK K₀ n)
    (hreg : IsRegularTowerK T) :
    (∀ f M g, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      ∃ a, (drvsOrcK orc T).param f M g = some (a, [])) ∧
    (∀ f w, ∃ r, (drvsOrcK orc T).li f w = some (r, []) ∧ r ≠ .fail) :=
  by
  first | (apply _root_.Risch.S2b.E1b.drvsK_total_k0 <;> assumption) | exact _root_.Risch.S2b.E1b.drvsK_total_k0
example : type_of% @S2bStatements.drvsK_total_k0 = type_of% @_root_.Risch.S2b.E1b.drvsK_total_k0 := rfl
#same_binders S2bStatements.drvsK_total_k0 Risch.S2b.E1b.drvsK_total_k0
end T_drvsK_total_k0

section T_runXE_dynOrc_int_or_no
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem runXE_dynOrc_int_or_no (F : RootFinder K₀) (orc : ElemOracleFamK K₀)
    (hc : OracleCorrectAllK orc) (j : ℕ) (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n ≤ j)
    (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (f : LvlK K₀ n) :
    (∃ v logs roots, runXE (RunParamsE.dynOrc F orc) T f = .int v logs roots) ∨
      runXE (RunParamsE.dynOrc F orc) T f = .no :=
  by
  first | (apply _root_.Risch.S2b.E1b.runXE_dynOrc_int_or_no <;> assumption) | exact _root_.Risch.S2b.E1b.runXE_dynOrc_int_or_no
example : type_of% @S2bStatements.runXE_dynOrc_int_or_no = type_of% @_root_.Risch.S2b.E1b.runXE_dynOrc_int_or_no := rfl
#same_binders S2bStatements.runXE_dynOrc_int_or_no Risch.S2b.E1b.runXE_dynOrc_int_or_no
end T_runXE_dynOrc_int_or_no

section T_b1AtK_k0log
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem b1AtK_k0log (F : RootFinder K₀) (hF : F.Complete)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)
    (hreg : IsRegularTowerK T) (b α : LvlK K₀ j)
    (hα : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst j) α) :
    b1FamK F T (T.D b) α ≠ .undecided :=
  by
  first | (apply _root_.Risch.S2b.E1b.b1AtK_k0log <;> assumption) | exact _root_.Risch.S2b.E1b.b1AtK_k0log
example : type_of% @S2bStatements.b1AtK_k0log = type_of% @_root_.Risch.S2b.E1b.b1AtK_k0log := rfl
#same_binders S2bStatements.b1AtK_k0log Risch.S2b.E1b.b1AtK_k0log
end T_b1AtK_k0log

section T_RunParamsE_dyn_total
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem RunParamsE.dyn_total (F : RootFinder K₀) (hF : F.Complete)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :
    (RunParamsE.dyn F).TotalE checkTowerS :=
  by
  first | (apply _root_.Risch.S2b.E1b.RunParamsE.dyn_total <;> assumption) | exact _root_.Risch.S2b.E1b.RunParamsE.dyn_total
example : type_of% @S2bStatements.RunParamsE.dyn_total = type_of% @_root_.Risch.S2b.E1b.RunParamsE.dyn_total := rfl
#same_binders S2bStatements.RunParamsE.dyn_total Risch.S2b.E1b.RunParamsE.dyn_total
end T_RunParamsE_dyn_total

section T_RunParamsE_dyn_total_FQ
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem RunParamsE.dyn_total_FQ {k : ℕ} (rep : Risch.TB.FQRep)
    (hrep : RepLawful rep)
    (hS : ∀ orc : ElemOracleFamK (Risch.FF.FQ k), OracleCorrectAllK orc →
      (RunParamsE.dynOrc (rootFinderFQ rep) orc).SoundE.{0} checkTowerS) :
    (RunParamsE.dyn (rootFinderFQ (k := k) rep)).TotalE checkTowerS :=
  by
  first | (apply _root_.Risch.S2b.E1b.RunParamsE.dyn_total_FQ <;> assumption) | exact _root_.Risch.S2b.E1b.RunParamsE.dyn_total_FQ
example : type_of% @S2bStatements.RunParamsE.dyn_total_FQ = type_of% @_root_.Risch.S2b.E1b.RunParamsE.dyn_total_FQ := rfl
#same_binders S2bStatements.RunParamsE.dyn_total_FQ Risch.S2b.E1b.RunParamsE.dyn_total_FQ
end T_RunParamsE_dyn_total_FQ

section T_b1TargetK_ofQ
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem b1TargetK_ofQ {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) :
    (b1TargetK (K₀ := ℚ) T cη.toK cα.toK).isNone = (Risch.B1.b1Target T cη cα).isNone ∧
      ((b1TargetK (K₀ := ℚ) T cη.toK cα.toK).map (·.1)) = ((Risch.B1.b1Target T cη cα).map (·.1)) :=
  by
  first | (apply _root_.Risch.S2b.E1b.b1TargetK_ofQ <;> assumption) | exact _root_.Risch.S2b.E1b.b1TargetK_ofQ
example : type_of% @S2bStatements.b1TargetK_ofQ = type_of% @_root_.Risch.S2b.E1b.b1TargetK_ofQ := rfl
#same_binders S2bStatements.b1TargetK_ofQ Risch.S2b.E1b.b1TargetK_ofQ
end T_b1TargetK_ofQ

section T_isK₀LogForm_not_c1
open Risch.FF Risch.QLog Polynomial
open scoped Risch
theorem isK₀LogForm_not_c1 [Differential (FQ 1)] [Fact (∀ c : FQ 1, c′ = 0)] :
    ¬ IsK₀LogForm ((algebraMap (FQ 1) (RatFunc (FQ 1))).comp (Risch.TB.liftHom 0 1))
      (algebraMap (FQ 1) (RatFunc (FQ 1)) (FQ.fvar 1 1) / RatFunc.X) :=
  by
  first | (apply _root_.Risch.S2b.isK₀LogForm_not_c1 <;> assumption) | exact _root_.Risch.S2b.isK₀LogForm_not_c1
example : type_of% @S2bStatements.isK₀LogForm_not_c1 = type_of% @_root_.Risch.S2b.isK₀LogForm_not_c1 := rfl
#same_binders S2bStatements.isK₀LogForm_not_c1 Risch.S2b.isK₀LogForm_not_c1
end T_isK₀LogForm_not_c1

section T_liNonLogK_ofQ
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem liNonLogK_ofQ
    (hS : ∀ orc : ElemOracleFamK ℚ, OracleCorrectAllK orc →
      (RunParamsE.dynOrc rootFinderQ orc).SoundE.{0} checkTowerS)
    {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    (hT : Risch.PF.logTowerB T = false) (lc w : Lvl n) (a : LIAnswer (Lvl n))
    (h : (Risch.P11b.drvs Risch.B1.b1Fam T).li lc w = some (a, [])) :
    liKind (liNonLogK (K₀ := ℚ) rootFinderQ T lc w) = liKind a :=
  by
  first | (apply _root_.Risch.S2b.E1b.liNonLogK_ofQ <;> assumption) | exact _root_.Risch.S2b.E1b.liNonLogK_ofQ
example : type_of% @S2bStatements.liNonLogK_ofQ = type_of% @_root_.Risch.S2b.E1b.liNonLogK_ofQ := rfl
#same_binders S2bStatements.liNonLogK_ofQ Risch.S2b.E1b.liNonLogK_ofQ
end T_liNonLogK_ofQ

section T_rdeDynK_ofQ
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem rdeDynK_ofQ
    (hS : ∀ orc : ElemOracleFamK ℚ, OracleCorrectAllK orc →
      (RunParamsE.dynOrc rootFinderQ orc).SoundE.{0} checkTowerS)
    {n : ℕ} (T : Tower n) (b g : Lvl n) (hreg : IsRegularTower (T.snoc (.exp b)))
    (i : ℤ) (hi : i ≠ 0) :
    (∀ y, Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.b1Fam T).param ((i : Lvl n) * T.D b) g =
        .sol y → rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .sol y) ∧
    (Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.b1Fam T).param ((i : Lvl n) * T.D b) g =
        .no → rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .no) :=
  by
  first | (apply _root_.Risch.S2b.E1b.rdeDynK_ofQ <;> assumption) | exact _root_.Risch.S2b.E1b.rdeDynK_ofQ
example : type_of% @S2bStatements.rdeDynK_ofQ = type_of% @_root_.Risch.S2b.E1b.rdeDynK_ofQ := rfl
#same_binders S2bStatements.rdeDynK_ofQ Risch.S2b.E1b.rdeDynK_ofQ
end T_rdeDynK_ofQ

section T_weakNormEvForGK_r0_eval_zero
open Risch.Exp Risch.S2b
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
theorem weakNormEvForGK_r0_eval_zero [FastResultant K] (ι : K₀ →+* K) (ops : ExpOps K₀ K)
    (hlift : ops.liftP = CompPoly.CPolynomial.mapRingHom ι)
    (hread : ∀ (R : Poly K) (r : Poly K₀), ops.readMonic R = some r →
      ops.liftP r = CompPoly.CPolynomial.C R.leadingCoeff⁻¹ * R)
    (tp : Poly K) (split : Poly K → SplitEvX K)
    (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true) (f : Frac K) :
    (CompPoly.CPolynomial.toPoly (weakNormEvForGK ops tp split f).r₀).eval 0 ≠ 0 :=
  by
  first | (apply _root_.Risch.S2b.weakNormEvForGK_r0_eval_zero <;> assumption) | exact _root_.Risch.S2b.weakNormEvForGK_r0_eval_zero
example : type_of% @S2bStatements.weakNormEvForGK_r0_eval_zero = type_of% @_root_.Risch.S2b.weakNormEvForGK_r0_eval_zero := rfl
#same_binders S2bStatements.weakNormEvForGK_r0_eval_zero Risch.S2b.weakNormEvForGK_r0_eval_zero
end T_weakNormEvForGK_r0_eval_zero

section T_RunParamsE_dynOrc_sound
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem RunParamsE.dynOrc_sound (F : RootFinder K₀) (orc : ElemOracleFamK K₀)
    (hc : OracleCorrectAllK orc) : (RunParamsE.dynOrc F orc).SoundE.{u} checkTowerS :=
  by
  first | (apply _root_.Risch.S2b.E1b.RunParamsE.dynOrc_sound <;> assumption) | exact _root_.Risch.S2b.E1b.RunParamsE.dynOrc_sound
example : type_of% @S2bStatements.RunParamsE.dynOrc_sound.{u} = type_of% @_root_.Risch.S2b.E1b.RunParamsE.dynOrc_sound.{u} := rfl
#same_binders S2bStatements.RunParamsE.dynOrc_sound Risch.S2b.E1b.RunParamsE.dynOrc_sound
end T_RunParamsE_dynOrc_sound

section T_RunParamsE_dyn_sound
open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
theorem RunParamsE.dyn_sound (F : RootFinder K₀) : (RunParamsE.dyn F).SoundE.{u} checkTowerS :=
  by
  first | (apply _root_.Risch.S2b.E1b.RunParamsE.dyn_sound <;> assumption) | exact _root_.Risch.S2b.E1b.RunParamsE.dyn_sound
example : type_of% @S2bStatements.RunParamsE.dyn_sound.{u} = type_of% @_root_.Risch.S2b.E1b.RunParamsE.dyn_sound.{u} := rfl
#same_binders S2bStatements.RunParamsE.dyn_sound Risch.S2b.E1b.RunParamsE.dyn_sound
end T_RunParamsE_dyn_sound

/-! Stage S2b-R: section `Rel` (C-D9–C-D12, C-D16), `symVar`, `SubR` (moved verbatim from the v3.4 draft), `FQ.freeSub` (new, C-D16's lemma), pinned from the repository. -/

section D_spMentions_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def spMentions_C (v : ℕ) : SP → Bool
  | .c _ => false
  | .p w ts => w = v || spMentionsTs v ts
example : @S2bStatements.spMentions_C = @Risch.S2b.spMentions := by pin_def S2bStatements.spMentions_C Risch.S2b.spMentions
end D_spMentions_C

section D_spMentionsTs_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def spMentionsTs_C (v : ℕ) : List (ℕ × SP) → Bool
  | [] => false
  | (_, a) :: ts => spMentions v a || spMentionsTs v ts
example : @S2bStatements.spMentionsTs_C = @Risch.S2b.spMentionsTs := by pin_def S2bStatements.spMentionsTs_C Risch.S2b.spMentionsTs
end D_spMentionsTs_C

section D_freeOfVar_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def freeOfVar_C (rep : FQRep) {m : ℕ} (v : ℕ) (x : FQ m) : Bool :=
  match FQOps.rep? rep x with
  | some r => !spMentions v r.n.val && !spMentions v r.d.val
  | none => false
example : @S2bStatements.freeOfVar_C = @Risch.S2b.freeOfVar := rfl
end D_freeOfVar_C

section D_denFreeOfVar_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def denFreeOfVar_C (rep : FQRep) {m : ℕ} (v : ℕ) (x : FQ m) : Bool :=
  match FQOps.rep? rep x with
  | some r => !spMentions v r.d.val
  | none => false
example : @S2bStatements.denFreeOfVar_C = @Risch.S2b.denFreeOfVar := rfl
end D_denFreeOfVar_C

section D_towerFreeOfVar_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def towerFreeOfVar_C (rep : FQRep) {m : ℕ} (v : ℕ) : {n : ℕ} → TowerK (FQ m) n → Bool
  | 0, .base => true
  | n + 1, .snoc T (.log u _) => towerFreeOfVar rep v T && (coeffsF n u).all (freeOfVar rep v)
  | n + 1, .snoc T (.exp b) => towerFreeOfVar rep v T && (coeffsF n b).all (freeOfVar rep v)
example : @S2bStatements.towerFreeOfVar_C = @Risch.S2b.towerFreeOfVar := by pin_def S2bStatements.towerFreeOfVar_C Risch.S2b.towerFreeOfVar
end D_towerFreeOfVar_C

section D_RelCert_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
structure RelCert_C where
  j : ℕ
  p : ℕ
  ns : List ℤ
#same_inductive S2bStatements.RelCert_C Risch.S2b.RelCert
end D_RelCert_C

section D_RelCert_beta_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def RelCert_beta_C {K : Type} [Field K] (σ : List K) (Lg : List (LedgerE K)) (rc : RelCert) : K :=
  ((Lg.zip rc.ns).filter (fun en => en.1.idx ≠ rc.j)).foldr
    (fun en acc => (en.1.b σ) ^ en.2 * acc) 1
example : @S2bStatements.RelCert_beta_C = @Risch.S2b.RelCert.beta := rfl
end D_RelCert_beta_C

section D_RelCert_check_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def RelCert_check_C (rep : FQRep) {m : ℕ} (v : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RelCert) : Bool :=
  decide rc.p.Prime && rc.ns.length == Lg.length &&
  -- an absolute log entry (`E(2a) = b²`) takes no part in a relation (v2: excluded, not squared)
  (Lg.zip rc.ns).all (fun en => en.2 == 0 || match en.1 with | .logK _ _ _ true => false | _ => true) &&
  (match Lg.find? (fun e => e.idx == rc.j) with
    | some (.expK _ aj) =>
      decide ((rc.p : FQ m) * aj = ((Lg.zip rc.ns).filter (fun en => en.1.idx ≠ rc.j)).foldr
        (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0)
    | _ => false) &&
  freeOfVar rep v (rc.beta σ Lg)
example : @S2bStatements.RelCert_check_C = @Risch.S2b.RelCert.check := rfl
end D_RelCert_check_C

section D_SplitCert_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
structure SplitCert_C {m : ℕ} (n : ℕ) where
  fs : List (LvlK (FQ m) n)
  g : LvlK (FQ m) n
#same_inductive S2bStatements.SplitCert_C Risch.S2b.SplitCert
end D_SplitCert_C

section D_denCoeffs_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def denCoeffs_C {K : Type} [Field K] [DecidableEq K] [CharZero K] : (n : ℕ) → LvlK K n → List K
  | 0, v => (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff
  | n + 1, v => ((List.range (v.1.den.natDegree + 1)).map v.1.den.coeff).flatMap (coeffsF n) ++
      ((List.range (v.1.num.natDegree + 1)).map v.1.num.coeff).flatMap (denCoeffs n)
example : @S2bStatements.denCoeffs_C = @Risch.S2b.denCoeffs := by pin_def S2bStatements.denCoeffs_C Risch.S2b.denCoeffs
end D_denCoeffs_C

section D_SplitCert_check_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def SplitCert_check_C (rep : FQRep) {m n : ℕ} (v p : ℕ) (σj β : FQ m) (top : LvlK (FQ m) n)
    (sc : SplitCert (m := m) n) : Bool :=
  sc.fs.length == p &&
  sc.fs.all (fun fi => (coeffsF n fi).all (freeOfVar rep (m := m) v)) &&
  (denCoeffs n sc.g).all (freeOfVar rep (m := m) v) &&
  (coeffsF n sc.g).all (denFreeOfVar rep (m := m) v) &&
  decide (top = (sc.fs.zipIdx.map fun fi => LvlK.cst n σj ^ fi.2 * fi.1).sum +
    (LvlK.cst n σj ^ p - LvlK.cst n β) * sc.g)
example : @S2bStatements.SplitCert_check_C = @Risch.S2b.SplitCert.check := rfl
end D_SplitCert_check_C

section D_natRootExact_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def natRootExact_go_C (a p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo > hi then false else
    let mid := (lo + hi) / 2
    let v := mid ^ p
    if v = a then true else if v < a then natRootExact.go a p fuel (mid + 1) hi else natRootExact.go a p fuel lo (mid - 1)
example : @S2bStatements.natRootExact_go_C = @Risch.S2b.natRootExact.go := by pin_def S2bStatements.natRootExact_go_C Risch.S2b.natRootExact.go
def natRootExact_C (a p : ℕ) : Bool :=
  natRootExact.go a p (Nat.log 2 a + 2) 0 a
example : @S2bStatements.natRootExact_C = @Risch.S2b.natRootExact := rfl
end D_natRootExact_C

section D_isPowQ_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def isPowQ_C (q : ℚ) (p : ℕ) : Bool :=
  (q.num ≥ 0 || p % 2 = 1) && natRootExact q.num.natAbs p && natRootExact q.den p
example : @S2bStatements.isPowQ_C = @Risch.S2b.isPowQ := rfl
end D_isPowQ_C

section D_irrCheck_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def irrCheck_C (rep : FQRep) {m : ℕ} (pt : ℕ → ℚ) (p : ℕ) (β : FQ m) : Bool :=
  match FQOps.evalAt rep pt β with
  | some q => q ≠ 0 && !isPowQ q p
  | none => false
example : @S2bStatements.irrCheck_C = @Risch.S2b.irrCheck := rfl
end D_irrCheck_C

section D_RelProp_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
abbrev RelProp_C := ∀ {m n : ℕ}, List (ExprK (FQ m)) → List (ℕ × AnnC (FQ m)) → List (FQ m) →
  List (LedgerE (FQ m)) → LvlK (FQ m) n → List (RadCert × SplitCertR m n)
example : @S2bStatements.RelProp_C = @Risch.S2b.RelProp := rfl
end D_RelProp_C

section D_RadGen_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
structure RadGen_C where
  us : List ℕ
  n : ℕ
  ns : List ℤ
  deriving DecidableEq
#same_inductive S2bStatements.RadGen_C Risch.S2b.RadGen
end D_RadGen_C

section D_RadDer_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
structure RadDer_C where
  j : ℕ
  cs : List ℕ
  ms : List ℤ
  deriving DecidableEq
#same_inductive S2bStatements.RadDer_C Risch.S2b.RadDer
end D_RadDer_C

section D_RadCert_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
structure RadCert_C where
  gens : List RadGen
  ders : List RadDer
  deriving DecidableEq
#same_inductive S2bStatements.RadCert_C Risch.S2b.RadCert
end D_RadCert_C

section D_RadCert_dep_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def RadCert_dep_C (rc : RadCert) : List ℕ := rc.ders.map (·.j)
example : @S2bStatements.RadCert_dep_C = @Risch.S2b.RadCert.dep := rfl
end D_RadCert_dep_C

section D_RadGen_mono_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def RadGen_mono_C (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) : FQ m :=
  (Lg.zip g.us).foldr (fun eu acc => eu.1.b σ ^ eu.2 * acc) 1
example : @S2bStatements.RadGen_mono_C = @Risch.S2b.RadGen.mono := rfl
end D_RadGen_mono_C

section D_RadGen_expo_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def RadGen_expo_C (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (g : RadGen) : FQ m :=
  (Lg.zip g.us).foldr (fun eu acc => (eu.2 : FQ m) * eu.1.a σ + acc) 0
example : @S2bStatements.RadGen_expo_C = @Risch.S2b.RadGen.expo := rfl
end D_RadGen_expo_C

section D_freeMono_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def freeMono_C (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (zs : List ℤ) : FQ m :=
  (Lg.zip zs).foldr (fun en acc => (en.1.b σ) ^ en.2 * acc) 1
example : @S2bStatements.freeMono_C = @Risch.S2b.freeMono := rfl
end D_freeMono_C

section D_canonRep_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, 2026-12-12; reads repCanon, §16.16 (R1), signed off 2026-12-13)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def canonRep_C : FQRep := fun x => Risch.FF.repCanon x
example : @S2bStatements.canonRep_C = @Risch.S2b.canonRep := rfl
end D_canonRep_C

section D_depFree_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, 2026-12-12; reads repCanon, §16.16 (R1), signed off 2026-12-13)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def depFree_C (rep : FQRep) (k : ℕ) (dep : List ℕ) (x : FQ m) : Bool :=
  dep.all fun j => freeOfVar canonRep (symVar k j) x
example : @S2bStatements.depFree_C = @Risch.S2b.depFree := rfl
end D_depFree_C

section D_depDenFree_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, 2026-12-12; reads repCanon, §16.16 (R1), signed off 2026-12-13)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def depDenFree_C (rep : FQRep) (k : ℕ) (dep : List ℕ) (x : FQ m) : Bool :=
  dep.all fun j => denFreeOfVar canonRep (symVar k j) x
example : @S2bStatements.depDenFree_C = @Risch.S2b.depDenFree := rfl
end D_depDenFree_C

section D_coeffsOK_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def coeffsOK_C (dep : List ℕ) (Lg : List (LedgerE (FQ m))) (zs : List ℤ) : Bool :=
  zs.length == Lg.length && (Lg.zip zs).all (fun en => en.2 == 0 ||
    (!dep.contains en.1.idx && match en.1 with | .logK _ _ _ true => false | _ => true))
example : @S2bStatements.coeffsOK_C = @Risch.S2b.coeffsOK := rfl
end D_coeffsOK_C

section D_RadGen_check_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def RadGen_check_C (rep : FQRep) (k : ℕ) (dep : List ℕ) (σ : List (FQ m))
    (Lg : List (LedgerE (FQ m))) (g : RadGen) : Bool :=
  2 ≤ g.n && g.us.length == Lg.length &&
  (Lg.zip g.us).all (fun eu => eu.2 == 0 ||
    (dep.contains eu.1.idx && match eu.1 with | .expK .. => true | _ => false)) &&
  coeffsOK dep Lg g.ns &&
  decide ((g.n : FQ m) * g.expo σ Lg =
    (Lg.zip g.ns).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0) &&
  depFree rep k dep (freeMono σ Lg g.ns)
example : @S2bStatements.RadGen_check_C = @Risch.S2b.RadGen.check := rfl
end D_RadGen_check_C

section D_RadDer_check_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def RadDer_check_C (rep : FQRep) (k : ℕ) (dep : List ℕ) (σ : List (FQ m))
    (Lg : List (LedgerE (FQ m))) (gens : List RadGen) (d : RadDer) : Bool :=
  d.cs.length == gens.length && coeffsOK dep Lg d.ms &&
  (match Lg.find? (fun e => e.idx == d.j) with
    | some (.expK _ aj) =>
      decide (aj = ((gens.zip d.cs).map fun gc => (gc.2 : FQ m) * gc.1.expo σ Lg).sum +
        (Lg.zip d.ms).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0)
    | _ => false) &&
  depFree rep k dep (freeMono σ Lg d.ms)
example : @S2bStatements.RadDer_check_C = @Risch.S2b.RadDer.check := rfl
end D_RadDer_check_C

section D_RadCert_check_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def RadCert_check_C (rep : FQRep) (k : ℕ) (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) : Bool :=
  rc.dep.Nodup && rc.gens.all (RadGen.check rep k rc.dep σ Lg) &&
  rc.ders.all (RadDer.check rep k rc.dep σ Lg rc.gens) &&
  Lg.all fun ent => depDenFree rep k rc.dep (ent.a σ) && depDenFree rep k rc.dep (ent.b σ)
example : @S2bStatements.RadCert_check_C = @Risch.S2b.RadCert.check := rfl
end D_RadCert_check_C

section D_boxIdx_C
-- ADR 0064 N1 (signed off 2026-12-11)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def boxIdx_C : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun e => (boxIdx_C ns).map (e :: ·)
example : ∀ ns, S2bStatements.boxIdx_C ns = Risch.S2b.boxIdx ns := by
  intro ns; induction ns with
  | nil => rfl
  | cons n ns ih => simp only [S2bStatements.boxIdx_C, Risch.S2b.boxIdx, ih]
end D_boxIdx_C

section D_subD_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10, A1, §13 (F4) and §16.7 (W), signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def subD_C (m : ℕ) (D : List ℕ) : Subfield (FQ m) where
  carrier := {y | y ∈ FQ.otherSubD m D}
  mul_mem' := fun ha hb => (FQ.otherSubD m D).mul_mem ha hb
  one_mem' := (FQ.otherSubD m D).one_mem
  add_mem' := fun ha hb => (FQ.otherSubD m D).add_mem ha hb
  zero_mem' := (FQ.otherSubD m D).zero_mem
  neg_mem' := fun ha => (FQ.otherSubD m D).neg_mem ha
  inv_mem' := fun _ ha => (FQ.otherSubD m D).inv_mem ha
example : @S2bStatements.subD_C = @Risch.S2b.subD := rfl
end D_subD_C

section D_RDE_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10, A1, §13 (F4) and §16.7 (W), signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
abbrev RDE_C (m : ℕ) (D : List ℕ) (n : ℕ) := List (List ℕ × LvlK ↥(subD m D) n)
example : @S2bStatements.RDE_C = @Risch.S2b.RDE := rfl
end D_RDE_C

section D_RDE_emb_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10, A1, §13 (F4) and §16.7 (W), signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def RDE_emb_C {D : List ℕ} {n : ℕ} (p : RDE m D n) : LvlK (FQ m) n :=
  (p.map fun t => LvlK.cst n (((D.zip t.1).map fun ve =>
      (if h : ve.1 < m + 1 then FQ.fvar m ⟨ve.1, h⟩ else 0) ^ ve.2).prod) *
    LvlK.mapF (subD m D).subtype n t.2).sum
example : @S2bStatements.RDE_emb_C = @Risch.S2b.RDE.emb := rfl
end D_RDE_emb_C

section D_RDE_wf_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10, A1, §13 (F4) and §16.7 (W), signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def RDE_wf_C {D : List ℕ} {n : ℕ} (p : RDE m D n) : Bool := p.all fun t => t.1.length == D.length
example : @S2bStatements.RDE_wf_C = @Risch.S2b.RDE.wf := rfl
end D_RDE_wf_C

section D_SplitCertR_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10, A1, §13 (F4) and §16.7 (W), signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
structure SplitCertR_C (m n : ℕ) where
  D : List ℕ
  fs : List (LvlK ↥(subD m D) n)
  hs : List (RDE m D n)
  ks : List (RDE m D n)
  d : RDE m D n
  n0 : LvlK ↥(subD m D) n
  hs' : List (RDE m D n)
  ks' : List (RDE m D n)
#same_inductive S2bStatements.SplitCertR_C Risch.S2b.SplitCertR
end D_SplitCertR_C

section D_rels_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, and at §13 (F4), signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def rels_C {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert)
    (hs ks : List (LvlK (FQ m) n)) : LvlK (FQ m) n :=
  let θ := fun (g : RadGen) => LvlK.cst n (g.mono σ Lg)
  let mono := fun (e : List ℕ) => ((rc.gens.zip e).map fun ge => θ ge.1 ^ ge.2).prod
  ((rc.gens.zip hs).map fun gh =>
      (θ gh.1 ^ gh.1.n - LvlK.cst n (freeMono σ Lg gh.1.ns)) * gh.2).sum +
    ((rc.ders.zip ks).map fun dk =>
      (LvlK.cst n (σ.getD dk.1.j 0) - mono dk.1.cs * LvlK.cst n (freeMono σ Lg dk.1.ms)) * dk.2).sum
example : @S2bStatements.rels_C = @Risch.S2b.rels := rfl
end D_rels_C

section D_SplitCertR_parts_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10, A1, §13 (F4) and §16.7 (W), signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def SplitCertR_parts_C {n : ℕ} (sc : SplitCertR m n) : List (LvlK (FQ m) n) :=
  sc.fs.map fun f => LvlK.mapF (subD m sc.D).subtype n (f / sc.n0)
example : @S2bStatements.SplitCertR_parts_C = @Risch.S2b.SplitCertR.parts := rfl
end D_SplitCertR_parts_C

section D_SplitCertR_check_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10, A1, §13 (F4) and §16.7 (W), signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {m : ℕ}
def SplitCertR_check_C (k : ℕ) {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) (top : LvlK (FQ m) n) (sc : SplitCertR m n) : Bool :=
  let θ := fun (g : RadGen) => LvlK.cst n (g.mono σ Lg)
  let mono := fun (e : List ℕ) => ((rc.gens.zip e).map fun ge => θ ge.1 ^ ge.2).prod
  let box := boxIdx (rc.gens.map (·.n))
  let ι := LvlK.mapF (subD m sc.D).subtype n
  sc.D == rc.dep.map (symVar k) &&
  sc.fs.length == box.length && sc.hs.length == rc.gens.length && sc.ks.length == rc.ders.length &&
  sc.hs'.length == rc.gens.length && sc.ks'.length == rc.ders.length &&
  sc.hs.all RDE.wf && sc.ks.all RDE.wf && sc.d.wf && sc.hs'.all RDE.wf && sc.ks'.all RDE.wf &&
  decide (sc.n0 ≠ 0) &&
  decide (sc.d.emb = ι sc.n0 + rels σ Lg rc (sc.hs'.map RDE.emb) (sc.ks'.map RDE.emb)) &&
  decide (sc.d.emb * top = ((box.zip sc.fs).map fun ef => mono ef.1 * ι ef.2).sum +
    rels σ Lg rc (sc.hs.map RDE.emb) (sc.ks.map RDE.emb))
example : @S2bStatements.SplitCertR_check_C = @Risch.S2b.SplitCertR.check := rfl
end D_SplitCertR_check_C

section D_symVar_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def symVar_C (k j : ℕ) : ℕ := k + 1 + j
example : @S2bStatements.symVar_C = @Risch.S2b.symVar := rfl
end D_symVar_C

section D_SubR_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
abbrev SubR_C {K₀ K : Type} [Field K] (ι : K₀ → K) (σ : List K) : Subring K :=
  Subring.closure (Set.range ι ∪ {y | y ∈ σ})
example : @S2bStatements.SubR_C = @Risch.S2b.SubR := rfl
end D_SubR_C

section D_shiftP_C
open Risch Risch.S2 Risch.FF Risch.TB MvPolynomial
variable (m v : ℕ)
noncomputable def shiftP_C (s : ℤ) : MvPolynomial (Fin (m + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (m + 1)) ℤ :=
  aeval fun i => if (i : ℕ) = v then X i + C s else X i
example : @S2bStatements.shiftP_C = @Risch.S2b.shiftP := rfl
end D_shiftP_C

section D_shiftF_C
open Risch Risch.S2 Risch.FF Risch.TB MvPolynomial
variable (m v : ℕ)
noncomputable def shiftF_C : FQpair.Fk m →+* FQpair.Fk m :=
  IsFractionRing.lift (K := FQpair.Fk m)
    (g := (algebraMap (MvPolynomial (Fin (m + 1)) ℤ) (FQpair.Fk m)).comp (shiftP m v 1).toRingHom)
    ((IsFractionRing.injective _ (FQpair.Fk m)).comp (shiftP_injective m v))
example : @S2bStatements.shiftF_C = @Risch.S2b.shiftF := rfl
end D_shiftF_C

section D_toFracRH_C
open Risch Risch.S2 Risch.FF Risch.TB MvPolynomial
variable (m v : ℕ)
noncomputable def toFracRH_C : FQ m →+* FQpair.Fk m where
  toFun := FQ.toFrac
  map_one' := FQ.toFrac_one
  map_mul' := FQ.toFrac_mul
  map_zero' := FQ.toFrac_zero
  map_add' := FQ.toFrac_add
example : @S2bStatements.toFracRH_C = @Risch.S2b.toFracRH := rfl
end D_toFracRH_C

section D_FQ_freeSub_C
open Risch Risch.S2 Risch.FF Risch.TB
variable (m v : ℕ)
noncomputable def FQ_freeSub_C : Subfield (FQ m) :=
  ((shiftF m v).comp (toFracRH m)).eqLocusField (toFracRH m)
example : @S2bStatements.FQ_freeSub_C = @Risch.S2b.FQ.freeSub := rfl
end D_FQ_freeSub_C

section T_relCert_sound
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
theorem relCert_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RelCert) (hc : rc.check rep (symVar k rc.j) σ Lg = true) {K₀ : Type} [Field K₀]
    {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L] (ι : K₀ → FQ m)
    (S : ExpLog L) (ψ : SubR ι σ →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ SubR ι σ) (hb : ∀ ent ∈ Lg, ent.b σ ∈ SubR ι σ)
    (hE : ∀ en (hz : en ∈ Lg.zip rc.ns), (en.2 ≠ 0 ∨ en.1.idx = rc.j) →
      algebraMap C L (ψ ⟨_, ha en.1 (List.of_mem_zip hz).1⟩) ∈ S.A ∧ match en.1 with
        | .logK _ _ _ true =>
          S.E (2 * algebraMap C L (ψ ⟨_, ha en.1 (List.of_mem_zip hz).1⟩)) =
            algebraMap C L (ψ ⟨_, hb en.1 (List.of_mem_zip hz).1⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha en.1 (List.of_mem_zip hz).1⟩)) =
            algebraMap C L (ψ ⟨_, hb en.1 (List.of_mem_zip hz).1⟩))
    (hj : σ.getD rc.j 0 ∈ SubR ι σ) :
    algebraMap C L (ψ ⟨_, hj⟩) ^ rc.p =
      ((Lg.attach.zip rc.ns).filter (fun en => en.1.1.idx ≠ rc.j)).foldr
        (fun en acc => algebraMap C L (ψ ⟨en.1.1.b σ, hb _ en.1.2⟩) ^ en.2 * acc) 1 :=
  by
  first | (apply _root_.Risch.S2b.relCert_sound <;> assumption) | exact _root_.Risch.S2b.relCert_sound
example : type_of% @S2bStatements.relCert_sound.{v} = type_of% @_root_.Risch.S2b.relCert_sound.{v} := rfl
#same_binders S2bStatements.relCert_sound Risch.S2b.relCert_sound
end T_relCert_sound

section T_kummer_elem_iff
open Risch Polynomial
open scoped Differential
theorem kummer_elem_iff {F₀ : Type} [Field F₀] [CharZero F₀] [Differential F₀] (p : ℕ)
    (hp : p.Prime) (β : F₀) (hβ : β′ = 0) (hirr : ∀ b : F₀, b ^ p ≠ β)
    {F : Type} [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (α : F) (hα : α ^ p = algebraMap F₀ F β) (hα' : α′ = 0)
    (fs : Fin p → F₀) :
    HasElementaryIntegralAnyConstants F (∑ i : Fin p, α ^ (i : ℕ) * algebraMap F₀ F (fs i)) ↔
      ∀ i, HasElementaryIntegralAnyConstants F₀ (fs i) :=
  by
  first | (apply _root_.Risch.S2b.kummer_elem_iff <;> assumption) | exact _root_.Risch.S2b.kummer_elem_iff
example : type_of% @S2bStatements.kummer_elem_iff = type_of% @_root_.Risch.S2b.kummer_elem_iff := rfl
#same_binders S2bStatements.kummer_elem_iff Risch.S2b.kummer_elem_iff
end T_kummer_elem_iff

section T_towerFreeOfVar_sub
open Risch Risch.S2 Risch.FF Risch.TB
open scoped Differential
theorem towerFreeOfVar_sub (rep : FQRep) {m n : ℕ} {v : ℕ} (hv : v < m + 1)
    (T : TowerK (FQ m) n) (hT : towerFreeOfVar rep v T = true) :
    ∃ T₀ : TowerK (FQ.freeSub m v) n,
      TowerK.mapF (FQ.freeSub m v).subtype T₀ = T ∧
      (∀ y, LvlK.mapRH (FQ.freeSub m v).subtype n (T₀.D y) =
        T.D (LvlK.mapRH (FQ.freeSub m v).subtype n y)) ∧
      (∀ x : LvlK (FQ m) n, (coeffsF n x).all (freeOfVar rep v) = true →
        x ∈ (LvlK.mapRH (FQ.freeSub m v).subtype n).fieldRange) ∧
      LvlK.cst n (FQ.fvar m ⟨v, hv⟩) ∉ (LvlK.mapRH (FQ.freeSub m v).subtype n).fieldRange :=
  by
  first | (apply _root_.Risch.S2b.towerFreeOfVar_sub <;> assumption) | exact _root_.Risch.S2b.towerFreeOfVar_sub
example : type_of% @S2bStatements.towerFreeOfVar_sub = type_of% @_root_.Risch.S2b.towerFreeOfVar_sub := rfl
#same_binders S2bStatements.towerFreeOfVar_sub Risch.S2b.towerFreeOfVar_sub
end T_towerFreeOfVar_sub

/-! Stage S2b-C1: C-D1, C-D2, C-D4 (moved verbatim from the v3.4 draft; `Hyp` as amended at S2b-C), `FQ.otherSub`, `evF`, `FQ.otherRing` (new), pinned from the repository. -/

section D_RefuseE_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
inductive RefuseE_C where
  | builder (w : RefuseC)
  | unchecked (m : String)
  | notFree
  | undecided
#same_inductive S2bStatements.RefuseE_C Risch.S2b.RefuseE
end D_RefuseE_C

section D_ResultE_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
inductive ResultE_C (rep : FQRep) (e₀ : ExprK (FQ k)) where
  | viaP (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (r : RischResultK o.T o.top)
  | ranAbs (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  | ranGen (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- **(v2, H-3, route (a))** a witness certificate with a descent, run; realized in an extension -/
  | ranAbsW (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  /-- **(v2, H-3, route (a))** a witness certificate without a descent, run -/
  | ranGenW (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- **(v2, H-3, route (a), the spike's W-2)** a non-free ledger with a checked radical relation
  `σ_j^p = β` and split `top = Σ σ_jⁱ·fᵢ + (σ_j^p − β)·g`: each `fᵢ` run (C-S4, C-S5) -/
  | ranRel (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (hd : o.descent = none) (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)
      (parts : List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f))
  | refused (why : RefuseE)
#same_inductive S2bStatements.ResultE_C Risch.S2b.ResultE
end D_ResultE_C

section D_LedgerInApsi_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
def LedgerInApsi_C {K₀ K : Type} [Field K₀] [Field K] (ι : K₀ → K) (σ : List K) (Lg : List (LedgerE K))
    (κ : K₀ →+* C) (s : List C) (S : ExpLog L) (ψ : SubR ι σ →+* C) : Prop :=
    (∀ c₀ (h : ι c₀ ∈ SubR ι σ), ψ ⟨ι c₀, h⟩ = κ c₀) ∧
    (∀ i < σ.length, ∀ h : σ.getD i 0 ∈ SubR ι σ, ψ ⟨σ.getD i 0, h⟩ = s.getD i 0) ∧
    ∀ ent ∈ Lg, ∃ (ha : ent.a σ ∈ SubR ι σ) (hb : ent.b σ ∈ SubR ι σ),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true =>
            S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩)
example : @S2bStatements.LedgerInApsi_C = @Risch.S2b.LedgerInAψ := rfl
end D_LedgerInApsi_C

section D_LedgerInA_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
def LedgerInA_C {K₀ K : Type} [Field K₀] [Field K] (ι : K₀ → K) (σ : List K) (Lg : List (LedgerE K))
    (κ : K₀ →+* C) (s : List C) (S : ExpLog L) : Prop :=
  ∃ ψ : SubR ι σ →+* C, LedgerInAψ ι σ Lg κ s S ψ
example : @S2bStatements.LedgerInA_C = @Risch.S2b.LedgerInA := rfl
end D_LedgerInA_C

section D_InSpec_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
def InSpec_C {K₀ K : Type} [Field K] (ι : K₀ → K) (σ : List K) (ψ : SubR ι σ →+* C) (x : K) : Prop :=
  ∃ (y : K) (hy : y ∈ SubR ι σ) (_ : y * x ∈ SubR ι σ), ψ ⟨y, hy⟩ ≠ 0
example : @S2bStatements.InSpec_C = @Risch.S2b.InSpec := rfl
end D_InSpec_C

section D_WitExt_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
def WitExt_C (S : ExpLog L) (hyp : (L' : Type v) → [Field L'] → [Differential L'] → [Algebra L L'] →
    ExpLog L' → Prop) : Prop :=
  ∃ (L' : Type v) (_ : Field L') (_ : Differential L') (_ : Algebra L L') (S' : ExpLog L'),
    (∀ y : L, (algebraMap L L' y)′ = algebraMap L L' y′) ∧
    (∀ a ∈ S.A, algebraMap L L' a ∈ S'.A ∧ S'.E (algebraMap L L' a) = algebraMap L L' (S.E a)) ∧
    hyp L' S'
example : @S2bStatements.WitExt_C = @Risch.S2b.WitExt := rfl
end D_WitExt_C

section D_ResultE_Holds_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
def ResultE_Holds_C {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* C) (S : ExpLog L) (X : L) :
    ResultE rep e₀ → Prop
  | .viaP _ o _ r | .ranGen _ o _ _ r | .ranGenW _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .ranAbs _ _ _ T₀ _ _ r | .ranAbsW _ _ _ T₀ _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK T₀
    | .unknown => True
  | .ranRel _ _ _ _ _ _ parts =>
    (parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true →
      HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)) ∧
    (parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true →
      ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X))
  | .refused _ => True
example : @S2bStatements.ResultE_Holds_C = @Risch.S2b.ResultE.Holds := rfl
end D_ResultE_Holds_C

section D_isIntegral_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
def isIntegral_C {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → Bool
  | .integral .. => true
  | _ => false
example : @S2bStatements.isIntegral_C = @Risch.S2b.isIntegral := rfl
end D_isIntegral_C

section D_freeField_C
-- ADR 0064 N1 (signed off 2026-12-11)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def freeField_C (rep : FQRep) (k J : ℕ) (dep : List ℕ) : Subfield (FQ (k + J)) :=
  Subfield.closure (Set.range (cfFQ rep k J).ι ∪
    {y | ∃ i < J, ¬ i ∈ dep ∧ y = (cfFQ rep k J).σ.getD i 0})
example : @S2bStatements.freeField_C = @Risch.S2b.freeField := rfl
end D_freeField_C

section D_radRing_C
-- ADR 0064 N1 (signed off 2026-12-11)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
def radRing_C (rep : FQRep) (k J : ℕ) (dep : List ℕ) : Subring (FQ (k + J)) :=
  Subring.closure ((freeField rep k J dep : Set (FQ (k + J))) ∪
    {y | ∃ j ∈ dep, y = (cfFQ rep k J).σ.getD j 0})
example : @S2bStatements.radRing_C = @Risch.S2b.radRing := rfl
end D_radRing_C

section D_HypRad_C
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
def HypRad_C (rep : FQRep) (k J : ℕ) (κ : FQ k →+* C) (S : ExpLog L)
    (Lg : List (LedgerE (FQ (k + J)))) (rc : RadCert) (sh : List (FQ (k + J)))
    (vs : List (ℕ × AnnC (FQ (k + J)))) : Prop :=
  ∃ (κ' : FQ (k + J) →+* C) (ψ : radRing rep k J rc.dep →+* C),
    (∀ c₀, κ' ((cfFQ rep k J).ι c₀) = κ c₀) ∧
    (∀ y (hy : y ∈ radRing rep k J rc.dep), y ∈ freeField rep k J rc.dep → ψ ⟨y, hy⟩ = κ' y) ∧
    (∀ ent ∈ Lg, ∃ (ha : ent.a (cfFQ rep k J).σ ∈ radRing rep k J rc.dep)
        (hb : ent.b (cfFQ rep k J).σ ∈ radRing rep k J rc.dep),
      algebraMap C L (ψ ⟨_, ha⟩) ∈ S.A ∧ match ent with
        | .logK _ _ _ true => S.E (2 * algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩) ^ 2
        | _ => S.E (algebraMap C L (ψ ⟨_, ha⟩)) = algebraMap C L (ψ ⟨_, hb⟩)) ∧
    (∀ y ∈ sh, ∃ hy : y ∈ radRing rep k J rc.dep, algebraMap C L (ψ ⟨y, hy⟩) ∈ S.A) ∧
    (∀ pa ∈ vs, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A) ∧
    ∃ hθ : ∀ g ∈ rc.gens, g.mono (cfFQ rep k J).σ Lg ∈ radRing rep k J rc.dep,
      LinearIndependent (κ'.comp (freeField rep k J rc.dep).subtype).fieldRange
        (fun e : {e // e ∈ boxIdx (rc.gens.map (·.n))} =>
          (((rc.gens.attach.zip e.1).map fun ge =>
            ψ ⟨ge.1.1.mono (cfFQ rep k J).σ Lg, hθ ge.1.1 ge.1.2⟩ ^ ge.2).prod : C))
example : @S2bStatements.HypRad_C = @Risch.S2b.HypRad := rfl
end D_HypRad_C

section D_ResultE_Hyp_C
-- ADR 0064 N1-D6 (signed off 2026-12-11): `ranRel`'s clause is `HypRad`
-- ADR 0063 E3 (option (i), signed off 2026-12-11): `ranGen`, `ranGenW` read the certificate through `κ'` (`CertInAκ`)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
variable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]
def ResultE_Hyp_C {rep : FQRep} {e₀ : ExprK (FQ k)} (κ : FQ k →+* C) (S : ExpLog L) :
    ResultE rep e₀ → Prop
  | .ranAbs c o _ _ _ _ _ => LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ S ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ S s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S
  | .ranGen c o _ _ _ =>
      ∃ κ' : FQ (k + nEL e₀) →+* C, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S ∧
        CertInAκ (cfFQ rep k (nEL e₀)).σ c o κ' S
  | .ranAbsW c o _ _ _ _ _ => WitExt S fun L' _ _ _ S' =>
      letI : Algebra C L' := ((algebraMap L L').comp (algebraMap C L)).toAlgebra
      LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ S' ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ S' s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s S'
  | .ranGenW c o _ _ _ => WitExt S fun L' _ _ _ S' =>
      letI : Algebra C L' := ((algebraMap L L').comp (algebraMap C L)).toAlgebra
      ∃ κ' : FQ (k + nEL e₀) →+* C, (∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧
        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S' ∧
        CertInAκ (cfFQ rep k (nEL e₀)).σ c o κ' S'
  | .ranRel c o _ _ rc _ _ => HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit
  | _ => True
example : @S2bStatements.ResultE_Hyp_C = @Risch.S2b.ResultE.Hyp := rfl
end D_ResultE_Hyp_C

section D_FQ_otherSub_C
open Risch Risch.S2 Risch.FF Risch.TB MvPolynomial
open scoped Differential
noncomputable def FQ_otherSub_C (m v : ℕ) : Subfield (FQ m) :=
  Subfield.closure {y | ∃ w : Fin (m + 1), (w : ℕ) ≠ v ∧ y = FQ.fvar m w}
example : @S2bStatements.FQ_otherSub_C = @Risch.S2b.FQ.otherSub := rfl
end D_FQ_otherSub_C

section D_evF_C
open Risch Risch.S2 Risch.FF Risch.TB MvPolynomial
open scoped Differential
noncomputable def evF_C (m : ℕ) : MvPolynomial (Fin (m + 1)) ℤ →+* FQ m :=
  eval₂Hom (Int.castRingHom _) (FQ.fvar m)
example : @S2bStatements.evF_C = @Risch.S2b.evF := rfl
end D_evF_C

section D_FQ_otherRing_C
open Risch Risch.S2 Risch.FF Risch.TB MvPolynomial
open scoped Differential
noncomputable def FQ_otherRing_C (m v : ℕ) : Subring (FQ m) :=
  Subring.closure ((FQ.otherSub m v : Set (FQ m)) ∪ Set.range (FQ.fvar m))
example : @S2bStatements.FQ_otherRing_C = @Risch.S2b.FQ.otherRing := rfl
end D_FQ_otherRing_C

section T_cst_mem_range_mapRH
open Risch Risch.S2 Risch.FF Risch.TB Polynomial
variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
theorem cst_mem_range_mapRH (ι : K →+* K') :
    ∀ (n : ℕ) (c : K'), LvlK.cst n c ∈ (LvlK.mapRH ι n).fieldRange → c ∈ ι.fieldRange :=
  by
  first | (apply _root_.Risch.S2b.cst_mem_range_mapRH <;> assumption) | exact _root_.Risch.S2b.cst_mem_range_mapRH
example : type_of% @S2bStatements.cst_mem_range_mapRH = type_of% @_root_.Risch.S2b.cst_mem_range_mapRH := rfl
#same_binders S2bStatements.cst_mem_range_mapRH Risch.S2b.cst_mem_range_mapRH
end T_cst_mem_range_mapRH

section T_isRegular_descendTo
open Risch Risch.S2 Risch.FF Risch.TB Polynomial
theorem isRegular_descendTo {m n : ℕ} (K' : Subfield (FQ m)) (T₀ : TowerK K' n)
    (T : TowerK (FQ m) n) (hT₀ : TowerK.mapF K'.subtype T₀ = T) (hreg : IsRegularTowerK T) :
    IsRegularTowerK T₀ :=
  by
  first | (apply _root_.Risch.S2b.isRegular_descendTo <;> assumption) | exact _root_.Risch.S2b.isRegular_descendTo
example : type_of% @S2bStatements.isRegular_descendTo = type_of% @_root_.Risch.S2b.isRegular_descendTo := rfl
#same_binders S2bStatements.isRegular_descendTo Risch.S2b.isRegular_descendTo
end T_isRegular_descendTo

section T_towerFreeOfVar_subOther
open Risch Risch.S2 Risch.FF Risch.TB
open scoped Differential
theorem towerFreeOfVar_subOther (rep : FQRep) {m n : ℕ} {v : ℕ} (hv : v < m + 1)
    (T : TowerK (FQ m) n) (hT : towerFreeOfVar rep v T = true) :
    ∃ T₀ : TowerK (FQ.otherSub m v) n,
      TowerK.mapF (FQ.otherSub m v).subtype T₀ = T ∧
      (∀ y, LvlK.mapRH (FQ.otherSub m v).subtype n (T₀.D y) =
        T.D (LvlK.mapRH (FQ.otherSub m v).subtype n y)) ∧
      (∀ x : LvlK (FQ m) n, (coeffsF n x).all (freeOfVar rep v) = true →
        x ∈ (LvlK.mapRH (FQ.otherSub m v).subtype n).fieldRange) ∧
      LvlK.cst n (FQ.fvar m ⟨v, hv⟩) ∉ (LvlK.mapRH (FQ.otherSub m v).subtype n).fieldRange :=
  by
  first | (apply _root_.Risch.S2b.towerFreeOfVar_subOther <;> assumption) | exact _root_.Risch.S2b.towerFreeOfVar_subOther
example : type_of% @S2bStatements.towerFreeOfVar_subOther = type_of% @_root_.Risch.S2b.towerFreeOfVar_subOther := rfl
#same_binders S2bStatements.towerFreeOfVar_subOther Risch.S2b.towerFreeOfVar_subOther
end T_towerFreeOfVar_subOther

section T_isPowQ_complete
open Risch Risch.FF Risch.TB
theorem isPowQ_complete (q r : ℚ) (p : ℕ) (hp : 0 < p) (h : r ^ p = q) : isPowQ q p = true :=
  by
  first | (apply _root_.Risch.S2b.isPowQ_complete <;> assumption) | exact _root_.Risch.S2b.isPowQ_complete
example : type_of% @S2bStatements.isPowQ_complete = type_of% @_root_.Risch.S2b.isPowQ_complete := rfl
#same_binders S2bStatements.isPowQ_complete Risch.S2b.isPowQ_complete
end T_isPowQ_complete

section T_irrCheck_sound
open Risch Risch.FF Risch.TB MvPolynomial
variable {m : ℕ}
theorem irrCheck_sound (rep : FQRep) (pt : ℕ → ℚ) (p : ℕ) (hp : 0 < p) (β : FQ m)
    (h : irrCheck rep pt p β = true) : ∀ b : FQ m, b ^ p ≠ β :=
  by
  first | (apply _root_.Risch.S2b.irrCheck_sound <;> assumption) | exact _root_.Risch.S2b.irrCheck_sound
example : type_of% @S2bStatements.irrCheck_sound = type_of% @_root_.Risch.S2b.irrCheck_sound := rfl
#same_binders S2bStatements.irrCheck_sound Risch.S2b.irrCheck_sound
end T_irrCheck_sound

section T_not_anyConst_of_constExt
open Risch
open scoped Differential
theorem not_anyConst_of_constExt {F C L : Type} [Field F] [CharZero F] [Differential F]
    [Field C] [IsAlgClosed C] [Field L] [Differential L] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (Φ : F →+* L) (hΦ : ∀ x, Φ x′ = (Φ x)′)
    (hgen : IntermediateField.adjoin C (Set.range Φ) = ⊤) {g : F}
    (hg : ¬ HasElementaryIntegralAnyConstants F g) :
    ¬ HasElementaryIntegralAnyConstants L (Φ g) :=
  _root_.Risch.S2b.not_anyConst_of_constExt hconst hC Φ hΦ hgen hg
example : type_of% @S2bStatements.not_anyConst_of_constExt = type_of% @_root_.Risch.S2b.not_anyConst_of_constExt := rfl
#same_binders S2bStatements.not_anyConst_of_constExt Risch.S2b.not_anyConst_of_constExt
end T_not_anyConst_of_constExt


/-! Stage S2b-C2: C-D3, C-D15, C-D15′, C-D17 (without `ptDyn`), C-D6, C-D8a (moved verbatim from the v3.4 draft, with decisions (a) and (1) in `integrateE`), pinned from the repository. -/

section D_zeroLogs_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def zeroLogs_C {K : Type} [Field K] [DecidableEq K] (Lg : List (LedgerE K)) : List ℕ :=
  Lg.filterMap fun e => match e with
    | .logK i _ b false => if b = 1 then some i else none
    | _ => none
example : @S2bStatements.zeroLogs_C = @Risch.S2b.zeroLogs := rfl
end D_zeroLogs_C

section D_ZeroRebuild_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
abbrev ZeroRebuild_C (k : ℕ) :=
  FQRep → (e₀ : ExprK (FQ k)) → List ℕ → Option (RepCertC (FQ k) (FQ (k + nEL e₀)))
example : @S2bStatements.ZeroRebuild_C = @Risch.S2b.ZeroRebuild := rfl
end D_ZeroRebuild_C

section D_zrNone_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def zrNone_C : ZeroRebuild k := fun _ _ _ => none
example : @S2bStatements.zrNone_C = @Risch.S2b.zrNone := rfl
end D_zrNone_C

section D_PtProp_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
abbrev PtProp_C := FQRep → ∀ {m : ℕ}, List (FQ m) → List (ℕ → ℚ)
example : @S2bStatements.PtProp_C = @Risch.S2b.PtProp := rfl
end D_PtProp_C

section D_ptNone_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def ptNone_C : PtProp := fun _ _ _ => []
example : @S2bStatements.ptNone_C = @Risch.S2b.ptNone := rfl
end D_ptNone_C

section D_ptFuel_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def ptFuel_C (F : ℕ) : PtProp := fun rep _ bs =>
  (List.range bs.length).filterMap fun i =>
    ((List.range F).find? fun n => decEntry rep (ptEnum n) (bs.take i) (bs.getD i 0)).map ptEnum
example : @S2bStatements.ptFuel_C = @Risch.S2b.ptFuel := rfl
end D_ptFuel_C

section D_ledgerFreeAt_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def ledgerFreeAt_C (rep : FQRep) (k J : ℕ) (pts : List (ℕ → ℚ)) (L : List (LedgerE (FQ (k + J)))) :
    Bool :=
  let cf := cfFQ rep k J
  let bs := L.filterMap fun e => match e with | .logK _ _ bb _ => some bb | _ => none
  let as := L.map (·.a cf.σ)
  (List.range bs.length).all (fun i => pts.any fun pt => outSpanAt rep pt (bs.take i) (bs.getD i 0)) &&
    (List.range as.length).all fun i =>
      let pre := as.take i
      (spanQS (k := 0) (fun j : Fin pre.length => LvlK.cst 0 (pre.get j))
        (LvlK.cst 0 (as.getD i 0))).isNone
example : @S2bStatements.ledgerFreeAt_C = @Risch.S2b.ledgerFreeAt := rfl
end D_ledgerFreeAt_C

section D_freeE_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def freeE_C (rep : FQRep) (pp : PtProp) (k J : ℕ) (L : List (LedgerE (FQ (k + J)))) : Bool :=
  ledgerFreeB (cfFQ rep k J) L || ledgerFreeAt rep k J (pp rep (logBs L)) L
example : @S2bStatements.freeE_C = @Risch.S2b.freeE := rfl
end D_freeE_C

section T_radGen_sound
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {k : ℕ}
theorem radGen_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (dep : List ℕ) (g : RadGen) (hc : g.check rep k dep σ Lg = true)
    {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L] (S : ExpLog L)
    (R : Subring (FQ m)) (ψ : R →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ R) (hb : ∀ ent ∈ Lg, ent.b σ ∈ R)
    (hE : ∀ ent (he : ent ∈ Lg), algebraMap C L (ψ ⟨_, ha ent he⟩) ∈ S.A ∧
      ((∀ i c b, ent ≠ .logK i c b true) →
        S.E (algebraMap C L (ψ ⟨_, ha ent he⟩)) = algebraMap C L (ψ ⟨_, hb ent he⟩)))
    (hθ : g.mono σ Lg ∈ R) (hw : freeMono σ Lg g.ns ∈ R) :
    ψ ⟨_, hθ⟩ ^ g.n = ψ ⟨_, hw⟩ :=
  by
  exact _root_.Risch.S2b.radGen_sound (k := k) rep σ Lg dep g hc S R ψ ha hb hE hθ hw
#same_type S2bStatements.radGen_sound _root_.Risch.S2b.radGen_sound
#same_binders S2bStatements.radGen_sound Risch.S2b.radGen_sound
end T_radGen_sound

section T_radDer_sound
-- ADR 0064 N1 (signed off 2026-12-11; amended at §10 and A1, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {k : ℕ}
theorem radDer_sound (rep : FQRep) {m : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (dep : List ℕ) (gens : List RadGen) (d : RadDer) (hd : d.check rep k dep σ Lg gens = true)
    (hgc : ∀ g ∈ gens, g.check rep k dep σ Lg = true)
    {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L] (S : ExpLog L)
    (R : Subring (FQ m)) (ψ : R →+* C)
    (ha : ∀ ent ∈ Lg, ent.a σ ∈ R) (hb : ∀ ent ∈ Lg, ent.b σ ∈ R)
    (hE : ∀ ent (he : ent ∈ Lg), algebraMap C L (ψ ⟨_, ha ent he⟩) ∈ S.A ∧
      ((∀ i c b, ent ≠ .logK i c b true) →
        S.E (algebraMap C L (ψ ⟨_, ha ent he⟩)) = algebraMap C L (ψ ⟨_, hb ent he⟩)))
    (hθ : ∀ g ∈ gens, g.mono σ Lg ∈ R) (hσ : σ.getD d.j 0 ∈ R) (hw : freeMono σ Lg d.ms ∈ R) :
    ψ ⟨_, hσ⟩ = ((gens.attach.zip d.cs).map fun gc =>
      ψ ⟨gc.1.1.mono σ Lg, hθ gc.1.1 gc.1.2⟩ ^ gc.2).prod * ψ ⟨_, hw⟩ :=
  by
  exact _root_.Risch.S2b.radDer_sound (k := k) rep σ Lg dep gens d hd hgc S R ψ ha hb hE hθ hσ hw
#same_type S2bStatements.radDer_sound _root_.Risch.S2b.radDer_sound
#same_binders S2bStatements.radDer_sound Risch.S2b.radDer_sound
end T_radDer_sound

section T_kummer_tower_elem_iff
-- ADR 0064 N1 (signed off 2026-12-11)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
theorem kummer_tower_elem_iff {F₀ : Type} [Field F₀] [CharZero F₀] [Differential F₀]
    {F : Type} [Field F] [Differential F] [Algebra F₀ F] [DifferentialAlgebra F₀ F]
    [FiniteDimensional F₀ F] (ns : List ℕ) (hns : ∀ n ∈ ns, 2 ≤ n) (θ : Fin ns.length → F)
    (w : Fin ns.length → F₀) (hθ : ∀ g, θ g ^ ns.get g = algebraMap F₀ F (w g))
    (hθ' : ∀ g, (θ g)′ = 0)
    (hli : LinearIndependent F₀ (fun e : {e // e ∈ boxIdx ns} =>
      ((List.finRange ns.length).map fun g => θ g ^ e.1.getD g 0).prod))
    (fs : List ℕ → F₀) :
    HasElementaryIntegralAnyConstants F ((boxIdx ns).map (fun e =>
        ((List.finRange ns.length).map fun g => θ g ^ e.getD g 0).prod * algebraMap F₀ F (fs e))).sum ↔
      ∀ e ∈ boxIdx ns, HasElementaryIntegralAnyConstants F₀ (fs e) :=
  by
  first | (apply _root_.Risch.S2b.kummer_tower_elem_iff <;> assumption) | exact _root_.Risch.S2b.kummer_tower_elem_iff
#same_type S2bStatements.kummer_tower_elem_iff _root_.Risch.S2b.kummer_tower_elem_iff
#same_binders S2bStatements.kummer_tower_elem_iff Risch.S2b.kummer_tower_elem_iff
end T_kummer_tower_elem_iff

section T_radRoute_sound
-- ADR 0064 N1 (signed off 2026-12-11)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
theorem radRoute_sound (rad : RelProp) (pp : PtProp) (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (P : (m : ℕ) → RunParamsE (FQ m)) (hP : ∀ m, (P m).SoundE.{0} checkTowerS)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) (hW : c.hasW = false)
    (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)
    (parts : List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f))
    (hr : radRoute P rad pp rep e₀ c o = some (rc, sc, parts))
    (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : FQ k →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)
    (hyp : HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit) :
    (parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true →
      HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)) ∧
    (parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true →
      ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)) :=
  by
  first | (apply _root_.Risch.S2b.radRoute_sound <;> assumption) | exact _root_.Risch.S2b.radRoute_sound
#same_type S2bStatements.radRoute_sound _root_.Risch.S2b.radRoute_sound
#same_binders S2bStatements.radRoute_sound Risch.S2b.radRoute_sound
end T_radRoute_sound

section D_radRoute_C
-- ADR 0064 N1 (signed off 2026-12-11; parts amended at §13 (F4); check and parts amended at §16.7 (W), signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {k : ℕ}
def radRoute_C (P : (m : ℕ) → RunParamsE (FQ m)) (rad : RelProp) (pp : PtProp) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀))) :
    Option (RadCert × SplitCertR (k + nEL e₀) o.n ×
      List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)) :=
  let cf := cfFQ rep k (nEL e₀)
  let ok := fun (cand : RadCert × SplitCertR (k + nEL e₀) o.n) =>
    cand.1.check rep k cf.σ o.ledger && cand.2.check k cf.σ o.ledger cand.1 o.top &&
      cand.1.dep.all (fun j => towerFreeOfVar canonRep (symVar k j) o.T) &&
      freeE rep pp k (nEL e₀) (o.ledger.filter fun ent => !cand.1.dep.contains ent.idx)
  match (rad (e₀.mapC cf.ι).subterms c.visit cf.σ o.ledger o.top).find? ok with
  | none => none
  | some (rc, sc) => some (rc, sc, sc.parts.map fun fi =>
      ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)
example : @S2bStatements.radRoute_C = @Risch.S2b.radRoute := rfl
end D_radRoute_C

section D_integrateE_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def integrateE_C (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp)
    (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) : ResultE rep e₀ :=
  match buildS e₀ with
  | some c =>
    match h : repOfS e₀ c with
    | .ok o => .viaP c o h (rischK₀E (P k) checkTowerS o.T o.top)
    | .error _ => fromBuilder
  | none => fromBuilder
where
  /-- The relation route on a checked certificate without a descent (C-D9–C-D11, C-D16; **amended,
  ADR 0064 N1-D5 (signed off 2026-12-11): the radical route**): the first candidate whose radical
  certificate (N1-D2) and split (N1-D3) pass, whose tower is free of the dependent symbols, and whose
  free entries (the ledger without the dependent ones) pass `freeE`; its parts are run. -/
  relRoute (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) : ResultE rep e₀ :=
    -- S2b-C1 (the lead, 2026-12-03, decision (a)): a witness certificate is refused here until S2b-W
    if !kummer || c.hasW then .refused .notFree
    else
      match radRoute P rel pp rep e₀ c o with
      | none => .refused .notFree
      | some (rc, sc, parts) => .ranRel c o h hd rc sc parts
  /-- A checked certificate, run; `onNotFree` is called without a descent and a free ledger.
  **(S2b-C2, the lead 2026-12-03, decision (1))** A certificate with a witness generator
  (`c.hasW`) is refused (`notFree`) until S2b-W, which realizes `WitExt`; `S2bInR` excludes every
  input producing one, so no completeness in scope is lost. The `ranAbsW`/`ranGenW` branches stay
  for S2b-W. -/
  runCert (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (onNotFree : o.descent = none → ResultE rep e₀) : ResultE rep e₀ :=
    -- S2b-C2 (the lead, 2026-12-03, decision (1)): a witness certificate is refused until S2b-W
    if c.hasW then .refused .notFree else
    match hd : o.descent with
    | some (T₀, top₀) =>
      let r := rischK₀E (P k) checkTowerS T₀ top₀
      if c.hasW then .ranAbsW c o h T₀ top₀ hd r else .ranAbs c o h T₀ top₀ hd r
    | none =>
      if freeE rep pp k (nEL e₀) o.ledger then
        let r := rischK₀E (P (k + nEL e₀)) checkTowerS o.T o.top
        if c.hasW then .ranGenW c o h hd r else .ranGen c o h hd r
      else onNotFree hd
  fromBuilder : ResultE rep e₀ :=
    let cf := cfFQ rep k (nEL e₀)
    match B.build rep e₀ with
    | .error w => .refused (.builder w)
    | .ok c =>
      match h : repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
      | .error m => .refused (.unchecked m)
      | .ok o =>
        runCert c o h fun hd =>
          -- (v3) the zero-log hook (C-D15′): only where the certificate would otherwise end in
          -- the relation route, so every other answer is unchanged (conservativity, N-7)
          match zeroLogs o.ledger, zr rep e₀ (zeroLogs o.ledger) with
          | _ :: _, some c' =>
            match h' : repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c' with
            | .ok o' =>
              if (zeroLogs o'.ledger).isEmpty then runCert c' o' h' (relRoute c' o' h')
              else relRoute c o h hd
            | .error _ => relRoute c o h hd
          | _, _ => relRoute c o h hd
example : @S2bStatements.integrateE_C = @Risch.S2b.integrateE := rfl
end D_integrateE_C

section D_S2bIn_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def S2bIn_C (e₀ : ExprK (FQ k)) : Prop := InTransClass e₀ ∧ sfIn e₀ = true
example : @S2bStatements.S2bIn_C = @Risch.S2b.S2bIn := rfl
end D_S2bIn_C

section D_ExpSound_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Analytic in
def ExpSound_C {rep : FQRep} (run : (e₀ : ExprK (FQ k)) → ResultE rep e₀) : Prop :=
  ∀ (e₀ : ExprK (FQ k)) (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (κ : FQ k →+* C), (∀ c : C, (algebraMap C L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
    e₀.Defined ((algebraMap C L).comp κ) S X → (run e₀).Hyp κ S → (run e₀).Holds κ S X
example : @S2bStatements.ExpSound_C = @Risch.S2b.ExpSound := rfl
end D_ExpSound_C

section D_kindN_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def kindN_C {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → ℕ
  | .integral .. => 0 | .notElementary => 1 | .unknown => 2 | .invalidTower _ => 3
example : @S2bStatements.kindN_C = @Risch.S2b.kindN := rfl
end D_kindN_C

section D_ResultE_kind_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def ResultE_kind_C {rep : FQRep} {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Option ℕ
  | .viaP _ _ _ r | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r | .ranAbsW _ _ _ _ _ _ r
  | .ranGenW _ _ _ _ r => some (kindN r)
  | _ => none
example : @S2bStatements.ResultE_kind_C = @Risch.S2b.ResultE.kind := rfl
end D_ResultE_kind_C

section T_last_zero_of_not_span
open Risch Risch.FF Risch.TB Risch.TB.LocalSpecF
variable {V : Type} [Field V] [CharZero V]
theorem last_zero_of_not_span (n : ℕ) (g : Fin (n + 1) → V)
    (hg : ∀ r : Fin n → ℚ, (∑ j, (r j : V) * g j.castSucc) ≠ g (Fin.last n))
    (m : Fin (n + 1) → ℚ) (hm : ∑ i, (m i : V) * g i = 0) : m (Fin.last n) = 0 :=
  _root_.Risch.TB.last_zero_of_not_span n g hg m hm
#same_type S2bStatements.last_zero_of_not_span _root_.Risch.TB.last_zero_of_not_span
#same_binders S2bStatements.last_zero_of_not_span Risch.TB.last_zero_of_not_span
end T_last_zero_of_not_span

section T_outSpanAt_sound
open Risch Risch.FF Risch.TB Risch.TB.LocalSpecF
theorem outSpanAt_sound (rep : FQRep) (k J : ℕ) (pt : ℕ → ℚ) (bs : List (FQ (k + J)))
    (κ : FQ (k + J)) (hpt : outSpanAt rep pt bs κ = true) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 →
      m ⟨bs.length, by simp⟩ = 0 :=
  by
  first | (apply _root_.Risch.TB.outSpanAt_sound <;> assumption) | exact _root_.Risch.TB.outSpanAt_sound
#same_type S2bStatements.outSpanAt_sound _root_.Risch.TB.outSpanAt_sound
#same_binders S2bStatements.outSpanAt_sound Risch.TB.outSpanAt_sound
end T_outSpanAt_sound

section T_indep_of_prefixes
open Risch Risch.FF Risch.TB Risch.TB.LocalSpecF
theorem indep_of_prefixes {K : Type*} [Field K] (bs : List K)
    (h : ∀ i (hi : i < bs.length), ∀ m : Fin (bs.take i ++ [bs.getD i 0]).length → ℤ,
      (∏ j, (bs.take i ++ [bs.getD i 0]).get j ^ m j) ^ 2 = 1 → m ⟨i, by simp; omega⟩ = 0) :
    ∀ m : Fin bs.length → ℤ, (∏ j, bs.get j ^ m j) ^ 2 = 1 → m = 0 :=
  by
  first | (apply _root_.Risch.TB.indep_of_prefixes <;> assumption) | exact _root_.Risch.TB.indep_of_prefixes
#same_type S2bStatements.indep_of_prefixes _root_.Risch.TB.indep_of_prefixes
#same_binders S2bStatements.indep_of_prefixes Risch.TB.indep_of_prefixes
end T_indep_of_prefixes

section T_ledgerFreeAt_sound
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
theorem ledgerFreeAt_sound (rep : FQRep) (k J : ℕ) (pts : List (ℕ → ℚ))
    (Lg : List (LedgerE (FQ (k + J)))) (h : ledgerFreeAt rep k J pts Lg = true) :
    LedgerFree (symsFQ k J) Lg :=
  by
  first | (apply _root_.Risch.S2b.ledgerFreeAt_sound <;> assumption) | exact _root_.Risch.S2b.ledgerFreeAt_sound
#same_type S2bStatements.ledgerFreeAt_sound _root_.Risch.S2b.ledgerFreeAt_sound
#same_binders S2bStatements.ledgerFreeAt_sound Risch.S2b.ledgerFreeAt_sound
end T_ledgerFreeAt_sound

section T_freeE_sound
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
theorem freeE_sound (rep : FQRep) (pp : PtProp) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (h : freeE rep pp k J Lg = true) : LedgerFree (symsFQ k J) Lg :=
  by
  first | (apply _root_.Risch.S2b.freeE_sound <;> assumption) | exact _root_.Risch.S2b.freeE_sound
#same_type S2bStatements.freeE_sound _root_.Risch.S2b.freeE_sound
#same_binders S2bStatements.freeE_sound Risch.S2b.freeE_sound
end T_freeE_sound

section T_relRoute_hasW
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
theorem relRoute_hasW (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (pp : PtProp) (kummer : Bool) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) (hW : c.hasW = true) :
    integrateE.relRoute (P := P) (rel := rel) (pp := pp) (kummer := kummer) (rep := rep) (e₀ := e₀)
      c o h hd = ResultE.refused .notFree :=
  by
  first | (apply _root_.Risch.S2b.relRoute_hasW <;> assumption) | exact _root_.Risch.S2b.relRoute_hasW
#same_type S2bStatements.relRoute_hasW _root_.Risch.S2b.relRoute_hasW
#same_binders S2bStatements.relRoute_hasW Risch.S2b.relRoute_hasW
end T_relRoute_hasW

section T_runCert_hasW
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
theorem runCert_hasW (P : (m : ℕ) → RunParamsE (FQ m)) (pp : PtProp) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (onNotFree : o.descent = none → ResultE rep e₀) (hW : c.hasW = true) :
    integrateE.runCert (P := P) (pp := pp) (rep := rep) (e₀ := e₀) c o h onNotFree =
      ResultE.refused .notFree :=
  by
  first | (apply _root_.Risch.S2b.runCert_hasW <;> assumption) | exact _root_.Risch.S2b.runCert_hasW
#same_type S2bStatements.runCert_hasW _root_.Risch.S2b.runCert_hasW
#same_binders S2bStatements.runCert_hasW Risch.S2b.runCert_hasW
end T_runCert_hasW

section T_hyp_real
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Analytic
theorem hyp_real (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k)
    (pp : PtProp) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hcase : match integrateE P rel zr pp true B rep e₀ with
      | .viaP .. | .ranAbs .. | .ranAbsW .. => True
      | .ranGen .. | .ranGenW .. | .ranRel .. => False
      | .refused _ => True) :
    (integrateE P rel zr pp true B rep e₀).Hyp κ (cS r) :=
  by
  first | (apply _root_.Risch.S2b.hyp_real <;> assumption) | exact _root_.Risch.S2b.hyp_real
#same_type S2bStatements.hyp_real _root_.Risch.S2b.hyp_real
#same_binders S2bStatements.hyp_real Risch.S2b.hyp_real
end T_hyp_real

section T_hyp_real_indep
-- ADR 0063 S4-S6 (signed off 2026-12-11; E2 option (a): for the headline's run; `ranGen`'s hypothesis per E3 option (i))
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {k : ℕ}
open Risch.Analytic
theorem hyp_real_indep (rep : FQRep) (e₀ : ExprK (FQ k))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .ranRel .. => False
      | _ => True) :
    (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r) :=
  by
  first | (apply _root_.Risch.S2b.hyp_real_indep <;> assumption) | exact _root_.Risch.S2b.hyp_real_indep
#same_type S2bStatements.hyp_real_indep _root_.Risch.S2b.hyp_real_indep
#same_binders S2bStatements.hyp_real_indep Risch.S2b.hyp_real_indep
end T_hyp_real_indep

section T_integrateE_sound
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
theorem integrateE_sound (P : (m : ℕ) → RunParamsE (FQ m))
    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (B : TowerBuilderFQ k) (rep : FQRep) : ExpSound (integrateE P rel zr pp kummer B rep) :=
  by
  first | (apply _root_.Risch.S2b.integrateE_sound <;> assumption) | exact _root_.Risch.S2b.integrateE_sound
#same_type S2bStatements.integrateE_sound _root_.Risch.S2b.integrateE_sound
#same_binders S2bStatements.integrateE_sound Risch.S2b.integrateE_sound
end T_integrateE_sound

section T_integrateE_conservative
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
theorem integrateE_conservative (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (hag : AgreeOnLog (P k) PD) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true)
    (hb : buildS e₀ = some c) :
    integrateE P rel zr pp kummer B rep e₀ = .viaP c o h (rischK₀ PD checkTowerS o.T o.top) :=
  by
  first | (apply _root_.Risch.S2b.integrateE_conservative <;> assumption) | exact _root_.Risch.S2b.integrateE_conservative
#same_type S2bStatements.integrateE_conservative _root_.Risch.S2b.integrateE_conservative
#same_binders S2bStatements.integrateE_conservative Risch.S2b.integrateE_conservative
end T_integrateE_conservative


section T_integrateE_conservative_builder
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
theorem integrateE_conservative_builder (P : (m : ℕ) → RunParamsE (FQ m))
    (hag : ∀ m, AgreeOnLog (P m) PD) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (rep : FQRep) (e₀ : ExprK (FQ k)) (n : ℕ)
    (hlog : ∀ (c : RepCertK) (o : RepOutK (FQ k)), buildS e₀ = some c → repOfS e₀ c = .ok o →
      logTowerB o.T = true) :
    (match integrateC (⟨cfFQ rep k (nEL e₀)⟩ : RunC (FQ k) (FQ (k + nEL e₀))) e₀ with
      | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r => some (kindN r)
      | _ => none) = some n →
    (integrateE P rel zr pp kummer (towerBuilderFQ k) rep e₀).kind = some n :=
  by
  first | (apply _root_.Risch.S2b.integrateE_conservative_builder <;> assumption) | exact _root_.Risch.S2b.integrateE_conservative_builder
#same_type S2bStatements.integrateE_conservative_builder _root_.Risch.S2b.integrateE_conservative_builder
#same_binders S2bStatements.integrateE_conservative_builder Risch.S2b.integrateE_conservative_builder
end T_integrateE_conservative_builder

/-! Stage S2b-P1: `expArgHasLog`, C-D14 `S2bInR` (v4, widened), C-D17d `ptDyn`, pinned from the repository. -/

section D_expArgHasLog_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def expArgHasLog_C (e₀ : ExprK (FQ k)) : Bool :=
  e₀.subterms.any fun s => match s with
    | .exp a => a.subterms.any fun t => match t with | .log _ => true | _ => false
    | _ => false
example : @S2bStatements.expArgHasLog_C = @Risch.S2b.expArgHasLog := rfl
end D_expArgHasLog_C

section D_S2bInR_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
def S2bInR_C (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ expArgHasLog e₀ = false
example : @S2bStatements.S2bInR_C = @Risch.S2b.S2bInR := rfl
end D_S2bInR_C

/-! ADR 0063 step 3 (signed off 2026-12-11, conditional sign-off of the lead): S3-D1 `S2bInW`, S3-S1
`buildFQ_noLedger_cert`, S3-S2 `S2bInW_of_S2bInR`; C-S2 and A2-S8 amended to `S2bInW rep`. -/

section D_S2bInW_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
variable {k : ℕ}
def S2bInW_C (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bInR e₀ ∨ (InTransClass e₀ ∧ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)
example : @S2bStatements.S2bInW_C = @Risch.S2b.S2bInW := rfl
end D_S2bInW_C

section T_buildFQ_noLedger_cert
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
theorem buildFQ_noLedger_cert (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    c.hasW = false ∧ c.ledger = [] :=
  by
  first | (apply _root_.Risch.S2b.buildFQ_noLedger_cert <;> assumption) | exact _root_.Risch.S2b.buildFQ_noLedger_cert
#same_type S2bStatements.buildFQ_noLedger_cert _root_.Risch.S2b.buildFQ_noLedger_cert
#same_binders S2bStatements.buildFQ_noLedger_cert Risch.S2b.buildFQ_noLedger_cert
end T_buildFQ_noLedger_cert

section T_S2bInW_of_S2bInR
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
variable {k : ℕ}
theorem S2bInW_of_S2bInR (rep : FQRep) (e₀ : ExprK (FQ k)) (h : S2bInR e₀) : S2bInW rep e₀ :=
  by
  first | (apply _root_.Risch.S2b.S2bInW_of_S2bInR <;> assumption) | exact _root_.Risch.S2b.S2bInW_of_S2bInR
#same_type S2bStatements.S2bInW_of_S2bInR _root_.Risch.S2b.S2bInW_of_S2bInR
#same_binders S2bStatements.S2bInW_of_S2bInR Risch.S2b.S2bInW_of_S2bInR
end T_S2bInW_of_S2bInR

/-! ADR 0063 step 4.2 (signed off 2026-12-11): S4-D5 `S2bInW₂`, S4-S1c `S2bInW₂_of_S2bInW`, and S4-S4's
no-descent half `buildFQ_noWit_cert_nodesc` (a new pin: S4-S4 with `c.descent = none` as a hypothesis;
S4-S4's descent half is stage 4.3's). -/

section D_S2bInW₂_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
variable {k : ℕ}
def S2bInW₂_C (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bInW rep e₀ ∨ (InTransClassI rep e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀)
example : @S2bStatements.S2bInW₂_C = @Risch.S2b.S2bInW₂ := rfl
end D_S2bInW₂_C

section T_S2bInW₂_of_S2bInW
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
variable {k : ℕ}
theorem S2bInW₂_of_S2bInW (rep : FQRep) (e₀ : ExprK (FQ k)) (h : S2bInW rep e₀) :
    S2bInW₂ rep e₀ :=
  by
  first | (apply _root_.Risch.S2b.S2bInW₂_of_S2bInW <;> assumption) | exact _root_.Risch.S2b.S2bInW₂_of_S2bInW
#same_type S2bStatements.S2bInW₂_of_S2bInW _root_.Risch.S2b.S2bInW₂_of_S2bInW
#same_binders S2bStatements.S2bInW₂_of_S2bInW Risch.S2b.S2bInW₂_of_S2bInW
end T_S2bInW₂_of_S2bInW

section T_buildFQ_noWit_cert_nodesc
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
theorem buildFQ_noWit_cert_nodesc (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :
    c.hasW = false ∧ ∃ rn,
      Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn ∧
      c.ledger = (BR.st (bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
        e₀.subterms [] [] (some []))).L :=
  by
  first | (apply _root_.Risch.S2b.buildFQ_noWit_cert_nodesc <;> assumption) | exact _root_.Risch.S2b.buildFQ_noWit_cert_nodesc
#same_type S2bStatements.buildFQ_noWit_cert_nodesc _root_.Risch.S2b.buildFQ_noWit_cert_nodesc
#same_binders S2bStatements.buildFQ_noWit_cert_nodesc Risch.S2b.buildFQ_noWit_cert_nodesc
end T_buildFQ_noWit_cert_nodesc

/-! ADR 0063 step 4.3 (signed off 2026-12-11; D1(a), the lead 2026-12-11): S4-S4 in full,
`buildFQ_noWit_cert` (pass 2's certificate is taken only when it carries no witness generator). -/

section T_buildFQ_noWit_cert
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
theorem buildFQ_noWit_cert (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    c.hasW = false ∧ (c.descent = none → ∃ rn,
      Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn ∧
      c.ledger = (BR.st (bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
        e₀.subterms [] [] (some []))).L) :=
  by
  first | (apply _root_.Risch.S2b.buildFQ_noWit_cert <;> assumption) | exact _root_.Risch.S2b.buildFQ_noWit_cert
#same_type S2bStatements.buildFQ_noWit_cert _root_.Risch.S2b.buildFQ_noWit_cert
#same_binders S2bStatements.buildFQ_noWit_cert Risch.S2b.buildFQ_noWit_cert
end T_buildFQ_noWit_cert

section D_ptDyn_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.TB.FQOps
def ptDyn_C : PtProp := fun rep _ bs =>
  (List.range bs.length).filterMap fun i =>
    if h : ∀ b ∈ bs.take i ++ [bs.getD i 0], b ≠ 0 ∧ (FQOps.rep? rep b).isSome then
      some (FQOps.decPt rep (bs.take i) (bs.getD i 0) h)
    else none
example : @S2bStatements.ptDyn_C = @Risch.S2b.ptDyn := rfl
end D_ptDyn_C

section T_exists_decPt_lawful
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.TB.FQOps
theorem exists_decPt_lawful (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {m : ℕ} (bs : List (FQ m)) (κ : FQ m) (h0 : ∀ b ∈ bs ++ [κ], b ≠ 0) :
    ∃ n, decEntry rep (ptEnum n) bs κ = true :=
  by
  first | (apply _root_.Risch.S2b.exists_decPt_lawful <;> assumption) | exact _root_.Risch.S2b.exists_decPt_lawful
#same_type S2bStatements.exists_decPt_lawful _root_.Risch.S2b.exists_decPt_lawful
#same_binders S2bStatements.exists_decPt_lawful Risch.S2b.exists_decPt_lawful
end T_exists_decPt_lawful

section T_freeE_complete
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.TB.FQOps
theorem freeE_complete (rep : FQRep) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (hb : ∀ b ∈ logBs Lg, b ≠ 0 ∧ (FQOps.rep? rep b).isSome)
    (hf : LedgerFree (symsFQ k J) Lg) : freeE rep ptDyn k J Lg = true :=
  by
  first | (apply _root_.Risch.S2b.freeE_complete <;> assumption) | exact _root_.Risch.S2b.freeE_complete
#same_type S2bStatements.freeE_complete _root_.Risch.S2b.freeE_complete
#same_binders S2bStatements.freeE_complete Risch.S2b.freeE_complete
end T_freeE_complete

/-! Stage S2b-P2: `buildFQ_noW`, `buildFQ_ledgerFree` (signed text; the latter widened at known debt 27's steps 3–4). -/

section T_buildFQ_noW
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.TB.W0 Risch.TB.L5 Risch.TB.R3 Risch.TB.AI Risch.Analytic
open scoped Differential
theorem buildFQ_noW (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) : c.hasW = false :=
  by
  first | (apply _root_.Risch.S2b.buildFQ_noW <;> assumption) | exact _root_.Risch.S2b.buildFQ_noW
#same_type S2bStatements.buildFQ_noW _root_.Risch.S2b.buildFQ_noW
#same_binders S2bStatements.buildFQ_noW Risch.S2b.buildFQ_noW
end T_buildFQ_noW

section T_buildFQ_ledgerFree
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.TB.W0 Risch.TB.L5 Risch.TB.R3 Risch.TB.AI Risch.Analytic
open scoped Differential
theorem buildFQ_ledgerFree (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k : ℕ)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger ∧ ∀ x ∈ logBs c.ledger, x ≠ 0 :=
  by
  first | (apply _root_.Risch.S2b.buildFQ_ledgerFree <;> assumption) | exact _root_.Risch.S2b.buildFQ_ledgerFree
#same_type S2bStatements.buildFQ_ledgerFree _root_.Risch.S2b.buildFQ_ledgerFree
#same_binders S2bStatements.buildFQ_ledgerFree Risch.S2b.buildFQ_ledgerFree
end T_buildFQ_ledgerFree

/-! Stage S2b-P3: C-D5, C-D7, C-D8, C-D13, C-D15″, C-D3′ (amended), pinned from the repository; C-S2 (signed text). -/

section D_ResultE_Decided_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Roots
def ResultE_Decided_C {rep : FQRep} {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Prop
  | .viaP _ _ _ r | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r | .ranAbsW _ _ _ _ _ _ r
  | .ranGenW _ _ _ _ r =>
    match r with
    | .integral _ _ | .notElementary => True
    | _ => False
  | .ranRel _ _ _ _ _ _ parts =>
    parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true ∨
    parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true
  | .refused _ => False
example : @S2bStatements.ResultE_Decided_C = @Risch.S2b.ResultE.Decided := rfl
end D_ResultE_Decided_C

section D_RefuseE_Meaning_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Roots
def RefuseE_Meaning_C (rep : FQRep) (S : ExprK (FQ k) → Prop) (e₀ : ExprK (FQ k)) : RefuseE → Prop
  | .builder w => w.Meaning (cfFQ rep k (nEL e₀)) e₀
  | _ => ¬ (ValidC e₀ ∧ S e₀)
example : @S2bStatements.RefuseE_Meaning_C = @Risch.S2b.RefuseE.Meaning := rfl
end D_RefuseE_Meaning_C

section D_ExpCompleteOn_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Roots
structure ExpCompleteOn_C {rep : FQRep} (S : ExprK (FQ k) → Prop)
    (run : (e₀ : ExprK (FQ k)) → ResultE rep e₀) : Prop where
  sound : ExpSound run
  total : ∀ e₀, ValidC e₀ → S e₀ → (run e₀).Decided
  refused_meaning : ∀ e₀ why, run e₀ = .refused why → why.Meaning rep S e₀
#same_inductive S2bStatements.ExpCompleteOn_C Risch.S2b.ExpCompleteOn
end D_ExpCompleteOn_C

section D_RadFlatRun_C
-- ADR 0064 N1-D7′/N1-D7″/N1-D7 (signed off 2026-12-12, §14.3 and §16.7)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {k : ℕ}
def RadFlatRun_C (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  let cf := cfFQ rep k (nEL e₀)
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    let st := BR.st (bpass cf rn sub sub0 [] [] (some []))
    let deps := (RadDyn.splitLedger cf.σ st.L).2
    let dep := deps.map fun d => (st.L.getD d.1 (.expK 0 0)).idx
    (∀ j ∈ dep, towerFreeOfVar canonRep (symVar k j) st.s.T = true) ∧
    (∀ d ∈ deps, ∀ ir ∈ d.2, ir.2 ≠ 0 → ∀ j ∈ dep,
      freeOfVar canonRep (symVar k j) ((st.L.getD ir.1 (.expK 0 0)).b cf.σ) = true) ∧
    ∀ ent ∈ st.L, ∀ j ∈ dep,
      denFreeOfVar canonRep (symVar k j) (ent.a cf.σ) = true ∧
        denFreeOfVar canonRep (symVar k j) (ent.b cf.σ) = true
example : @S2bStatements.RadFlatRun_C = @Risch.S2b.RadFlatRun := rfl
end D_RadFlatRun_C

section D_KummerRun_C
-- ADR 0064 N1-D7′/N1-D7″/N1-D7 (signed off 2026-12-12, §14.3 and §16.7)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {k : ℕ}
def KummerRun_C (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  let cf := cfFQ rep k (nEL e₀)
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    let st := BR.st (bpass cf rn sub sub0 [] [] (some []))
    let sp := RadDyn.splitLedger cf.σ st.L
    let dep := sp.2.map fun d => (st.L.getD d.1 (.expK 0 0)).idx
    ∀ gens ders, RadDyn.gensOf st.L sp.1 sp.2 = some (gens, ders) →
      ∃ w : Fin gens.length → freeField rep k (nEL e₀) dep,
        (∀ g, (w g : FQ (k + nEL e₀)) = freeMono cf.σ st.L (gens.get g).ns) ∧
        IsField (MvPolynomial (Fin gens.length) (freeField rep k (nEL e₀) dep) ⧸
          Ideal.span (Set.range fun g : Fin gens.length =>
            MvPolynomial.X (R := freeField rep k (nEL e₀) dep) g ^ (gens.get g).n -
              MvPolynomial.C (σ := Fin gens.length) (w g)))
example : @S2bStatements.KummerRun_C = @Risch.S2b.KummerRun := rfl
end D_KummerRun_C

section D_LedgerIndepN1_C
-- ADR 0064 N1-D7‴/N1-D7⁗ ((d), signed off 2026-12-13, §16.19)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential
variable {k : ℕ}
def LedgerIndepN1_C (rep : FQRep) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ) : Prop :=
  let cf := cfFQ rep k (nEL e₀)
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∃ s : ℕ → ℂ, ∀ rn, Reached cf sub sub0 rn →
    let st := BR.st (bpass cf rn sub sub0 [] [] (some []))
    let dep := (RadDyn.splitLedger cf.σ st.L).2.map fun d => (st.L.getD d.1 (.expK 0 0)).idx
    let U : Set ℕ := {i | (∃ ent ∈ st.L, ent.idx = i) ∧ i ∉ dep}
    AlgebraicIndependent κ.fieldRange (fun i : U => s i) ∧
    ∀ (κ' : FQ (k + nEL e₀) →+* ℂ) (ψ : radRing rep k (nEL e₀) dep →+* ℂ),
      (∀ c₀, κ' (cf.ι c₀) = κ c₀) → (∀ i ∈ U, κ' (cf.σ.getD i 0) = s i) →
      (∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), y ∈ freeField rep k (nEL e₀) dep →
        ψ ⟨y, hy⟩ = κ' y) →
      (∀ j ∈ dep, ∀ hj : cf.σ.getD j 0 ∈ radRing rep k (nEL e₀) dep, ψ ⟨_, hj⟩ = s j) →
      ∀ ent ∈ st.L, ∃ (ha : ent.a cf.σ ∈ radRing rep k (nEL e₀) dep)
          (hb : ent.b cf.σ ∈ radRing rep k (nEL e₀) dep),
        algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, ha⟩) ∈ (cS r).A ∧ match ent with
          | .logK _ _ _ true =>
              (cS r).E (2 * algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, ha⟩)) =
                algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, hb⟩) ^ 2
          | _ => (cS r).E (algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, ha⟩)) = algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, hb⟩)
example : @S2bStatements.LedgerIndepN1_C = @Risch.S2b.LedgerIndepN1 := rfl
end D_LedgerIndepN1_C

section D_InTransClassN1_C
-- ADR 0064 N1-D7‴/N1-D7⁗ ((d), signed off 2026-12-13, §16.19)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential
variable {k : ℕ}
def InTransClassN1_C (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  ∃ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ ∧
    LedgerIndepN1 rep e₀ κ r
example : @S2bStatements.InTransClassN1_C = @Risch.S2b.InTransClassN1 := rfl
end D_InTransClassN1_C

section D_S2bInN1_C
-- ADR 0064 N1-D7′/N1-D7″/N1-D7 (signed off 2026-12-12, §14.3 and §16.7; (d) 2026-12-13, §16.19)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
variable {k : ℕ}
def S2bInN1_C (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ RadFlatRun rep e₀ ∧ KummerRun rep e₀ ∧
    InTransClassN1 rep e₀
example : @S2bStatements.S2bInN1_C = @Risch.S2b.S2bInN1 := rfl
end D_S2bInN1_C

section D_relDyn_C
-- ADR 0064 N1.2: C-D13's body is radDyn (signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Roots
def relDyn_C : RelProp := RadDyn.radDyn
example : @S2bStatements.relDyn_C = @Risch.S2b.relDyn := rfl
end D_relDyn_C

section D_radDyn_C
-- ADR 0064 N1.2: C-D13's body (signed off 2026-12-12, §9, with §10's gensOf; W; M, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.S2b.RadDyn
def radDyn_C : RelProp := fun {m n} sub vs σ Lg _top =>
  let k := m - σ.length
  let (free, deps) := splitLedger σ Lg
  if deps = [] then [] else
  match gensOf Lg free deps with
  | none => []
  | some (gens, ders) =>
    let rc : RadCert := ⟨gens, ders⟩
    match reduceTop (n := n) k sub vs σ Lg rc with
    | some sc => [(rc, sc)]
    | none => []
example : @S2bStatements.radDyn_C = @Risch.S2b.RadDyn.radDyn := rfl
end D_radDyn_C

section D_mvisitW_C
-- ADR 0064 N1.2: the mirrored visit, reduceTop's walk (§16.8, M; genE amended to descend `v − q`,
-- option (a), the lead 2026-12-13, §16.22). radDyn's pin names reduceTop, so the mirror is pinned here.
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.S2b.RadDyn
variable {m : ℕ} {D : List ℕ}
def mvisitW_C (rep : FQRep) (G : ℕ) (σ : List (FQ m)) (L : List (LedgerE (FQ m)))
    (sub : List (ExprK (FQ m))) (s : MSt m D) (p : ℕ) (a : AnnC (FQ m)) : Option (MSt m D) := do
  let V := D.length + G
  let node ← sub[p]?
  let ch (c : ExprK (FQ m)) := s.get (posOf sub c)
  let pc := fun (x : LvlK ↥(subD m D) s.n) => ((WP.cst V x, WP.cst V 1) : WP m D s.n × WP m D s.n)
  let pmul := fun (a b : WP m D s.n × WP m D s.n) => (WP.mul a.1 b.1, WP.mul a.2 b.2)
  let val := fun (ab : WP m D s.n × WP m D s.n) => wpEmb ab.1 / wpEmb ab.2
  match node, a with
  | .x, .plain => pure (s.set p (pc (LvlK.x s.n)))
  | .cst c, .plain => pure (s.set p (← constWP rep G s.n c))
  | .add b c, .plain => pure (s.set p (fadd (← ch b) (← ch c)))
  | .mul b c, .plain => pure (s.set p (pmul (← ch b) (← ch c)))
  | .neg b, .plain => do let v ← ch b; pure (s.set p (WP.neg v.1, v.2))
  | .inv b, .plain => do let v ← ch b; pure (s.set p (v.2, v.1))
  | .zpow b z, .plain => do
      let v ← ch b
      pure (s.set p (if 0 ≤ z then (WP.pow V v.1 z.toNat, WP.pow V v.2 z.toNat)
        else (WP.pow V v.2 z.natAbs, WP.pow V v.1 z.natAbs)))
  | .log b, .genL h => do
      let v ← descendLv rep (val (← ch b))
      if hv : v = 0 then none else
      let hc ← constWP (D := D) rep G (s.n + 1) h
      let t : WP m D (s.n + 1) × WP m D (s.n + 1) := (WP.cst V (LvlK.t s.n), WP.cst V 1)
      pure (s.push (.log v hv) p (fadd t (WP.neg hc.1, hc.2)))
  | .exp b, .genE d c q mm => do
      let w ← descendLv rep (val (← ch b) - LvlK.cst s.n q)
      let arg := (w + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK ↥(subD m D) s.n)
      let cb ← constWP (D := D) rep G (s.n + 1) (combB σ L mm)
      let r : LvlK ↥(subD m D) (s.n + 1) :=
        npowB (LvlK.t s.n) d * LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad)
      pure (s.push (.exp arg) p (WP.mul (WP.cst V r) cb.1, cb.2))
  | .exp _, .rwE k mm => do
      let cb ← constWP rep G s.n (combB σ L mm)
      pure (s.set p (WP.mul (WP.cst V (radProdK (vecOf k s.n) s.T.rad)) cb.1, cb.2))
  | .log _, .rwL N k mm => do
      let lam ← constWP rep G s.n ((combA σ L mm - 0) / (N : FQ m))
      pure (s.set p (fadd (pc (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta)) lam))
  | _, _ => none
example : @S2bStatements.mvisitW_C = @Risch.S2b.RadDyn.mvisitW := rfl
end D_mvisitW_C

section D_mwalkW_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.S2b.RadDyn
variable {m : ℕ} {D : List ℕ}
def mwalkW_C (rep : FQRep) (G n : ℕ) (σ : List (FQ m)) (L : List (LedgerE (FQ m)))
    (sub : List (ExprK (FQ m))) (vs : List (ℕ × AnnC (FQ m))) : Option (WP m D n × WP m D n) := do
  let st ← vs.foldlM (fun s pa => mvisitW rep G σ L sub s pa.1 pa.2) (⟨0, .base, []⟩ : MSt m D)
  let ab ← st.get (sub.length - 1)
  if h : st.n = n then pure (h ▸ ab) else none
example : @S2bStatements.mwalkW_C = @Risch.S2b.RadDyn.mwalkW := rfl
end D_mwalkW_C

section D_reduceTop_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.S2b.RadDyn
def reduceTop_C {m n : ℕ} (k : ℕ) (sub : List (ExprK (FQ m))) (vs : List (ℕ × AnnC (FQ m)))
    (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (rc : RadCert) : Option (SplitCertR m n) := do
  let rep : FQRep := fun x => Risch.FF.repCanon x
  let (A, B) ← mwalkW (D := rc.dep.map (symVar k)) rep rc.gens.length n σ Lg sub vs
  splitFrom k σ Lg rc A B
example : @S2bStatements.reduceTop_C = @Risch.S2b.RadDyn.reduceTop := rfl
end D_reduceTop_C

section D_smith_C
-- ADR 0064 N1.2: C-D13's body, the Smith form (signed off §10; fuel per step, §16.12, signed off 2026-12-12)
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.S2b.RadDyn
def smith_C (M : Mat) (D B : ℕ) : Mat × Mat × Mat :=
  (List.range (min D B)).foldl (fun s t => pivot D B t (2 + (s.1.map fun r => (r.map Int.natAbs).sum).sum) s)
    (M, eye D, eye D)
example : @S2bStatements.smith_C = @Risch.S2b.RadDyn.smith := rfl
end D_smith_C

section D_zrDyn_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Roots
def zrDyn_C : ZeroRebuild k := zrNone
example : @S2bStatements.zrDyn_C = @Risch.S2b.zrDyn := rfl
end D_zrDyn_C

section D_runE_C
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Roots
abbrev runE_C (B : TowerBuilderFQ k) (rep : FQRep) (kummer : Bool := true) :
    (e₀ : ExprK (FQ k)) → ResultE rep e₀ :=
  integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn zrDyn ptDyn kummer B rep
example : @S2bStatements.runE_C = @Risch.S2b.runE := rfl
end D_runE_C

section T_integrateE_completeOn
-- ADR 0063 S4-S8 (signed off 2026-12-11): C-S2 amended in place, `S2bInW rep` → `S2bInW₂ rep`
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Roots
theorem integrateE_completeOn (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn (S2bInW₂ rep) (runE (towerBuilderFQ k) rep) :=
  by
  first | (apply _root_.Risch.S2b.integrateE_completeOn <;> assumption) | exact _root_.Risch.S2b.integrateE_completeOn
#same_type S2bStatements.integrateE_completeOn _root_.Risch.S2b.integrateE_completeOn
#same_binders S2bStatements.integrateE_completeOn Risch.S2b.integrateE_completeOn
end T_integrateE_completeOn

section T_integrateE_completeOn_repCanon
-- ADR 0063 S4-S8b (signed off 2026-12-11): `S2bInW repCanon` → `S2bInW₂ repCanon`
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
theorem integrateE_completeOn_repCanon {k : ℕ} :
    ExpCompleteOn (S2bInW₂ repCanon) (runE (towerBuilderFQ k) repCanon) :=
  by
  first | exact _root_.Risch.S2b.integrateE_completeOn_repCanon | (apply @_root_.Risch.S2b.integrateE_completeOn_repCanon)
#same_type S2bStatements.integrateE_completeOn_repCanon _root_.Risch.S2b.integrateE_completeOn_repCanon
#same_binders S2bStatements.integrateE_completeOn_repCanon Risch.S2b.integrateE_completeOn_repCanon
end T_integrateE_completeOn_repCanon

/-! Stage S2b-S: C-S6 `expLog_eq_one`, `exists_lawfulRep`, `isK₀LogForm_logDeriv`, `isK₀LogForm_deriv` (signed text). -/

section T_expLog_eq_one
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.QLog
theorem expLog_eq_one {L : Type v} [Field L] [Differential L] (S : ExpLog L) {a : L} (ha : a ∈ S.A)
    (h1 : S.E a = 1) : a = 0 :=
  by
  first | (apply _root_.Risch.S2b.expLog_eq_one <;> assumption) | exact _root_.Risch.S2b.expLog_eq_one
#same_type S2bStatements.expLog_eq_one _root_.Risch.S2b.expLog_eq_one
#same_binders S2bStatements.expLog_eq_one Risch.S2b.expLog_eq_one
end T_expLog_eq_one

section T_exists_lawfulRep
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.QLog
theorem exists_lawfulRep : ∃ rep : FQRep, ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x :=
  by
  first | (apply _root_.Risch.S2b.exists_lawfulRep <;> assumption) | exact _root_.Risch.S2b.exists_lawfulRep
#same_type S2bStatements.exists_lawfulRep _root_.Risch.S2b.exists_lawfulRep
#same_binders S2bStatements.exists_lawfulRep Risch.S2b.exists_lawfulRep
end T_exists_lawfulRep

section T_isK₀LogForm_logDeriv
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.QLog
variable {K₀ : Type} [Field K₀] {k' : Type} [Field k'] [Differential k']
theorem isK₀LogForm_logDeriv (ι : K₀ →+* k') (c₀ : K₀) (x : k') (hx : x ≠ 0) :
    IsK₀LogForm ι (ι c₀ * (x′ / x)) :=
  by
  first | (apply _root_.Risch.S2b.isK₀LogForm_logDeriv <;> assumption) | exact _root_.Risch.S2b.isK₀LogForm_logDeriv
#same_type S2bStatements.isK₀LogForm_logDeriv _root_.Risch.S2b.isK₀LogForm_logDeriv
#same_binders S2bStatements.isK₀LogForm_logDeriv Risch.S2b.isK₀LogForm_logDeriv
end T_isK₀LogForm_logDeriv

section T_isK₀LogForm_deriv
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.QLog
variable {K₀ : Type} [Field K₀] {k' : Type} [Field k'] [Differential k']
theorem isK₀LogForm_deriv (ι : K₀ →+* k') (c : k') : IsK₀LogForm ι c′ :=
  by
  first | (apply _root_.Risch.S2b.isK₀LogForm_deriv <;> assumption) | exact _root_.Risch.S2b.isK₀LogForm_deriv
#same_type S2bStatements.isK₀LogForm_deriv _root_.Risch.S2b.isK₀LogForm_deriv
#same_binders S2bStatements.isK₀LogForm_deriv Risch.S2b.isK₀LogForm_deriv
end T_isK₀LogForm_deriv

/-! Stage S2b-S: `ptDyn` and `runE` are computable (markers removed, 2026-12-08). -/

section Exec
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential
universe v
variable {k : ℕ}
open Risch.Roots
/-- `ptDyn` is computable. -/
def ptDyn_exec : PtProp := Risch.S2b.ptDyn
/-- `runE` is computable. -/
def runE_exec (B : TowerBuilderFQ k) (rep : FQRep) (kummer : Bool) :
    (e₀ : ExprK (FQ k)) → ResultE rep e₀ :=
  Risch.S2b.runE B rep kummer
end Exec

end S2bStatements
