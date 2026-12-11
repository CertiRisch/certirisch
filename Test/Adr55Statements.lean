import Risch.TB.Free
import Risch.TB.Guard
import Risch.TB.Run1
import Risch.TB.Sound3
import Risch.TB.Spec2b
import Risch.TB.Ledger
import Risch.TB.Absorbed
import Risch.TB.Fuel
import Risch.TB.L17
import Risch.TB.S6Undef
import Risch.TB.S6Root
import Risch.TB.S8
import Risch.TB.NL.TowerSF
import Risch.TB.Instance
import Risch.TB.RebaseLawful
import Risch.TB.NL.IndepExt
import Risch.TB.NL.NoWit
import Risch.TB.NL.FreeL
import Risch.TB.NL.IndepConv

/-!
# ADR 0055's signed-off statements and definitions (stages 1, 2a and 2b), machine-checked against the repository

ADR 0055 (the tower builder; signed off by the lead 2026-11-25 as draft v5, `0055-draft/signed/Draft.lean`,
with the stage-1 amendments the lead signed off 2026-11-25/26: the ledger over `K₀` (`DescentC.ledger₀`),
`expVecs`' coprimality, the shift witness check (`DescentC.shifts₀`, `shiftsOK`), the per-entry flag on
log entries (`absOK`, `absEven`, `oddLone`, `exactOK`, the builder's `setFlags`; TB-D7 per flag) and
TB-S11 restated over `Lg (b²)`).

**Theorems (stage 1, built and checked here).** Each copy is the signed-off draft's text (TB-S11
`ledgerFree_values`: the restated text, confirmed by the lead 2026-11-26), proved by the
repository's theorem of the same name, with `#same_type` (the types equal, universe parameters identified) and
`#same_binders` (binder count, kinds and names): TB-S0a `liftFn_hom` (with `liftPair_resp`), TB-S0b
`LvlK.mapF_hom`, `npowBGo_eq`, `npowB_eq`, `zpowB_eq`, TB-S1 `repOfC_sound`, TB-S2a `walk_specialize`,
TB-S2 `repOfC_specialize`, TB-S3 `integrateC_sound`, TB-S4 `integrateC_viaP`, TB-S5 `buildC_checked`,
TB-S10a `logIndepFQ_sound`, TB-S10 `ledgerFreeB_sound`, TB-S11 `ledgerFree_values`, and the guard
`cS_div`, `cS_real`, `exists_algIndep_reals`, `exists_realK`, `x_in_class`, `builder_builds_x`.

**Theorems (stage 2a, built and checked here, the same way).** TB-S7 `absorbed_nonvacuous` (moved to
stage 2 by the lead, 2026-11-27), TB-S12b `charged_le` and TB-S12c `reached_charged_kinds` in the
draft's text; TB-S12a `loopStep_fresh` and TB-S12 `fuelOf_sufficient` in their restated text (the
lead, 2026-11-27, option 2: TB-S12a without `sfIn`, TB-S12 for every `sfIn` input under the
`"repeat"` refusal), taken from the repository; and the new pin `buildFQ_ne_internal`, TB-S6's
`internal` clause (the builder never answers `internal`, on every input), taken from the repository.

**Theorems (stage 2b-ii-a, built and checked here, the same way).** The new pin `buildFQ_undefined`,
TB-S6's `undefined` clause (an `undefined` refusal means the input is defined at no real point), taken
from the repository.

**Theorems (stage 2b-ii-a′, built and checked here, the same way).** TB-S6 `buildFQ_refused_meaning`
in the draft's text (refusals mean what they say: with its `rootOverLog` clause, stage 2b-ii-a′'s; the
lead, 2026-11-29), and TB-S8a `sfIn_towerSF` in the draft's text (on `sfIn` inputs the tower is
symbol-free; moved to stage 2b by the lead, 2026-11-28, pinned as a theorem by the lead, 2026-11-29).

**Theorems (stage 2b-ii-b, built and checked here, the same way).** TB-S8 `buildFQ_complete` in the
draft's text (in class the builder returns a certificate; the after-witness specialization, the
lead, 2026-11-29). No stage-2 statement remains a stated proposition.

**Theorems (amendment S′, built here with its proof deferred).** The new pin `exists_decPt`, ADR
0051's C-S9c (every entry with nonzero entries and checked representatives is decided at some
enumerated point), over which `searchPt`'s second stage takes `Nat.find` (the lead, 2026-12-01, form
(a)). Its proof is ADR 0051's stage S2b-P; amendment S′ lands on `main` only with it.

**Theorems (ADR 0063 step 4.2, built and checked here, the same way).** S4-S7 `noWitB_spec`, S4-S1a
`noWitRun_of_noLedgerRun` and S4-S1b `ledgerIndep_of_noLedgerRun` in the signed-off text
(`0063-draft/Step4Draft.lean`, signed off 2026-12-11), taken from the repository. The definitions
S4-D1 `IndepRun`, S4-D1h `LedgerIndep` (with `usedSyms`), S4-D2 `NoWitRun`, S4-D2c `noWitGo`/`noWitB`
and S4-D4 `InTransClassI`, and `LedgerE.idx` (moved to `Check.lean`), are pinned below with the rest.

**Theorems (ADR 0063 step 4.3, the same way).** S4-S2 (TB-S8 `buildFQ_complete` and the field
`TowerBuilderFQ.complete`, with the third disjunct `NoWitRun ∧ LedgerIndep`), S4-S2b (TB-S12
`fuelOf_sufficient` on `sfIn ∨ NoWitRun`), S4-S5 `ledgerFree_of_indep` and S4-S0 `ledgerIndep_iff`
(restated under `NoWitRun`, D2(b)), in the signed-off text. `buildCT` (TB-D5) takes pass 2's
certificate only when it carries no witness generator (D1(a)).

**The interface instance (TB-S9, completing ADR 0055).** `towerBuilderFQ` in the draft's text,
pinned to the repository's by `rfl` (built from TB-S5, TB-S6, TB-S8 and TB-S10; the lead,
2026-11-29). Its structure `TowerBuilderFQ` is pinned below.

**Definitions (TB-D1–D8, the checker, the builder, the interface).** Every definition, structure and
inductive of `Risch/TB/Check.lean`, `Builder.lean`, `Point.lean` (amendment S′'s point layer, split
from `Interface.lean` and merged ahead of C-S9c, the lead 2026-12-03) and `Interface.lean` is copied (`<name>_C`, the
body referring to the repository's names, so each copy pins one body) and pinned: a definition by
`@copy = @orig` (`rfl`, or pointwise through the original's equation lemma when it is recursive;
`bpass` by induction for its `go`), a structure or inductive by `#same_inductive` (parameters,
indices, constructors' names, binder kinds and types), a structure's field defaults by `rfl`. The
copies are the repository's bodies, which the stage-1 amendments and stage 2a's (the positivity
witness: `DescentC.posW`, `flatP`, `posAtom`, `posWitOK`, `posOK` and `repOfC`'s check; the
`"repeat"` refusal in `loopStep`; the fallback `pickC` in `buildCT`; the lead, 2026-11-27) and stage
2b's (TB-D5: the re-basing fallback in `bstep`; the witness rule in `logConstAnn`, alternative (4),
extended; option (A′) in `buildCT`, an `undefined` after a witness generator answers `outOfScope`;
the lead, 2026-11-28) changed
from the draft's (ADR 0055, "Stage 1 build" and stage 2): this file is what the trust-base sign-off approves. If a repository statement or
definition drifts from its pinned text, this file stops compiling. Docstrings are not compared.
Negative controls: `scripts/test_adr55_statements.py`. Generated by
`notes/decisions/0055-draft/build1/stmt/gen_stmt.py`.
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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.dupNamespace false

/-! ## Theorems (stage 1) and stage 2's stated propositions, from the signed-off draft -/

namespace Adr55Check.T
open Risch.TB
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

namespace FQL
open Risch.TB.FQL
variable {k : ℕ}

-- liftPair_resp: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem liftPair_resp (j : ℕ) (x y : FQpair k) (h : (FQpair.setoid k).r x y) :
    (FQpair.setoid (k + j)).r (liftPair j x) (liftPair j y) := by
  first | (apply _root_.Risch.TB.FQL.liftPair_resp <;> assumption) | exact _root_.Risch.TB.FQL.liftPair_resp | (apply @_root_.Risch.TB.FQL.liftPair_resp <;> assumption)
#same_type Adr55Check.T.FQL.liftPair_resp _root_.Risch.TB.FQL.liftPair_resp
#same_binders Adr55Check.T.FQL.liftPair_resp _root_.Risch.TB.FQL.liftPair_resp

-- liftFn_hom: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem liftFn_hom (j : ℕ) :
    liftFn (k := k) j 1 = 1 ∧ (∀ x y, liftFn (k := k) j (x * y) = liftFn j x * liftFn j y) ∧
      liftFn (k := k) j 0 = 0 ∧ (∀ x y, liftFn (k := k) j (x + y) = liftFn j x + liftFn j y) := by
  first | (apply _root_.Risch.TB.FQL.liftFn_hom <;> assumption) | exact _root_.Risch.TB.FQL.liftFn_hom | (apply @_root_.Risch.TB.FQL.liftFn_hom <;> assumption)
#same_type Adr55Check.T.FQL.liftFn_hom _root_.Risch.TB.FQL.liftFn_hom
#same_binders Adr55Check.T.FQL.liftFn_hom _root_.Risch.TB.FQL.liftFn_hom

end FQL
section Map

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K']

-- LvlK.mapF_hom: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem LvlK.mapF_hom (φ : K →+* K') (n : ℕ) :
    ∃ ψ : LvlK K n →+* LvlK K' n, ⇑ψ = LvlK.mapF φ n ∧ ψ (LvlK.x n) = LvlK.x n ∧
      ∀ c, ψ (LvlK.cst n c) = LvlK.cst n (φ c) := by
  first | (apply _root_.Risch.TB.LvlK.mapF_hom <;> assumption) | exact _root_.Risch.TB.LvlK.mapF_hom | (apply @_root_.Risch.TB.LvlK.mapF_hom <;> assumption)
#same_type Adr55Check.T.LvlK.mapF_hom _root_.Risch.TB.LvlK.mapF_hom
#same_binders Adr55Check.T.LvlK.mapF_hom _root_.Risch.TB.LvlK.mapF_hom

end Map
section PowB

-- npowBGo_eq: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem npowBGo_eq {M : Type*} [Monoid M] :
    ∀ (f : ℕ) (acc base : M) (n : ℕ), n < 2 ^ f → npowBGo f acc base n = acc * base ^ n := by
  first | (apply _root_.Risch.TB.npowBGo_eq <;> assumption) | exact _root_.Risch.TB.npowBGo_eq | (apply @_root_.Risch.TB.npowBGo_eq <;> assumption)
#same_type Adr55Check.T.npowBGo_eq _root_.Risch.TB.npowBGo_eq
#same_binders Adr55Check.T.npowBGo_eq _root_.Risch.TB.npowBGo_eq

-- npowB_eq: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem npowB_eq {M : Type*} [Monoid M] (b : M) (n : ℕ) : npowB b n = b ^ n := by
  first | (apply _root_.Risch.TB.npowB_eq <;> assumption) | exact _root_.Risch.TB.npowB_eq | (apply @_root_.Risch.TB.npowB_eq <;> assumption)
#same_type Adr55Check.T.npowB_eq _root_.Risch.TB.npowB_eq
#same_binders Adr55Check.T.npowB_eq _root_.Risch.TB.npowB_eq

-- zpowB_eq: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem zpowB_eq {G : Type*} [DivisionRing G] (b : G) (z : ℤ) : zpowB b z = b ^ z := by
  first | (apply _root_.Risch.TB.zpowB_eq <;> assumption) | exact _root_.Risch.TB.zpowB_eq | (apply @_root_.Risch.TB.zpowB_eq <;> assumption)
#same_type Adr55Check.T.zpowB_eq _root_.Risch.TB.zpowB_eq
#same_binders Adr55Check.T.zpowB_eq _root_.Risch.TB.zpowB_eq

end PowB
section Ledger

variable {K : Type} [Field K] [DecidableEq K]

end Ledger
section LWEval

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

end LWEval
section Checker

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

end Checker
section MapE
variable {K₀ K : Type} [Field K₀] [Field K]
end MapE
section Builder

open CompPoly CPolynomial

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

end Builder
section Run

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

end Run
section Meaning

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

end Meaning
section Class

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

end Class
namespace FQOps
open Risch.TB.FQOps
open Risch.FF

end FQOps
section Statements

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

-- repOfC_sound: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)
    (hW : c.hasW = false) {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :
    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
      ∀ κ : K₀ →+* C, (∀ c₀, κ' (ι c₀) = κ c₀) → CertInA ι σ c o κ (σ.map κ') S →
      LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧
        φ o.top = e.eval ((algebraMap C L).comp κ') S X := by
  first | (apply _root_.Risch.TB.repOfC_sound <;> assumption) | exact _root_.Risch.TB.repOfC_sound | (apply @_root_.Risch.TB.repOfC_sound <;> assumption)
#same_type Adr55Check.T.repOfC_sound _root_.Risch.TB.repOfC_sound
#same_binders Adr55Check.T.repOfC_sound _root_.Risch.TB.repOfC_sound

-- repOfC_sound_κ: TB-S1′ (ADR 0063 E3, option (i), signed off 2026-12-11: TB-S1 with the certificate read through κ′)
theorem repOfC_sound_κ (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)
    (hW : c.hasW = false) {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :
    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
      CertInAκ σ c o κ' S →
      LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧
        φ o.top = e.eval ((algebraMap C L).comp κ') S X := by
  first | (apply _root_.Risch.TB.repOfC_sound_κ <;> assumption) | exact _root_.Risch.TB.repOfC_sound_κ | (apply @_root_.Risch.TB.repOfC_sound_κ <;> assumption)
#same_type Adr55Check.T.repOfC_sound_κ _root_.Risch.TB.repOfC_sound_κ
#same_binders Adr55Check.T.repOfC_sound_κ _root_.Risch.TB.repOfC_sound_κ

-- walk_specialize: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem walk_specialize (ι : K₀ → K) (J : ℕ) (σ : List K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o) (hW : c.hasW = false)
    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    ∃ (R : Subring (LvlK K o.n)) (ψ' : R →+* L),
      (∀ a (ha : a ∈ R), ∃ hD : o.T.D a ∈ R, ψ' ⟨_, hD⟩ = (ψ' ⟨a, ha⟩)′) ∧
      ∀ p v, (p, v) ∈ o.vals → ∃ hv : v ∈ R,
        ψ' ⟨v, hv⟩ = (e₀.subterms.getD p .x).eval ((algebraMap C L).comp κ) S X := by
  first | (apply _root_.Risch.TB.walk_specialize <;> assumption) | exact _root_.Risch.TB.walk_specialize | (apply @_root_.Risch.TB.walk_specialize <;> assumption)
#same_type Adr55Check.T.walk_specialize _root_.Risch.TB.walk_specialize
#same_binders Adr55Check.T.walk_specialize _root_.Risch.TB.walk_specialize

-- repOfC_specialize: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem repOfC_specialize (ι : K₀ → K) (ιh : K₀ →+* K) (hι : ⇑ιh = ι) (J : ℕ) (σ : List K)
    (e₀ : ExprK K₀) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o)
    (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
    (hW : c.hasW = false)
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    IsRegularTowerK T₀ ∧ ∃ ρ : LvlK K₀ o.n →+* L, (∀ a, ρ (T₀.D a) = (ρ a)′) ∧
      ρ (LvlK.x o.n) = X ∧ (∀ c, ρ (LvlK.cst o.n c) = algebraMap C L (κ c)) ∧
      ρ top₀ = e₀.eval ((algebraMap C L).comp κ) S X := by
  first | (apply _root_.Risch.TB.repOfC_specialize <;> assumption) | exact _root_.Risch.TB.repOfC_specialize | (apply @_root_.Risch.TB.repOfC_specialize <;> assumption)
#same_type Adr55Check.T.repOfC_specialize _root_.Risch.TB.repOfC_specialize
#same_binders Adr55Check.T.repOfC_specialize _root_.Risch.TB.repOfC_specialize

-- integrateC_sound: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem integrateC_sound (R : RunC K₀ K) (ιh : K₀ →+* K) (hι : ⇑ιh = R.cf.ι) (e₀ : ExprK K₀)
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) (hyp : (integrateC R e₀).Hyp κ S) :
    (integrateC R e₀).Holds κ S X := by
  first | (apply _root_.Risch.TB.integrateC_sound <;> assumption) | exact _root_.Risch.TB.integrateC_sound | (apply @_root_.Risch.TB.integrateC_sound <;> assumption)
#same_type Adr55Check.T.integrateC_sound _root_.Risch.TB.integrateC_sound
#same_binders Adr55Check.T.integrateC_sound _root_.Risch.TB.integrateC_sound

-- integrateC_viaP: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem integrateC_viaP (R : RunC K₀ K) (e₀ : ExprK K₀) (c : RepCertK) (o : RepOutK K₀)
    (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true) (r : RischResultK o.T o.top)
    (hP : integrateP buildS e₀ = .ran c o h hL r) :
    integrateC R e₀ = .viaP (.ran c o h hL r) := by
  first | (apply _root_.Risch.TB.integrateC_viaP <;> assumption) | exact _root_.Risch.TB.integrateC_viaP | (apply @_root_.Risch.TB.integrateC_viaP <;> assumption)
#same_type Adr55Check.T.integrateC_viaP _root_.Risch.TB.integrateC_viaP
#same_binders Adr55Check.T.integrateC_viaP _root_.Risch.TB.integrateC_viaP

-- buildC_checked: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem buildC_checked (cf : BCfg K₀ K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (h : buildC cf e₀ = .ok c) : ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o := by
  first | (apply _root_.Risch.TB.buildC_checked <;> assumption) | exact _root_.Risch.TB.buildC_checked | (apply @_root_.Risch.TB.buildC_checked <;> assumption)
#same_type Adr55Check.T.buildC_checked _root_.Risch.TB.buildC_checked
#same_binders Adr55Check.T.buildC_checked _root_.Risch.TB.buildC_checked

-- buildFQ_refused_meaning: TB-S6 (stage 2b-ii-a′; ADR 0063 S4-S3, amended: the meaning takes the run's configuration, signed off 2026-12-11): text of ADR 0063's step-4 draft (0063-draft/Step4Draft.lean, with S4-D6 amending `RefuseC.Meaning` in place)
theorem buildFQ_refused_meaning (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)
    (h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why := by
  first | (apply _root_.Risch.TB.buildFQ_refused_meaning <;> assumption) | exact _root_.Risch.TB.buildFQ_refused_meaning | (apply @_root_.Risch.TB.buildFQ_refused_meaning <;> assumption)
#same_type Adr55Check.T.buildFQ_refused_meaning _root_.Risch.TB.buildFQ_refused_meaning
#same_binders Adr55Check.T.buildFQ_refused_meaning _root_.Risch.TB.buildFQ_refused_meaning

-- buildFQ_ne_internal: TB-S6's internal clause (stage 2a, L1 + L7 and L6; new pin, for the trust-base sign-off)
theorem buildFQ_ne_internal (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (m : String) :
    buildFQ rep k e₀ ≠ .error (.internal m) := by
  first | (apply _root_.Risch.TB.buildFQ_ne_internal <;> assumption) | exact _root_.Risch.TB.buildFQ_ne_internal | (apply @_root_.Risch.TB.buildFQ_ne_internal <;> assumption)
#same_type Adr55Check.T.buildFQ_ne_internal _root_.Risch.TB.buildFQ_ne_internal
#same_binders Adr55Check.T.buildFQ_ne_internal _root_.Risch.TB.buildFQ_ne_internal

-- exists_decPt: C-S9c (amendment S′; ADR 0051 v3.3, R-2; its proof is ADR 0051's S2b-P; new pin, for
-- the trust-base sign-off): `searchPt`'s second stage is `Nat.find` over it
theorem exists_decPt (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (FQOps.rep? rep b).isSome) :
    ∃ n, FQOps.decEntry rep (FQOps.ptEnum n) bs κ = true := by
  first | (apply _root_.Risch.TB.FQOps.exists_decPt <;> assumption) | exact _root_.Risch.TB.FQOps.exists_decPt rep bs κ h
#same_type Adr55Check.T.exists_decPt _root_.Risch.TB.FQOps.exists_decPt
#same_binders Adr55Check.T.exists_decPt _root_.Risch.TB.FQOps.exists_decPt

-- buildFQ_undefined: TB-S6's undefined clause (stage 2b-i/2b-ii-a; new pin, for the trust-base sign-off)
theorem buildFQ_undefined (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : buildFQ rep k e₀ = .error .undefined) : ¬ ValidC e₀ := by
  first | (apply _root_.Risch.TB.buildFQ_undefined <;> assumption) | exact _root_.Risch.TB.buildFQ_undefined | (apply @_root_.Risch.TB.buildFQ_undefined <;> assumption)
#same_type Adr55Check.T.buildFQ_undefined _root_.Risch.TB.buildFQ_undefined
#same_binders Adr55Check.T.buildFQ_undefined _root_.Risch.TB.buildFQ_undefined

open Risch.Analytic in
-- absorbed_nonvacuous: TB-S7 (stage 2a): text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem absorbed_nonvacuous (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hW : c.hasW = false)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀)) :
    LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ (cS r) ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ (cS r) s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s (cS r) := by
  first | (apply _root_.Risch.TB.absorbed_nonvacuous <;> assumption) | exact _root_.Risch.TB.absorbed_nonvacuous | (apply @_root_.Risch.TB.absorbed_nonvacuous <;> assumption)
#same_type Adr55Check.T.absorbed_nonvacuous _root_.Risch.TB.absorbed_nonvacuous
#same_binders Adr55Check.T.absorbed_nonvacuous _root_.Risch.TB.absorbed_nonvacuous

open Risch.Analytic in
-- buildFQ_complete: TB-S8 (stage 2b-ii-b) as widened by ADR 0063 S2-S1 (the lead, 2026-12-10, (A′)): sfIn or NoLedgerRun; and by ADR 0063 S4-S2 (signed off 2026-12-11): or NoWitRun with LedgerIndep
theorem buildFQ_complete (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨
      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :
    ∃ c, buildFQ rep k e₀ = .ok c := by
  first | (apply _root_.Risch.TB.buildFQ_complete <;> assumption) | exact _root_.Risch.TB.buildFQ_complete | (apply @_root_.Risch.TB.buildFQ_complete <;> assumption)
#same_type Adr55Check.T.buildFQ_complete _root_.Risch.TB.buildFQ_complete
#same_binders Adr55Check.T.buildFQ_complete _root_.Risch.TB.buildFQ_complete

-- sfIn_towerSF: TB-S8a (stage 2b) as widened by ADR 0063 S2-S2 (the lead, 2026-12-10, (A′)): sfIn or NoLedgerRun
theorem sfIn_towerSF (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) :
    ∀ j : Fin o.n, ∃ w₀ : LvlK (FQ k) o.n, LvlK.mapF (cfFQ rep k (nEL e₀)).ι o.n w₀ = o.T.w j := by
  first | (apply _root_.Risch.TB.sfIn_towerSF <;> assumption) | exact _root_.Risch.TB.sfIn_towerSF | (apply @_root_.Risch.TB.sfIn_towerSF <;> assumption)
#same_type Adr55Check.T.sfIn_towerSF _root_.Risch.TB.sfIn_towerSF
#same_binders Adr55Check.T.sfIn_towerSF _root_.Risch.TB.sfIn_towerSF

-- loopStep_fresh: TB-S12a (stage 2a) as restated (the lead, 2026-11-27, option 2: without sfIn)
theorem loopStep_fresh (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (rn rn' : BRun (FQ (k + nEL e₀))) (tw tw' : Bool) (b : BSt (FQ k) (FQ (k + nEL e₀)))
    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn)
    (hstep : loopStep (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms
      rn tw = .inr (rn', tw', b)) :
    ∃ new, new ≠ [] ∧
      ((rn'.charged = rn.charged ++ new ∧ ∀ kp ∈ new, kp.1 = 1) ∨
        (rn'.charged = rn.charged.filter (·.1 ≠ 1) ++ new ∧ ∀ kp ∈ new, kp.1 ≠ 1)) ∧
      rn'.charged.Nodup := by
  first | (apply _root_.Risch.TB.loopStep_fresh <;> assumption) | exact _root_.Risch.TB.loopStep_fresh | (apply @_root_.Risch.TB.loopStep_fresh <;> assumption)
#same_type Adr55Check.T.loopStep_fresh _root_.Risch.TB.loopStep_fresh
#same_binders Adr55Check.T.loopStep_fresh _root_.Risch.TB.loopStep_fresh

-- charged_le: TB-S12b (stage 2a): text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem charged_le (e₀ : ExprK K₀) (rn : BRun K)
    (hc : ∀ kp ∈ rn.charged, kp.2 < e₀.subterms.length ∧
      (kp.1 = 2 → ∃ c, e₀.subterms.getD kp.2 .x = .log c) ∧
      (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c))
    (hnd : rn.charged.Nodup) : rn.charged.length ≤ 2 * nEL e₀ := by
  first | (apply _root_.Risch.TB.charged_le <;> assumption) | exact _root_.Risch.TB.charged_le | (apply @_root_.Risch.TB.charged_le <;> assumption)
#same_type Adr55Check.T.charged_le _root_.Risch.TB.charged_le
#same_binders Adr55Check.T.charged_le _root_.Risch.TB.charged_le

-- reached_charged_kinds: TB-S12c (stage 2a): text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem reached_charged_kinds (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (rn : BRun (FQ (k + nEL e₀)))
    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn) :
    ∀ kp ∈ rn.charged, kp.2 < e₀.subterms.length ∧
      (kp.1 = 2 → ∃ c, e₀.subterms.getD kp.2 .x = .log c) ∧
      (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c) := by
  first | (apply _root_.Risch.TB.reached_charged_kinds <;> assumption) | exact _root_.Risch.TB.reached_charged_kinds | (apply @_root_.Risch.TB.reached_charged_kinds <;> assumption)
#same_type Adr55Check.T.reached_charged_kinds _root_.Risch.TB.reached_charged_kinds
#same_binders Adr55Check.T.reached_charged_kinds _root_.Risch.TB.reached_charged_kinds

open Risch.Analytic in
-- fuelOf_sufficient: TB-S12 (stage 2a) as restated (the lead, 2026-11-27, option 2), widened by ADR 0063 S2-S3 (the lead, 2026-12-10, (A′)) and S4-S2b (signed off 2026-12-11): sfIn or NoWitRun
theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoWitRun (cfFQ rep k (nEL e₀)) e₀) :
    buildFQ rep k e₀ ≠ .error (.outOfScope "fuel") := by
  first | (apply _root_.Risch.TB.fuelOf_sufficient <;> assumption) | exact _root_.Risch.TB.fuelOf_sufficient | (apply @_root_.Risch.TB.fuelOf_sufficient <;> assumption)
#same_type Adr55Check.T.fuelOf_sufficient _root_.Risch.TB.fuelOf_sufficient
#same_binders Adr55Check.T.fuelOf_sufficient _root_.Risch.TB.fuelOf_sufficient

-- noLedgerRun_noSymRun: ADR 0063 S2-S5a (v2; signed off 2026-12-10, (A′))
theorem noLedgerRun_noSymRun (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : NoSymRun (cfFQ rep k (nEL e₀)) e₀ := by
  first | (apply _root_.Risch.TB.noLedgerRun_noSymRun <;> assumption) | exact _root_.Risch.TB.noLedgerRun_noSymRun | (apply @_root_.Risch.TB.noLedgerRun_noSymRun <;> assumption)
#same_type Adr55Check.T.noLedgerRun_noSymRun _root_.Risch.TB.noLedgerRun_noSymRun
#same_binders Adr55Check.T.noLedgerRun_noSymRun _root_.Risch.TB.noLedgerRun_noSymRun

-- noLedgerB_spec: ADR 0063 S2-S5b (v2; signed off 2026-12-10, (A′))
theorem noLedgerB_spec (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true) : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ := by
  first | (apply _root_.Risch.TB.noLedgerB_spec <;> assumption) | exact _root_.Risch.TB.noLedgerB_spec | (apply @_root_.Risch.TB.noLedgerB_spec <;> assumption)
#same_type Adr55Check.T.noLedgerB_spec _root_.Risch.TB.noLedgerB_spec
#same_binders Adr55Check.T.noLedgerB_spec _root_.Risch.TB.noLedgerB_spec

-- noWitB_spec: ADR 0063 S4-S7 (signed off 2026-12-11)
theorem noWitB_spec {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : noWitB cf e₀ = true) : NoWitRun cf e₀ := by
  first | (apply _root_.Risch.TB.noWitB_spec <;> assumption) | exact _root_.Risch.TB.noWitB_spec | (apply @_root_.Risch.TB.noWitB_spec <;> assumption)
#same_type Adr55Check.T.noWitB_spec _root_.Risch.TB.noWitB_spec
#same_binders Adr55Check.T.noWitB_spec _root_.Risch.TB.noWitB_spec

-- noWitRun_of_noLedgerRun: ADR 0063 S4-S1a (signed off 2026-12-11)
theorem noWitRun_of_noLedgerRun {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) : NoWitRun cf e₀ := by
  first | (apply _root_.Risch.TB.noWitRun_of_noLedgerRun <;> assumption) | exact _root_.Risch.TB.noWitRun_of_noLedgerRun | (apply @_root_.Risch.TB.noWitRun_of_noLedgerRun <;> assumption)
#same_type Adr55Check.T.noWitRun_of_noLedgerRun _root_.Risch.TB.noWitRun_of_noLedgerRun
#same_binders Adr55Check.T.noWitRun_of_noLedgerRun _root_.Risch.TB.noWitRun_of_noLedgerRun

-- ledgerIndep_of_noLedgerRun: ADR 0063 S4-S1b (signed off 2026-12-11; non-vacuity, decision 4)
theorem ledgerIndep_of_noLedgerRun {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) (κ : K₀ →+* ℂ) (r : ℝ) :
    LedgerIndep cf e₀ κ r := by
  first | (apply _root_.Risch.TB.ledgerIndep_of_noLedgerRun <;> assumption) | exact _root_.Risch.TB.ledgerIndep_of_noLedgerRun | (apply @_root_.Risch.TB.ledgerIndep_of_noLedgerRun <;> assumption)
#same_type Adr55Check.T.ledgerIndep_of_noLedgerRun _root_.Risch.TB.ledgerIndep_of_noLedgerRun
#same_binders Adr55Check.T.ledgerIndep_of_noLedgerRun _root_.Risch.TB.ledgerIndep_of_noLedgerRun

open Risch.Analytic in
-- ledgerFree_of_indep: ADR 0063 S4-S5 (signed off 2026-12-11)
theorem ledgerFree_of_indep (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger := by
  first | (apply _root_.Risch.TB.ledgerFree_of_indep <;> assumption) | exact _root_.Risch.TB.ledgerFree_of_indep | (apply @_root_.Risch.TB.ledgerFree_of_indep <;> assumption)
#same_type Adr55Check.T.ledgerFree_of_indep _root_.Risch.TB.ledgerFree_of_indep
#same_binders Adr55Check.T.ledgerFree_of_indep _root_.Risch.TB.ledgerFree_of_indep

-- ledgerIndep_iff: ADR 0063 S4-S0 (signed off 2026-12-11; restated under NoWitRun, D2(b), the lead 2026-12-11)
theorem ledgerIndep_iff (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ)
    (r : ℝ) (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) :
    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r ↔ IndepRun (cfFQ rep k (nEL e₀)) e₀ κ r := by
  first | (apply _root_.Risch.TB.ledgerIndep_iff <;> assumption) | exact _root_.Risch.TB.ledgerIndep_iff | (apply @_root_.Risch.TB.ledgerIndep_iff <;> assumption)
#same_type Adr55Check.T.ledgerIndep_iff _root_.Risch.TB.ledgerIndep_iff
#same_binders Adr55Check.T.ledgerIndep_iff _root_.Risch.TB.ledgerIndep_iff

-- logIndepFQ_sound: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem logIndepFQ_sound (rep : FQRep) (k J : ℕ) (bs : List (FQ (k + J))) (κ : FQ (k + J))
    (h : (FQOps.opsFQ rep k J).logIndep bs κ = true) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 → m = 0 := by
  first | (apply _root_.Risch.TB.logIndepFQ_sound <;> assumption) | exact _root_.Risch.TB.logIndepFQ_sound | (apply @_root_.Risch.TB.logIndepFQ_sound <;> assumption)
#same_type Adr55Check.T.logIndepFQ_sound _root_.Risch.TB.logIndepFQ_sound
#same_binders Adr55Check.T.logIndepFQ_sound _root_.Risch.TB.logIndepFQ_sound

-- ledgerFreeB_sound: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem ledgerFreeB_sound (rep : FQRep) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (h : ledgerFreeB (cfFQ rep k J) Lg = true) : LedgerFree (symsFQ k J) Lg := by
  first | (apply _root_.Risch.TB.ledgerFreeB_sound <;> assumption) | exact _root_.Risch.TB.ledgerFreeB_sound | (apply @_root_.Risch.TB.ledgerFreeB_sound <;> assumption)
#same_type Adr55Check.T.ledgerFreeB_sound _root_.Risch.TB.ledgerFreeB_sound
#same_binders Adr55Check.T.ledgerFreeB_sound _root_.Risch.TB.ledgerFreeB_sound

-- ledgerFree_values: TB-S11 as restated (the lead, 2026-11-26: Lg (b²) for every log entry)
theorem ledgerFree_values (ιh : K₀ →+* K) (σ : List K) (Lg : List (LedgerE K))
    (hF : LedgerFree σ Lg) {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (κ : K₀ →+* C) (S : ExpLog L) (hLD : LedgerDefined ιh Lg κ S) :
    (∀ bs₀ : List K₀, bs₀.map ιh = logBs Lg → ∀ r : Fin bs₀.length → ℚ,
      ∑ i, (r i : L) * S.Lg (algebraMap C L (κ (bs₀.get i)) ^ 2) = 0 → r = 0) ∧
    (∀ as₀ : List K₀, as₀.map ιh = expAs Lg → ∀ r : Fin as₀.length → ℚ,
      ∑ i, (r i : C) * κ (as₀.get i) = 0 → r = 0) := by
  first | (apply _root_.Risch.TB.ledgerFree_values <;> assumption) | exact _root_.Risch.TB.ledgerFree_values | (apply @_root_.Risch.TB.ledgerFree_values <;> assumption)
#same_type Adr55Check.T.ledgerFree_values _root_.Risch.TB.ledgerFree_values
#same_binders Adr55Check.T.ledgerFree_values _root_.Risch.TB.ledgerFree_values

-- towerBuilderFQ: TB-S9 (completing ADR 0055): text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
def towerBuilderFQ (k : ℕ) : TowerBuilderFQ k where
  build := fun rep => buildFQ rep k
  checked := fun rep e₀ c h => buildC_checked (cfFQ rep k (nEL e₀)) e₀ c h
  complete := fun rep e₀ κ r hκ hdef hch hsf => buildFQ_complete rep k e₀ κ r hκ hdef hch hsf
  refused_meaning := fun rep e₀ why h => buildFQ_refused_meaning rep k e₀ why h
  ledger_free := fun rep e₀ _ _ hf => ledgerFreeB_sound rep k (nEL e₀) _ hf
example : @Adr55Check.T.towerBuilderFQ = @_root_.Risch.TB.towerBuilderFQ := rfl

end Statements
section Guard

open Risch.Analytic

-- cS_div: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem cS_div (r : ℝ) (d : ℕ) (hd : 0 < d) : ∀ a ∈ (cS r).A, a / (d : M (r : ℂ)) ∈ (cS r).A := by
  first | (apply _root_.Risch.TB.cS_div <;> assumption) | exact _root_.Risch.TB.cS_div | (apply @_root_.Risch.TB.cS_div <;> assumption)
#same_type Adr55Check.T.cS_div _root_.Risch.TB.cS_div
#same_binders Adr55Check.T.cS_div _root_.Risch.TB.cS_div

-- cS_real: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem cS_real (r x : ℝ) : algebraMap ℂ (M (r : ℂ)) (x : ℂ) ∈ (cS r).A := by
  first | (apply _root_.Risch.TB.cS_real <;> assumption) | exact _root_.Risch.TB.cS_real | (apply @_root_.Risch.TB.cS_real <;> assumption)
#same_type Adr55Check.T.cS_real _root_.Risch.TB.cS_real
#same_binders Adr55Check.T.cS_real _root_.Risch.TB.cS_real

-- exists_algIndep_reals: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem exists_algIndep_reals (n : ℕ) : ∃ γ : Fin n → ℝ, AlgebraicIndependent ℚ γ := by
  first | (apply _root_.Risch.TB.exists_algIndep_reals <;> assumption) | exact _root_.Risch.TB.exists_algIndep_reals | (apply @_root_.Risch.TB.exists_algIndep_reals <;> assumption)
#same_type Adr55Check.T.exists_algIndep_reals _root_.Risch.TB.exists_algIndep_reals
#same_binders Adr55Check.T.exists_algIndep_reals _root_.Risch.TB.exists_algIndep_reals

-- exists_realK: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem exists_realK (k : ℕ) : ∃ κ : FQ k →+* ℂ, RealK κ := by
  first | (apply _root_.Risch.TB.exists_realK <;> assumption) | exact _root_.Risch.TB.exists_realK | (apply @_root_.Risch.TB.exists_realK <;> assumption)
#same_type Adr55Check.T.exists_realK _root_.Risch.TB.exists_realK
#same_binders Adr55Check.T.exists_realK _root_.Risch.TB.exists_realK

-- x_in_class: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem x_in_class (k : ℕ) (κ : FQ k →+* ℂ) (r : ℝ) :
    (ExprK.x : ExprK (FQ k)).Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) (ExprK.x : ExprK (FQ k)) ∧
    sfIn (ExprK.x : ExprK (FQ k)) = true := by
  first | (apply _root_.Risch.TB.x_in_class <;> assumption) | exact _root_.Risch.TB.x_in_class | (apply @_root_.Risch.TB.x_in_class <;> assumption)
#same_type Adr55Check.T.x_in_class _root_.Risch.TB.x_in_class
#same_binders Adr55Check.T.x_in_class _root_.Risch.TB.x_in_class

-- builder_builds_x: text of ADR 0055 signed-off draft (0055-draft/signed/Draft.lean; v5, signed off 2026-11-25)
theorem builder_builds_x (k : ℕ) (T : TowerBuilderFQ k) (rep : FQRep) :
    ∃ c, T.build rep .x = .ok c := by
  first | (apply _root_.Risch.TB.builder_builds_x <;> assumption) | exact _root_.Risch.TB.builder_builds_x | (apply @_root_.Risch.TB.builder_builds_x <;> assumption)
#same_type Adr55Check.T.builder_builds_x _root_.Risch.TB.builder_builds_x
#same_binders Adr55Check.T.builder_builds_x _root_.Risch.TB.builder_builds_x

end Guard
end Adr55Check.T

/-! ## Definitions of `Risch/TB/Check.lean`, pinned -/

/-!
# ADR 0055 (signed off 2026-11-25): lifts, powers by squaring, the ledger, witness expressions, the certificate and its checker (TB-D1–TB-D4)

Moved verbatim from the signed-off draft `notes/decisions/0055-draft/signed/Draft.lean` (lines 54–467).
-/

namespace Adr55Check.Check
open Risch.TB
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

/-! ## TB-D1: lifts -/

namespace FQL

open Risch.TB.FQL
variable {k : ℕ}

/-- The same sparse polynomial, read with more variables. -/
def liftP_C (j : ℕ) (a : PolyK k) : PolyK (k + j) := ⟨a.val, a.wf, SP.varsBelow_mono (by omega) a.bd⟩

example : @Adr55Check.Check.FQL.liftP_C = @Risch.TB.FQL.liftP := by pin_def Adr55Check.Check.FQL.liftP_C Risch.TB.FQL.liftP
def liftPair_C (j : ℕ) (x : FQpair k) : FQpair (k + j) := ⟨liftP j x.n, liftP j x.d, x.hd⟩

example : @Adr55Check.Check.FQL.liftPair_C = @Risch.TB.FQL.liftPair := by pin_def Adr55Check.Check.FQL.liftPair_C Risch.TB.FQL.liftPair
/-- **TB-D1.** The inclusion `FQ k → FQ (k + j)` (the parameters keep their indices). -/
def liftFn_C (j : ℕ) : FQ k → FQ (k + j) := Quotient.map (liftPair j) (liftPair_resp j)

example : @Adr55Check.Check.FQL.liftFn_C = @Risch.TB.FQL.liftFn := by pin_def Adr55Check.Check.FQL.liftFn_C Risch.TB.FQL.liftFn
/-- The lift on the fraction fields (proofs only). -/
noncomputable def liftFrac_C (j : ℕ) :
    FractionRing (MvPolynomial (Fin (k + 1)) ℤ) →+* FractionRing (MvPolynomial (Fin (k + j + 1)) ℤ) :=
  IsFractionRing.lift (liftFrac_inj (k := k) j)

example : @Adr55Check.Check.FQL.liftFrac_C = @Risch.TB.FQL.liftFrac := by pin_def Adr55Check.Check.FQL.liftFrac_C Risch.TB.FQL.liftFrac
end FQL

section Map

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K']

open CompPoly CPolynomial in
/-- Coefficient map of a computable polynomial along a function (`Σ φ(cᵢ)·Xⁱ`). -/
def polyMapF_C {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] (φ : A → B)
    (p : CPolynomial A) : CPolynomial B :=
  (List.range (p.natDegree + 1)).foldr (fun i acc => CPolynomial.C (φ (p.coeff i)) * CPolynomial.X ^ i + acc) 0

example : @Adr55Check.Check.polyMapF_C = @Risch.TB.polyMapF := by pin_def Adr55Check.Check.polyMapF_C Risch.TB.polyMapF
/-- **TB-D1.** Coefficient map of reduced fractions (numerator over denominator, in `Frac K'`). -/
def Frac.mapF_C (φ : K → K') (f : Frac K) : Frac K' :=
  Frac.ofP (polyMapF φ f.1.num) / Frac.ofP (polyMapF φ f.1.den)

example : @Adr55Check.Check.Frac.mapF_C = @Risch.TB.Frac.mapF := by pin_def Adr55Check.Check.Frac.mapF_C Risch.TB.Frac.mapF
/-- **TB-D1.** The coefficient map through the levels. -/
def LvlK.mapF_C (φ : K → K') : (n : ℕ) → LvlK K n → LvlK K' n
  | 0 => Frac.mapF φ
  | n + 1 => Frac.mapF (LvlK.mapF φ n)

example : @Adr55Check.Check.LvlK.mapF_C = @Risch.TB.LvlK.mapF := by pin_def Adr55Check.Check.LvlK.mapF_C Risch.TB.LvlK.mapF
/-- `Frac.mapF` along a ring hom, as a ring hom (proofs only). -/
noncomputable def Frac.mapRingHom_C {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (φ : A →+* B) : Frac A →+* Frac B where
  toFun := Frac.mapF φ
  map_one' := Frac.toRF_injective (by rw [Frac.toRF_mapF, Frac.toRF_one, map_one, Frac.toRF_one])
  map_mul' x y := Frac.toRF_injective (by
    rw [Frac.toRF_mapF, Frac.toRF_mul, map_mul, Frac.toRF_mul, Frac.toRF_mapF, Frac.toRF_mapF])
  map_zero' := Frac.toRF_injective (by rw [Frac.toRF_mapF, Frac.toRF_zero, map_zero, Frac.toRF_zero])
  map_add' x y := Frac.toRF_injective (by
    rw [Frac.toRF_mapF, Frac.toRF_add, map_add, Frac.toRF_add, Frac.toRF_mapF, Frac.toRF_mapF])

example : @Adr55Check.Check.Frac.mapRingHom_C = @Risch.TB.Frac.mapRingHom := by pin_def Adr55Check.Check.Frac.mapRingHom_C Risch.TB.Frac.mapRingHom
/-- **TB-D1.** The coefficient map of a tower (a step `log u` whose image is `0` cannot occur
along a ring hom, TB-S0b; it is mapped to `exp 0`, which `towEq` then rejects). -/
def TowerK.mapF_C (φ : K → K') : {n : ℕ} → TowerK K n → TowerK K' n
  | 0, .base => .base
  | _, .snoc T (.log u _) =>
    let u' := LvlK.mapF φ _ u
    if h : u' = 0 then .snoc (TowerK.mapF φ T) (.exp 0)
    else .snoc (TowerK.mapF φ T) (.log u' h)
  | _, .snoc T (.exp b) => .snoc (TowerK.mapF φ T) (.exp (LvlK.mapF φ _ b))

example : @Adr55Check.Check.TowerK.mapF_C = @Risch.TB.TowerK.mapF := by pin_def Adr55Check.Check.TowerK.mapF_C Risch.TB.TowerK.mapF
/-- The steps' kinds (`true` for exp). -/
def stepKinds_C : {n : ℕ} → TowerK K' n → List Bool
  | 0, .base => []
  | _, .snoc T (.log _ _) => stepKinds T ++ [false]
  | _, .snoc T (.exp _) => stepKinds T ++ [true]

example : @Adr55Check.Check.stepKinds_C = @Risch.TB.stepKinds := by pin_def Adr55Check.Check.stepKinds_C Risch.TB.stepKinds
/-- **TB-D4. The descent's tower test:** the same kinds of steps and the same `wⱼ` (`u′/u` for a
log step, `b′` for an exp step), i.e. the same derivation on the levels. The steps' data
themselves may differ by constants (an exp step `exp(r·t − r·σ/n)` descends to `exp(r·t)`): a
generator is realized up to a constant anyway (TB-S2). -/
def towEq_C {n : ℕ} (T₀ T : TowerK K' n) : Bool :=
  stepKinds T₀ == stepKinds T && List.ofFn T₀.w == List.ofFn T.w

example : @Adr55Check.Check.towEq_C = @Risch.TB.towEq := by pin_def Adr55Check.Check.towEq_C Risch.TB.towEq
end Map

/-! ## TB-D1b (v4, re-review H-A): powers by repeated squaring -/

section PowB

/-- **(v4, H-A)** The loop of `npowB`: `acc · baseⁿ`, squaring `base` and halving `n` (tail
recursive; the fuel is the number of binary digits). -/
def npowBGo_C {M : Type*} [Monoid M] : ℕ → M → M → ℕ → M
  | 0, acc, _, _ => acc
  | f + 1, acc, base, n =>
    if n = 0 then acc else npowBGo f (if n % 2 = 1 then acc * base else acc) (base * base) (n / 2)

example : @Adr55Check.Check.npowBGo_C = @Risch.TB.npowBGo := by pin_def Adr55Check.Check.npowBGo_C Risch.TB.npowBGo
/-- **(v4, H-A) `bⁿ` by repeated squaring**: `log₂ n + 1` steps, no deep recursion (v3's cap on the
exp constants' exponent is removed: the review's `e^{1/2} + … + e^{1/37}` needs `t^{2·3·…·37}`). -/
def npowB_C {M : Type*} [Monoid M] (b : M) (n : ℕ) : M := npowBGo (Nat.log 2 n + 1) 1 b n

example : @Adr55Check.Check.npowB_C = @Risch.TB.npowB := by pin_def Adr55Check.Check.npowB_C Risch.TB.npowB
/-- **(v4, H-A)** `bᶻ` by repeated squaring. -/
def zpowB_C {G : Type*} [DivisionRing G] (b : G) : ℤ → G
  | .ofNat n => npowB b n
  | .negSucc n => (npowB b (n + 1))⁻¹

example : @Adr55Check.Check.zpowB_C = @Risch.TB.zpowB := by pin_def Adr55Check.Check.zpowB_C Risch.TB.zpowB
end PowB

/-! ## TB-D2: the ledger of constant symbols -/

/-- **TB-D2.** One fact about a symbol `σᵢ` (`i < J`, the symbols supplied with the run). -/
inductive LedgerE_C (K : Type) where
  /-- `E(c·σᵢ) = b`, `c ≠ 0`, `b ≠ 0`: `σᵢ` stands for `Lg b / c`. -/
  | logK (i : ℕ) (c b : K) (ab : Bool)
  /-- `σᵢ = E(a)`: `σᵢ` stands for the new constant `e^a`. -/
  | expK (i : ℕ) (a : K)
  deriving DecidableEq

#same_inductive Adr55Check.Check.LedgerE_C Risch.TB.LedgerE
section Ledger

variable {K : Type} [Field K] [DecidableEq K]

/-- The exponent side `a` of an entry (`c·σᵢ` or `a`). -/
def LedgerE.a_C (σ : List K) : LedgerE K → K
  | .logK i c _ _ => c * σ.getD i 0
  | .expK _ a => a

example : @Adr55Check.Check.LedgerE.a_C = @Risch.TB.LedgerE.a := by pin_def Adr55Check.Check.LedgerE.a_C Risch.TB.LedgerE.a
/-- The value side `b` of an entry (`b` or `σᵢ`). -/
def LedgerE.b_C (σ : List K) : LedgerE K → K
  | .logK _ _ b _ => b
  | .expK i _ => σ.getD i 0

example : @Adr55Check.Check.LedgerE.b_C = @Risch.TB.LedgerE.b := by pin_def Adr55Check.Check.LedgerE.b_C Risch.TB.LedgerE.b
/-- An entry's data along a map (`ι : K₀ → K'`). -/
def LedgerE.map_C {K₀ : Type} (φ : K₀ → K) : LedgerE K₀ → LedgerE K
  | .logK i c b ab => .logK i (φ c) (φ b) ab
  | .expK i a => .expK i (φ a)

example : @Adr55Check.Check.LedgerE.map_C = @Risch.TB.LedgerE.map := by pin_def Adr55Check.Check.LedgerE.map_C Risch.TB.LedgerE.map

/-- An entry's index (moved from `MapRebase.lean` for ADR 0063 S4-D1h's `usedSyms`). -/
def LedgerE.idx_C {X : Type} : LedgerE X → ℕ
  | .logK i .. | .expK i _ => i

example : @Adr55Check.Check.LedgerE.idx_C = @Risch.TB.LedgerE.idx := by pin_def Adr55Check.Check.LedgerE.idx_C Risch.TB.LedgerE.idx
/-- (amendment, the lead 2026-11-26) A coefficient on an **absolute** log entry must be even (the
entry fixes only `b²`). -/
def absOK_C (e : LedgerE K) (z : ℤ) : Bool :=
  match e with
  | .logK _ _ _ true => z % 2 == 0
  | _ => true

example : @Adr55Check.Check.absOK_C = @Risch.TB.absOK := by pin_def Adr55Check.Check.absOK_C Risch.TB.absOK
/-- (amendment, the lead 2026-11-26) `absOK` on every coefficient. -/
def absEven_C (L : List (LedgerE K)) (m : List ℤ) : Bool :=
  (L.zip m).all fun em => absOK em.1 em.2

example : @Adr55Check.Check.absEven_C = @Risch.TB.absEven := by pin_def Adr55Check.Check.absEven_C Risch.TB.absEven
/-- Whether entry `i` is a log entry. -/
def isLogAt_C (L : List (LedgerE K)) (i : ℕ) : Bool :=
  match L[i]? with | some (.logK ..) => true | _ => false


example : @Adr55Check.Check.isLogAt_C = @Risch.TB.isLogAt := by pin_def Adr55Check.Check.isLogAt_C Risch.TB.isLogAt
/-- `Σ mᵢ aᵢ` and `Π bᵢ^{mᵢ}`: an integer combination of the ledger and its exponential. -/
def combA_C (σ : List K) (L : List (LedgerE K)) (m : List ℤ) : K :=
  (L.zip m).foldr (fun em acc => (em.2 : K) * em.1.a σ + acc) 0

example : @Adr55Check.Check.combA_C = @Risch.TB.combA := by pin_def Adr55Check.Check.combA_C Risch.TB.combA
def combB_C (σ : List K) (L : List (LedgerE K)) (m : List ℤ) : K :=
  (L.zip m).foldr (fun em acc => zpowB (em.1.b σ) em.2 * acc) 1

example : @Adr55Check.Check.combB_C = @Risch.TB.combB := by pin_def Adr55Check.Check.combB_C Risch.TB.combB
/-- Well-formed ledger: each symbol has exactly one entry, in order (entry `i` is about `σᵢ`),
`c ≠ 0`, `b ≠ 0`, and at most `J` entries. So every reading of the symbols that the meaning uses is
determined by the entries (TB-S7). -/
def ledgerOK_C (J : ℕ) (L : List (LedgerE K)) : Bool :=
  L.length ≤ J &&
    (L.zipIdx).all fun ⟨e, i⟩ => match e with
      | .logK j c b _ => j == i && c != 0 && b != 0
      | .expK j _ => j == i

example : @Adr55Check.Check.ledgerOK_C = @Risch.TB.ledgerOK := by pin_def Adr55Check.Check.ledgerOK_C Risch.TB.ledgerOK
end Ledger

/-! ## TB-D2b (v2): witness expressions -/

/-- **TB-D2b (v2).** A witness element of a level, written over `x`, the generators `tᵢ` (tower
step `i`, 0-based) and constants: level-independent data (rule 9c: a witness, evaluated by the
checker, never a problem instance). -/
inductive LW_C (K : Type) where
  | x
  | t (i : ℕ)
  | cst (c : K)
  | add (a b : LW_C K)
  | mul (a b : LW_C K)
  | inv (a : LW_C K)
  deriving DecidableEq

#same_inductive Adr55Check.Check.LW_C Risch.TB.LW
section LWEval

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The generator of tower step `i` at level `n` (`0` when `i ≥ n`). -/
def LvlK.genAt_C (n i : ℕ) : LvlK K n :=
  if h : i + 1 < n + 1 then LvlK.gens n ⟨i + 1, h⟩ else 0

example : @Adr55Check.Check.LvlK.genAt_C = @Risch.TB.LvlK.genAt := by pin_def Adr55Check.Check.LvlK.genAt_C Risch.TB.LvlK.genAt
/-- **TB-D2b (v2).** The checker's reading of a witness at level `n`. -/
def LW.eval_C (n : ℕ) : LW K → LvlK K n
  | .x => LvlK.x n
  | .t i => LvlK.genAt n i
  | .cst c => LvlK.cst n c
  | .add a b => a.eval n + b.eval n
  | .mul a b => a.eval n * b.eval n
  | .inv a => (a.eval n)⁻¹

example : @Adr55Check.Check.LW.eval_C = @Risch.TB.LW.eval := by pin_def Adr55Check.Check.LW.eval_C Risch.TB.LW.eval
/-- `vⁱ` as a witness. -/
def LW.pow_C (v : LW K) (i : ℕ) : LW K := (List.replicate i v).foldr .mul (.cst 1)

example : @Adr55Check.Check.LW.pow_C = @Risch.TB.LW.pow := by pin_def Adr55Check.Check.LW.pow_C Risch.TB.LW.pow
/-- A polynomial as a witness (`Σ f(cᵢ)·vⁱ`). -/
def LW.ofPolyWith_C {R : Type} [Zero R] (f : R → LW K) (v : LW K) (p : Poly R) : LW K :=
  (List.range (p.natDegree + 1)).foldr (fun i acc => .add (.mul (f (p.coeff i)) (v.pow i)) acc)
    (.cst 0)

example : @Adr55Check.Check.LW.ofPolyWith_C = @Risch.TB.LW.ofPolyWith := by pin_def Adr55Check.Check.LW.ofPolyWith_C Risch.TB.LW.ofPolyWith
/-- **TB-D2b (v2).** A level element as a witness (untrusted serializer: the checker evaluates it
back). -/
def LW.ofLvl_C : (n : ℕ) → LvlK K n → LW K
  | 0, v =>
    let f : Frac K := v
    .mul (LW.ofPolyWith .cst .x f.1.num) (.inv (LW.ofPolyWith .cst .x f.1.den))
  | n + 1, v =>
    let f : Frac (LvlK K n) := v
    .mul (LW.ofPolyWith (LW.ofLvl n) (.t n) f.1.num) (.inv (LW.ofPolyWith (LW.ofLvl n) (.t n) f.1.den))

example : @Adr55Check.Check.LW.ofLvl_C = @Risch.TB.LW.ofLvl := by pin_def Adr55Check.Check.LW.ofLvl_C Risch.TB.LW.ofLvl
/-- Map the constants of a witness (untrusted: `none` if a constant has no preimage). -/
def LW.mapO_C {K₀ : Type} (g : K → Option K₀) : LW K → Option (LW K₀)
  | .x => some .x
  | .t i => some (.t i)
  | .cst c => (g c).map .cst
  | .add a b => do pure (.add (← a.mapO g) (← b.mapO g))
  | .mul a b => do pure (.mul (← a.mapO g) (← b.mapO g))
  | .inv a => do pure (.inv (← a.mapO g))

example : @Adr55Check.Check.LW.mapO_C = @Risch.TB.LW.mapO := by pin_def Adr55Check.Check.LW.mapO_C Risch.TB.LW.mapO
end LWEval

/-! ## TB-D3: the certificate -/

/-- **TB-D3.** Per position. The witnesses are integers, rationals' numerators and constants of
`K'`; none is problem data (rule 9c): each is checked against values the checker computes. -/
inductive AnnC_C (K : Type) where
  | plain
  /-- A new log step `log v` (`v` the child's value, computed); the node's value is `t − h`
  (`h` a constant: the generator stands for the log shifted by `h`). -/
  | genL (h : K)
  /-- A new exp step `exp((v − q + Σ cⱼθⱼ)/d)`; the node's value is `tᵈ·Πρⱼ^{−cⱼ}·Πbᵢ^{mᵢ}`.
  Checked: `d ≥ 1`, `q − Σ cⱼhⱼ = Σ mᵢaᵢ` (the constant it drops is a ledger combination). -/
  | genE (d : ℕ) (c : List ℤ) (q : K) (m : List ℤ)
  /-- (Ledger vectors `m` may be shorter than the ledger: missing entries are `0`.)
  An exp rewrite: `v = Σ kⱼθⱼ + q` (`q` computed), `q + Σ kⱼhⱼ = Σ mᵢaᵢ`; value
  `Πρⱼ^{kⱼ}·Πbᵢ^{mᵢ}`. -/
  | rwE (k : List ℤ) (m : List ℤ)
  /-- A log rewrite: `vᴺ = (Πbᵢ^{mᵢ})·Πρⱼ^{kⱼ}`, `N ≥ 1`; value
  `Σ (kⱼ/N)θⱼ + (Σ mᵢaᵢ − Σ kⱼhⱼ)/N`. -/
  | rwL (N : ℕ) (k : List ℤ) (m : List ℤ)
  /-- **(v2, decision 2)** A witness log generator `log u` (`u` a piece of a coprime squarefree
  base of a log argument, evaluated from the witness), shifted by `h`; it takes no position. The
  position it serves is then visited as `rwL`. Checked: `u ≠ 0`; regularity at the end. -/
  | genW (u : LW K) (h : K)
  deriving DecidableEq

#same_inductive Adr55Check.Check.AnnC_C Risch.TB.AnnC
/-- **TB-D3.** The descent witness: the tower and the top value over the small field `K₀`; the
checker compares their lifts with what it computed. -/
structure DescentC_C (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  n : ℕ
  T₀ : TowerK K₀ n
  top₀ : LvlK K₀ n
  /-- (amendment, the lead 2026-11-25, decision 1) The ledger's preimages over `K₀` (a witness):
  the checker requires the ledger to be their image under `ι`, so a descent's ledger is
  symbol-free. -/
  ledger₀ : List (LedgerE K₀)
  /-- (amendment, the lead 2026-11-26) For each `genL` visit in order, its shift's witness: `(h₀,
  none)` for `ι h₀`, `(h₀, some i)` for `ι h₀ · σᵢ`. -/
  shifts₀ : List (K₀ × Option ℕ)
  /-- (stage 2, the lead 2026-11-27: the positivity witness) For each ledger entry in order, for an
  exact log entry `logK i c b false`: `(p, n, q)`, the input's subterm `p = log a`, an odd `n` and a
  rational `q > 0` with `a = q·bⁿ·Π aⱼ^{kⱼ}`, each `aⱼ` an `exp` or a `log`'s argument in the
  input (`posOK`); other entries' items are not read. -/
  posW : List (ℕ × ℤ × ℚ)

#same_inductive Adr55Check.Check.DescentC_C Risch.TB.DescentC
/-- (amendment, the lead 2026-11-26) A visit uses log entry `i` alone among the log entries with an
odd coefficient. -/
def oddLone_C {K K' : Type} [Field K] [DecidableEq K] (L : List (LedgerE K)) (vs : List (ℕ × AnnC K')) (i : ℕ) : Bool :=
  vs.any fun pa =>
    let odd (m : List ℤ) : Bool := m.getD i 0 % 2 != 0 &&
      (List.range L.length).all fun j => j == i || !(isLogAt L j) || m.getD j 0 == 0
    match pa.2 with
    | .genE _ _ _ m | .rwE _ m | .rwL _ _ m => odd m
    | _ => false

example : @Adr55Check.Check.oddLone_C = @Risch.TB.oddLone := by pin_def Adr55Check.Check.oddLone_C Risch.TB.oddLone
/-- (amendment, the lead 2026-11-26) Every **exact** log entry has an odd lone use. -/
def exactOK_C {K K' : Type} [Field K] [DecidableEq K] (L : List (LedgerE K)) (vs : List (ℕ × AnnC K')) : Bool :=
  (List.range L.length).all fun i => match L[i]? with
    | some (.logK _ _ _ false) => oddLone L vs i
    | _ => true

example : @Adr55Check.Check.exactOK_C = @Risch.TB.exactOK := by pin_def Adr55Check.Check.exactOK_C Risch.TB.exactOK
/-- **TB-D3.** The certificate over `K'` (symbols `σ`, supplied with the run), with an optional
descent to `K₀`. -/
structure RepCertC_C (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  visit : List (ℕ × AnnC K)
  ledger : List (LedgerE K)
  descent : Option (DescentC K₀)

#same_inductive Adr55Check.Check.RepCertC_C Risch.TB.RepCertC
/-! ## TB-D4: the checker -/

section Checker

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The checker's state: ADR 0018's (tower, values) and each generator's shift `hⱼ` (`0` for exp
steps). -/
structure StC_C (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  val : List (ℕ × LvlK K n)
  sh : List K

#same_inductive Adr55Check.Check.StC_C Risch.TB.StC
def StC.init_C : StC K := ⟨0, .base, [], []⟩

example : @Adr55Check.Check.StC.init_C = @Risch.TB.StC.init := by pin_def Adr55Check.Check.StC.init_C Risch.TB.StC.init
def StC.get_C (s : StC K) (p : ℕ) : Option (LvlK K s.n) := (s.val.find? (·.1 = p)).map (·.2)

example : @Adr55Check.Check.StC.get_C = @Risch.TB.StC.get := by pin_def Adr55Check.Check.StC.get_C Risch.TB.StC.get
def StC.getE_C (s : StC K) (p : ℕ) : Except String (LvlK K s.n) :=
  match s.get p with
  | some v => .ok v
  | none => .error s!"position {p} used before it is visited"

example : @Adr55Check.Check.StC.getE_C = @Risch.TB.StC.getE := by pin_def Adr55Check.Check.StC.getE_C Risch.TB.StC.getE
def StC.set_C (s : StC K) (p : ℕ) (v : LvlK K s.n) : StC K := ⟨s.n, s.T, s.val ++ [(p, v)], s.sh⟩

example : @Adr55Check.Check.StC.set_C = @Risch.TB.StC.set := by pin_def Adr55Check.Check.StC.set_C Risch.TB.StC.set
/-- Push a step; the position's value is `f t` at the new level. -/
def StC.push_C (s : StC K) (st : StepK K s.n) (p : ℕ) (h : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) : StC K :=
  ⟨s.n + 1, s.T.snoc st, (s.val.map fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, f (LvlK.t s.n))],
    s.sh ++ [h]⟩

example : @Adr55Check.Check.StC.push_C = @Risch.TB.StC.push := by pin_def Adr55Check.Check.StC.push_C Risch.TB.StC.push
/-- **(v2)** Push a witness step: no position gets a value. -/
def StC.pushW_C (s : StC K) (st : StepK K s.n) (h : K) : StC K :=
  ⟨s.n + 1, s.T.snoc st, s.val.map fun pv => (pv.1, LvlK.up pv.2), s.sh ++ [h]⟩

example : @Adr55Check.Check.StC.pushW_C = @Risch.TB.StC.pushW := by pin_def Adr55Check.Check.StC.pushW_C Risch.TB.StC.pushW
/-- `Σ kⱼ hⱼ` over the generators. -/
def StC.shK_C (s : StC K) (k : List ℤ) : K :=
  (k.zip s.sh).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0

example : @Adr55Check.Check.StC.shK_C = @Risch.TB.StC.shK := by pin_def Adr55Check.Check.StC.shK_C Risch.TB.StC.shK
/-- **TB-D4. One visit.** `σ` the symbols, `L` the ledger. -/
def visitC_C (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (s : StC K) (p : ℕ)
    (a : AnnC K) : Except String (StC K) := do
  if let .genW u h := a then
    let uv : LvlK K s.n := u.eval s.n
    if hv : uv = 0 then throw s!"position {p}: witness 0"
    else return s.pushW (.log uv hv) h
  if (s.get p).isSome then throw s!"position {p} visited twice"
  let some node := sub[p]? | throw s!"position {p} out of range"
  let ch (c : ExprK K) := s.getE (posOf sub c)
  let lenOK (k : List ℤ) (m : List ℤ) : Bool :=
    k.length == s.n && decide (m.length ≤ L.length) && absEven L m
  match node, a with
  | .x, .plain => pure (s.set p (LvlK.x s.n))
  | .cst c, .plain => pure (s.set p (LvlK.cst s.n c))
  | .add b c, .plain => do pure (s.set p ((← ch b) + (← ch c)))
  | .mul b c, .plain => do pure (s.set p ((← ch b) * (← ch c)))
  | .neg b, .plain => do pure (s.set p (- (← ch b)))
  | .inv b, .plain => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: inverse of 0"
      pure (s.set p v⁻¹)
  | .zpow b z, .plain => do
      let v ← ch b
      if z < 0 ∧ v = 0 then throw s!"position {p}: negative power of 0"
      pure (s.set p (v ^ z))
  | .log b, .genL h => do
      let v ← ch b
      if hv : v = 0 then throw s!"position {p}: log 0"
      else pure (s.push (.log v hv) p h (fun t => t - LvlK.cst (s.n + 1) h))
  | .exp b, .genE d c q m => do
      let v ← ch b
      if d = 0 then throw s!"position {p}: scale 0"
      if !lenOK c m then throw s!"position {p}: witness length"
      if q - s.shK c ≠ combA σ L m then throw s!"position {p}: dropped constant not in the ledger"
      let arg := (v - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK K s.n)
      let corr := radProdK (fun j => - vecOf c s.n j) s.T.rad * LvlK.cst s.n (combB σ L m)
      pure (s.push (.exp arg) p 0 (fun t => npowB t d * LvlK.up corr))
  | .exp b, .rwE k m => do
      let v ← ch b
      if !lenOK k m then throw s!"position {p}: witness length"
      let some q := constOfK (v - combZ (vecOf k s.n) s.T.theta)
        | throw s!"position {p}: exp identity fails"
      if q + s.shK k ≠ combA σ L m then throw s!"position {p}: exp constant not in the ledger"
      pure (s.set p (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n (combB σ L m)))
  | .log b, .rwL N k m => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: log 0"
      if N = 0 then throw s!"position {p}: N = 0"
      if !lenOK k m then throw s!"position {p}: witness length"
      if npowB v N ≠ LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad then
        throw s!"position {p}: log identity fails"
      let lam : K := (combA σ L m - s.shK k) / (N : K)
      pure (s.set p (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta + LvlK.cst s.n lam))
  | _, _ => throw s!"position {p}: the witness does not fit the node"

example : @Adr55Check.Check.visitC_C = @Risch.TB.visitC := by pin_def Adr55Check.Check.visitC_C Risch.TB.visitC
/-- (amendment, the lead 2026-11-26) Each shift is `ι h₀` or `ι h₀ · σᵢ` (`i < J`), by its witness. -/
def shiftsOK_C {K₀ : Type} (ι : K₀ → K) (J : ℕ) (σ : List K) (hs : List K) (ws : List (K₀ × Option ℕ)) :
    Bool :=
  hs.length == ws.length && (hs.zip ws).all fun hw => match hw.2.2 with
    | none => hw.1 == ι hw.2.1
    | some i => decide (i < J) && hw.1 == ι hw.2.1 * σ.getD i 0

example : @Adr55Check.Check.shiftsOK_C = @Risch.TB.shiftsOK := by pin_def Adr55Check.Check.shiftsOK_C Risch.TB.shiftsOK
/-- (stage 2, the positivity witness) An expression as a constant times atoms with integer
exponents, through `cst`, `mul`, `inv`, `zpow` and `neg`; any other node is an atom. -/
def flatP_C : ExprK K → K × List (ExprK K × ℤ)
  | .cst c => (c, [])
  | .mul a b => ((flatP a).1 * (flatP b).1, (flatP a).2 ++ (flatP b).2)
  | .inv a => ((flatP a).1⁻¹, (flatP a).2.map fun tk => (tk.1, -tk.2))
  | .zpow a k => ((flatP a).1 ^ k, (flatP a).2.map fun tk => (tk.1, tk.2 * k))
  | .neg a => (-(flatP a).1, (flatP a).2)
  | e => (1, [(e, 1)])

example : @Adr55Check.Check.flatP_C = @Risch.TB.flatP := by pin_def Adr55Check.Check.flatP_C Risch.TB.flatP
/-- (stage 2) An atom whose value lies in `P` wherever the input is defined: an `exp`, or the
argument of one of the input's `log`s. -/
def posAtom_C (sub : List (ExprK K)) : ExprK K → Bool
  | .exp _ => true
  | t => sub.contains (.log t)

example : @Adr55Check.Check.posAtom_C = @Risch.TB.posAtom := by pin_def Adr55Check.Check.posAtom_C Risch.TB.posAtom
/-- (stage 2) One positivity witness `(p, n, q)` for `b`: `sub[p] = log a`, `n` odd, `q > 0`, every
atom of `a` a `posAtom`, and `a`'s constant `= q·bⁿ`. -/
def posWitOK_C (sub : List (ExprK K)) (b : K) (w : ℕ × ℤ × ℚ) : Bool :=
  match sub[w.1]? with
  | some (.log a) => w.2.1 % 2 == 1 && decide (0 < w.2.2) &&
      (flatP a).2.all (fun tk => posAtom sub tk.1) && (flatP a).1 == (w.2.2 : K) * b ^ w.2.1
  | _ => false

example : @Adr55Check.Check.posWitOK_C = @Risch.TB.posWitOK := by pin_def Adr55Check.Check.posWitOK_C Risch.TB.posWitOK
/-- (stage 2, the lead 2026-11-27) Every exact log entry has a positivity witness. -/
def posOK_C (sub : List (ExprK K)) (L : List (LedgerE K)) (ws : List (ℕ × ℤ × ℚ)) : Bool :=
  (List.range L.length).all fun i => match L[i]? with
    | some (.logK _ _ b false) => posWitOK sub b (ws.getD i (0, 0, 0))
    | _ => true

example : @Adr55Check.Check.posOK_C = @Risch.TB.posOK := by pin_def Adr55Check.Check.posOK_C Risch.TB.posOK
/-- **TB-D4.** Run the visits in order. -/
def walkC_C (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (vs : List (ℕ × AnnC K)) :
    Except String (StC K) :=
  vs.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) StC.init

example : @Adr55Check.Check.walkC_C = @Risch.TB.walkC := by pin_def Adr55Check.Check.walkC_C Risch.TB.walkC
/-- **TB-D4.** The checked output: the tower and values over `K'`, the ledger, and, when the
certificate's descent passes, the tower and top value over `K₀` (the symbols cancelled). -/
structure RepOutC_C (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K]
    [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  vals : List (ℕ × LvlK K n)
  sh : List K
  top : LvlK K n
  ledger : List (LedgerE K)
  descent : Option (TowerK K₀ n × LvlK K₀ n)

#same_inductive Adr55Check.Check.RepOutC_C Risch.TB.RepOutC
/-- **TB-D4. The checker.** `ι : K₀ →+* K'` the inclusion (`FQL.liftFn 3` for `FQ`), `J` the
number of symbols, `σ` the symbols. The descent is checked (lifts equal, step by step, and the top
value), and the tower over `K₀` must be regular (`regularS`); without a descent, the tower over
`K'` must be regular. -/
def repOfC_C (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K) :
    Except String (RepOutC K₀ K) := do
  if σ.length ≠ J then throw "symbols"
  if !ledgerOK J c.ledger then throw "the ledger is not well formed"
  if !exactOK c.ledger c.visit then throw "an exact log entry has no odd lone use"
  let sub := e.subterms
  let s ← walkC σ c.ledger sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  let v ← s.getE (sub.length - 1)
  match c.descent with
  | none =>
    if !regularS s.T then throw "the tower is not regular"
    pure ⟨s.n, s.T, s.val, s.sh, v, c.ledger, none⟩
  | some d =>
    if h : d.n = s.n then
      let T₀' : TowerK K₀ s.n := h ▸ d.T₀
      let top₀ : LvlK K₀ s.n := h ▸ d.top₀
      if !towEq (TowerK.mapF ι T₀') s.T then throw "descent: the tower does not match"
      if LvlK.mapF ι s.n top₀ ≠ v then throw "descent: the top value does not match"
      if c.ledger ≠ d.ledger₀.map (LedgerE.map ι) then throw "descent: the ledger is not over K₀"
      if !(shiftsOK ι J σ (c.visit.filterMap fun pa => match pa.2 with | .genL h => some h | _ => none)
          d.shifts₀) then throw "descent: a shift is not over K₀"
      if !regularS T₀' then throw "the tower is not regular"
      if !posOK sub c.ledger d.posW then throw "descent: an exact log entry has no positivity witness"
      pure ⟨s.n, s.T, s.val, s.sh, v, c.ledger, some (T₀', top₀)⟩
    else throw "descent: level"

example : @Adr55Check.Check.repOfC_C = @Risch.TB.repOfC := by pin_def Adr55Check.Check.repOfC_C Risch.TB.repOfC
end Checker

end Adr55Check.Check

/-! ## Definitions of `Risch/TB/Builder.lean`, pinned -/

/-!
# ADR 0055: the builder (TB-D5)

Moved verbatim from the signed-off draft `notes/decisions/0055-draft/signed/Draft.lean` (lines 470–1184).
-/

namespace Adr55Check.Builder
open Risch.TB
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

/-! ## TB-D5: the builder -/

section MapE
variable {K₀ K : Type} [Field K₀] [Field K]
/-- The integrand over `K'`. -/
def _root_.Risch.M2I.ExprK.mapC_C (φ : K₀ → K) : ExprK K₀ → ExprK K
  | .x => .x
  | .cst c => .cst (φ c)
  | .add a b => .add (a.mapC φ) (b.mapC φ)
  | .mul a b => .mul (a.mapC φ) (b.mapC φ)
  | .neg a => .neg (a.mapC φ)
  | .inv a => .inv (a.mapC φ)
  | .zpow a z => .zpow (a.mapC φ) z
  | .exp a => .exp (a.mapC φ)
  | .log a => .log (a.mapC φ)

example : @Risch.M2I.ExprK.mapC_C = @Risch.M2I.ExprK.mapC := by pin_def Risch.M2I.ExprK.mapC_C Risch.M2I.ExprK.mapC
end MapE


/-- **TB-D5 (v2).** Typed refusals (decision 1: `tooMany` removed). -/
inductive RefuseC_C where
  /-- An inverse of `0`, a negative power of `0` or a `log 0`, in the tower. -/
  | undefined
  /-- An exp whose argument's derivative has a fractional coefficient on a log generator that no
  rescaled or rebased exp generator absorbs (after the coprime-base split, decision 2). (v5) Only
  on `sfIn` inputs, (v6, ADR 0063 step 2) or on runs whose pass 1 keeps an empty ledger
  and pushes no witness generator (`noLedgerB`), where its meaning (out of the post-order transcendental class) is
  claimed; otherwise the run refuses `outOfScope "symbol in pass 1"` instead (step 4 lifts
  this under the independence condition). -/
  | rootOverLog
  /-- **(v3: decision 3, H2)** An honest out-of-scope refusal: claims nothing. Its reasons: the
  restarts exceed `fuelOf e₀` (TB-S12: never on in-class `sfIn` inputs), and (v5, v6) a would-be
  `rootOverLog` on an input outside `sfIn` whose pass 1 makes a ledger entry or
  pushes a witness generator (`noLedgerB`, decided by the run), and (stage 2, the lead
  2026-11-27) a restart that would charge an already-charged pair (`"repeat"`, decided by the run;
  TB-S8 shows it never happens on in-class inputs). `outOfClass` is removed (v3); v3's exponent
  cap is removed (v4, re-review H-A). -/
  | outOfScope (why : String)
  /-- The builder's own failure (TB-S8′ says it does not happen under its hypotheses). -/
  | internal (why : String)
  deriving DecidableEq

#same_inductive Adr55Check.Builder.RefuseC_C Risch.TB.RefuseC
section Builder

open CompPoly CPolynomial

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D5 (v2).** Untrusted constant operations of a configuration. Each output is checked by
the builder (an exact identity in `K`) before it is used, except `logIndep`, which is a check
itself (sound for `FQ`: TB-S10a). -/
structure ConstOps_C (K₀ K : Type) where
  /-- A candidate preimage under `ι`. -/
  back : K → Option K₀ := fun _ => none
  /-- A candidate split `κ = κ₀ · Π σₑ^{nₑ}` over the given exp symbols. -/
  splitSym : List K → K → Option (K × List ℤ) := fun _ _ => none
  /-- A candidate relation `κ^N = ± Π bᵢ^{mᵢ}`. -/
  logRel : List K → K → Option (ℕ × List ℤ) := fun _ _ => none
  /-- `true` only if `bs ++ [κ]` is multiplicatively independent modulo `±1`. -/
  logIndep : List K → K → Bool := fun _ _ => false
  /-- (known debt 27 step 1, ADR 0051; for the in-pass re-basing, unused until step 2) Re-base the
  `j`-th symbol: the map `σⱼ ↦ σⱼᵈ` on `K`. Trusted only through `RebaseLawful` (a hypothesis of
  every lemma that uses it; proved for `FQ`, `rebaseLawful_cfFQ`). -/
  rebase : ℕ → ℕ → K → K := fun _ _ x => x

#same_inductive Adr55Check.Builder.ConstOps_C Risch.TB.ConstOps
example : @Risch.TB.ConstOps.back._default = @Adr55Check.Builder.ConstOps_C.back._default := rfl
example : @Risch.TB.ConstOps.splitSym._default = @Adr55Check.Builder.ConstOps_C.splitSym._default := rfl
example : @Risch.TB.ConstOps.logRel._default = @Adr55Check.Builder.ConstOps_C.logRel._default := rfl
example : @Risch.TB.ConstOps.logIndep._default = @Adr55Check.Builder.ConstOps_C.logIndep._default := rfl
example : @Risch.TB.ConstOps.rebase._default = @Adr55Check.Builder.ConstOps_C.rebase._default := rfl
/-- **TB-D5.** The builder's configuration: the inclusion, the number of symbols, the symbols, the
constant operations. -/
structure BCfg_C (K₀ K : Type) [Field K₀] [Field K] where
  ι : K₀ → K
  J : ℕ
  σ : List K
  ops : ConstOps K₀ K := {}

#same_inductive Adr55Check.Builder.BCfg_C Risch.TB.BCfg
example : @Risch.TB.BCfg.ops._default = @Adr55Check.Builder.BCfg_C.ops._default := rfl
/-! ### (v2, decision 2) The coprime squarefree base of the log arguments -/

/-- Polynomials in level `j`'s variable: `x` over `K` (`j = 0`), `tⱼ` over level `j − 1`. -/
def PolyLv_C (K : Type) [Field K] [DecidableEq K] [CharZero K] : ℕ → Type
  | 0 => Poly K
  | j + 1 => Poly (LvlK K j)

example : @Adr55Check.Builder.PolyLv_C = @Risch.TB.PolyLv := by pin_def Adr55Check.Builder.PolyLv_C Risch.TB.PolyLv
/-- A piece of the base: a level and a monic squarefree polynomial in its variable. -/
abbrev Piece_C (K : Type) [Field K] [DecidableEq K] [CharZero K] := Σ j : ℕ, PolyLv K j

example : @Adr55Check.Builder.Piece_C = @Risch.TB.Piece := by pin_def Adr55Check.Builder.Piece_C Risch.TB.Piece
/-- Yun's squarefree factors with their multiplicities (nonconstant ones). -/
def sqfPieces_C {F : Type} [Field F] [DecidableEq F] (p : Poly F) : List (Poly F × ℕ) :=
  ((Risch.Poly.yun p).zipIdx.map fun ai => (ai.1, ai.2 + 1)).filter fun ai => 0 < ai.1.natDegree

example : @Adr55Check.Builder.sqfPieces_C = @Risch.TB.sqfPieces := by pin_def Adr55Check.Builder.sqfPieces_C Risch.TB.sqfPieces
/-- **TB-D5 (v2).** `v = c · Π pᵢ^{eᵢ}` with monic squarefree pieces level by level (the
numerator's leading coefficient recursed into the level below; reduced denominators are monic). -/
def decompLv_C : (n : ℕ) → LvlK K n → List (Piece K × ℤ) × K
  | 0, v =>
    let f : Frac K := v
    let lc := f.1.num.leadingCoeff
    ((sqfPieces (C lc⁻¹ * f.1.num)).map (fun ae => (⟨0, ae.1⟩, (ae.2 : ℤ))) ++
      (sqfPieces f.1.den).map (fun ae => (⟨0, ae.1⟩, -(ae.2 : ℤ))), lc)
  | n + 1, v =>
    let f : Frac (LvlK K n) := v
    let lc := f.1.num.leadingCoeff
    let r := decompLv n lc
    ((sqfPieces (C lc⁻¹ * f.1.num)).map (fun ae => (⟨n + 1, ae.1⟩, (ae.2 : ℤ))) ++
      (sqfPieces f.1.den).map (fun ae => (⟨n + 1, ae.1⟩, -(ae.2 : ℤ))) ++ r.1, r.2)

example : @Adr55Check.Builder.decompLv_C = @Risch.TB.decompLv := by pin_def Adr55Check.Builder.decompLv_C Risch.TB.decompLv
/-- Insert a squarefree polynomial into a coprime squarefree base (flags: covered by the
generators' radicals). Returns the new base, the split parts of covered pieces (each needs a
witness generator) and the parts of the inserted polynomial. -/
def insertF_C {F : Type} [Field F] [DecidableEq F] :
    List (Poly F × Bool) → Poly F → List (Poly F × Bool) × List (Poly F) × List (Poly F)
  | [], p => if p.natDegree = 0 then ([], [], []) else ([(p, false)], [], [p])
  | (q, cv) :: B, p =>
    if p.natDegree = 0 then ((q, cv) :: B, [], []) else
    let g := gcdMonic q p
    if g.natDegree = 0 then
      let r := insertF B p
      ((q, cv) :: r.1, r.2.1, r.2.2)
    else
      let q' := q / g
      let r := insertF B (p / g)
      let keep := if q'.natDegree = 0 then [] else [(q', cv)]
      ((g, cv) :: keep ++ r.1, (if cv && decide (0 < q'.natDegree) then [g] else []) ++ r.2.1,
        g :: r.2.2)

example : @Adr55Check.Builder.insertF_C = @Risch.TB.insertF := by pin_def Adr55Check.Builder.insertF_C Risch.TB.insertF
def insertLv_C : (j : ℕ) → List (PolyLv K j × Bool) → PolyLv K j →
    List (PolyLv K j × Bool) × List (PolyLv K j) × List (PolyLv K j)
  | 0, B, p => insertF (F := K) B p
  | j + 1, B, p => insertF (F := LvlK K j) B p

example : @Adr55Check.Builder.insertLv_C = @Risch.TB.insertLv := by pin_def Adr55Check.Builder.insertLv_C Risch.TB.insertLv
def PolyLv.beq_C : (j : ℕ) → PolyLv K j → PolyLv K j → Bool
  | 0, a, b => decide ((show Poly K from a) = (show Poly K from b))
  | j + 1, a, b => decide ((show Poly (LvlK K j) from a) = (show Poly (LvlK K j) from b))

example : @Adr55Check.Builder.PolyLv.beq_C = @Risch.TB.PolyLv.beq := by pin_def Adr55Check.Builder.PolyLv.beq_C Risch.TB.PolyLv.beq
/-- The base at one level. -/
def baseAt_C (B : List (Piece K × Bool)) (j : ℕ) : List (PolyLv K j × Bool) :=
  B.filterMap fun pc => if h : pc.1.1 = j then some (h ▸ pc.1.2, pc.2) else none

example : @Adr55Check.Builder.baseAt_C = @Risch.TB.baseAt := by pin_def Adr55Check.Builder.baseAt_C Risch.TB.baseAt
def setAt_C (B : List (Piece K × Bool)) (j : ℕ) (L : List (PolyLv K j × Bool)) :
    List (Piece K × Bool) :=
  B.filter (fun pc => pc.1.1 ≠ j) ++ L.map fun ac => (⟨j, ac.1⟩, ac.2)

example : @Adr55Check.Builder.setAt_C = @Risch.TB.setAt := by pin_def Adr55Check.Builder.setAt_C Risch.TB.setAt
/-- A piece as a witness (the checker evaluates it at the current level). -/
def pieceLW_C : (j : ℕ) → PolyLv K j → LW K
  | 0, a => LW.ofLvl 0 (show LvlK K 0 from Frac.ofP (a : Poly K))
  | j + 1, a => LW.ofLvl (j + 1) (show LvlK K (j + 1) from (Frac.ofP (a : Poly (LvlK K j))))

example : @Adr55Check.Builder.pieceLW_C = @Risch.TB.pieceLW := by pin_def Adr55Check.Builder.pieceLW_C Risch.TB.pieceLW
/-- **TB-D5 (v2).** Insert a log argument's pieces into the base. Returns the new base (every part
of the argument covered) and the witnesses to push: split parts of covered pieces and uncovered
parts of the argument, in order. -/
def splitIn_C (B : List (Piece K × Bool)) : List (Piece K × ℤ) → List (Piece K × Bool) × List (LW K)
  | [] => (B, [])
  | (⟨j, a⟩, _) :: ps =>
    let r := insertLv j (baseAt B j) a
    let unc := r.2.2.filter fun q => (r.1.find? fun bc => PolyLv.beq j bc.1 q).any (!·.2)
    let ws := r.2.1 ++ unc
    let Bj := r.1.map fun bc =>
      if (r.2.2.any fun q => PolyLv.beq j bc.1 q) || (r.2.1.any fun q => PolyLv.beq j bc.1 q)
      then (bc.1, true) else bc
    let rest := splitIn (setAt B j Bj) ps
    (rest.1, ws.map (pieceLW j) ++ rest.2)

example : @Adr55Check.Builder.splitIn_C = @Risch.TB.splitIn := by pin_def Adr55Check.Builder.splitIn_C Risch.TB.splitIn
/-! ### The builder's state -/

/-- One pass's choices: exp generators' scale and rebase, log generators' shifts, and (v2) the
exp constants' divisors (by the position that created the entry). -/
structure BRun_C (K : Type) where
  scale : List (ℕ × ℕ) := []
  lc : List (ℕ × List (ℕ × ℤ)) := []
  shift : List (ℕ × K) := []
  ediv : List (ℕ × ℕ) := []
  /-- (v2, decision 2, on demand) Log positions whose argument is split over the coprime base: a
  later fractional coefficient on their generator requested it (splitting every argument costs
  gcds over `FQ`'s unreduced fractions). -/
  splitAt : List ℕ := []
  /-- (v4, re-review L-1) TB-S12's measure: the (kind, position) each restart is charged to (`0` a
  tower rescale at an exp position, `1` a re-basing at an exp position, `2` a split log position).
  Each restart appends pairs not yet listed (`loopStep_fresh`), and the list has at most
  `2·nEL e₀` pairs (`charged_le`), so the fuel suffices. -/
  charged : List (ℕ × ℕ) := []
  /-- (v4, re-review L-1) The passes used (a measurement output). -/
  passes : ℕ := 1

#same_inductive Adr55Check.Builder.BRun_C Risch.TB.BRun
example : @Risch.TB.BRun.scale._default = @Adr55Check.Builder.BRun_C.scale._default := rfl
example : @Risch.TB.BRun.lc._default = @Adr55Check.Builder.BRun_C.lc._default := rfl
example : @Risch.TB.BRun.shift._default = @Adr55Check.Builder.BRun_C.shift._default := rfl
example : @Risch.TB.BRun.ediv._default = @Adr55Check.Builder.BRun_C.ediv._default := rfl
example : @Risch.TB.BRun.splitAt._default = @Adr55Check.Builder.BRun_C.splitAt._default := rfl
example : @Risch.TB.BRun.charged._default = @Adr55Check.Builder.BRun_C.charged._default := rfl
example : @Risch.TB.BRun.passes._default = @Adr55Check.Builder.BRun_C.passes._default := rfl
/-- The mirror over `K₀`: the checker's walk with the same annotations, the symbols read as `0`
(untrusted: it only proposes the descent, which `repOfC` checks by lifting). -/
abbrev Mirror_C (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] :=
  StC K₀ × List (ℕ × AnnC K₀) × List (LedgerE K₀)

example : @Adr55Check.Builder.Mirror_C = @Risch.TB.Mirror := by pin_def Adr55Check.Builder.Mirror_C Risch.TB.Mirror
/-- The builder's state. -/
structure BSt_C (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
    [CharZero K] where
  s : StC K
  anns : List (ℕ × AnnC K)
  L : List (LedgerE K)
  /-- (v2) The position that created each ledger entry. -/
  epos : List ℕ
  isExp : List Bool
  gpos : List ℕ
  /-- Log-constant events `(position, relation, N, ledger entry)` (for the shifts). -/
  ev : List (ℕ × List ℚ × ℕ × ℕ)
  m0 : Option (Mirror K₀)
  /-- (v2) The coprime squarefree base of the radicals' pieces. -/
  base : List (Piece K × Bool)

#same_inductive Adr55Check.Builder.BSt_C Risch.TB.BSt
inductive BR_C (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
    [CharZero K] where
  | go (b : BSt K₀ K)
  /-- A refusal, with the state reached (v3, H2: the trace is total). -/
  | fail (why : RefuseC) (b : BSt K₀ K)
  /-- A restart at exp position `p`, with the state reached (v3: kept as the trace if the fuel runs
  out). -/
  | rescale (upd : List (ℕ × ℕ × List (ℕ × ℤ))) (p : ℕ) (b : BSt K₀ K)
  /-- (v2) The exp constants' basis is refined at exp position `p`: entry created at a position,
  divided further. -/
  | rescaleE (upd : List (ℕ × ℕ)) (p : ℕ) (b : BSt K₀ K)
  /-- (v2) Split these log positions' arguments over the base (decision 2, on demand). -/
  | rescaleS (ps : List ℕ) (b : BSt K₀ K)

#same_inductive Adr55Check.Builder.BR_C Risch.TB.BR
def lookD_C {α : Type} (l : List (ℕ × α)) (p : ℕ) (d : α) : α :=
  ((l.find? (·.1 = p)).map (·.2)).getD d

example : @Adr55Check.Builder.lookD_C = @Risch.TB.lookD := by pin_def Adr55Check.Builder.lookD_C Risch.TB.lookD
def unitV_C (n i : ℕ) (z : ℤ) : List ℤ := (List.range n).map fun j => if j = i then z else 0

example : @Adr55Check.Builder.unitV_C = @Risch.TB.unitV := by pin_def Adr55Check.Builder.unitV_C Risch.TB.unitV
/-- **(v2)** `Q` in the `ℤ`-span of the ledger's exponents (`Σ mᵢaᵢ`), exactly: `spanQS` over the
constants, then integrality (the ledger's exponents are `ℚ`-independent, TB-S10). -/
def solveZ_C (σ : List K) (L : List (LedgerE K)) (Q : K) : Option (List ℤ) :=
  let as := L.map (·.a σ)
  match spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) with
  | some r => if (List.finRange as.length).all (fun j => (r j).den == 1) then
      some ((List.finRange as.length).map fun j => (r j).num) else none
  | none => none

example : @Adr55Check.Builder.solveZ_C = @Risch.TB.solveZ := by pin_def Adr55Check.Builder.solveZ_C Risch.TB.solveZ
/-- The mirror's value at a position, read at the main walk's level (or nothing). -/
def BSt.get0_C (b : BSt K₀ K) (q : ℕ) : Option (LvlK K₀ b.s.n) :=
  b.m0.bind fun m => if h : m.1.n = b.s.n then (m.1.get q).map (h ▸ ·) else none

example : @Adr55Check.Builder.BSt.get0_C = @Risch.TB.BSt.get0 := by pin_def Adr55Check.Builder.BSt.get0_C Risch.TB.BSt.get0
/-- Apply the checker's own step with the builder's annotation, and the mirror's. -/
def BSt.apply_C (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K)
    (p : ℕ) (a : AnnC K) (L : List (LedgerE K)) (a0 : Option (AnnC K₀ × List (LedgerE K₀)))
    (gen : Option Bool) (ev : List (ℕ × List ℚ × ℕ × ℕ)) (epos : List ℕ)
    (base : List (Piece K × Bool)) : BR K₀ K :=
  match visitC cf.σ L sub b.s p a with
  | .ok s' =>
    let m0' : Option (Mirror K₀) := do
      let (s0, an0, _) ← b.m0
      let (a0, L0) ← a0
      match visitC (List.replicate cf.J 0) L0 sub0 s0 p a0 with
      | .ok s0' => some (s0', an0 ++ [(p, a0)], L0)
      | .error _ => none
    .go ⟨s', b.anns ++ [(p, a)], L, epos, b.isExp ++ (gen.map ([·])).getD [],
      b.gpos ++ (gen.map fun _ => [p]).getD [], ev, m0', base⟩
  | .error m => .fail (.internal m) b

example : @Adr55Check.Builder.BSt.apply_C = @Risch.TB.BSt.apply := by pin_def Adr55Check.Builder.BSt.apply_C Risch.TB.BSt.apply
/-- (known debt 27, the restart alternative, PROPOSED for sign-off) -/
def canonRel_C (N : ℕ) (m : List ℤ) : ℕ × List ℤ :=
  let g : ℕ := m.foldr (fun z acc => Nat.gcd z.natAbs acc) N
  if g = 0 then (N, m) else (N / g, m.map (· / (g : ℤ)))
example : @Adr55Check.Builder.canonRel_C = @Risch.TB.canonRel := by pin_def Adr55Check.Builder.canonRel_C Risch.TB.canonRel

/-- **(v2)** The log-constant step: `vᴺ = κ·Πρᵏ`. The symbol part of `κ` is split off over the
exp entries, a relation with the log entries is used when one is checked, else a new entry
(decision: log constants over a base of their arguments; TB-S10). (v3, decision 5, review L1)
`κ₀ = −1` without witness generators is refused `undefined`: then `v`, the `ρⱼ` and the ledger's
`bᵢ` lie in `P`, and `p, −p ∈ P` is impossible in any `ExpLog` (the review's `not_neg_mem_P`). -/
def logConstAnn_C (cf : BCfg K₀ K) (b : BSt K₀ K) (N : ℕ) (k : List ℤ) (κ : K) :
    Except RefuseC (AnnC K × List (LedgerE K) × Bool) :=
  let L := b.L
  -- (stage 2b, the lead 2026-11-28, alternative (4), extended) once the run has a witness
  -- generator, every log rewrite gets its own fresh entry for the whole constant: its symbol stands
  -- for some logarithm of `κ` (the witness generators are complex logarithms of their pieces; the
  -- branch offsets are absorbed here)
  if b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
    if L.length < cf.J then
      .ok (.rwL N k (unitV (L.length + 1) L.length 1), L ++ [.logK L.length 1 κ false], true)
    else .error (.internal "ledger full")
  else
  let ex := L.zipIdx.filterMap fun ei => match ei.1 with
    | .expK j _ => some (ei.2, cf.σ.getD j 0) | _ => none
  let lg := L.zipIdx.filterMap fun ei => match ei.1 with
    | .logK _ _ bb _ => some (ei.2, bb) | _ => none
  let prodE (n : List ℤ) : K := (ex.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1
  let (κ0, nE) : K × List ℤ := match cf.ops.splitSym (ex.map (·.2)) κ with
    | some (κ0, n) => if n.length = ex.length ∧ κ0 * prodE n = κ then (κ0, n)
        else (κ, ex.map fun _ => 0)
    | none => (κ, ex.map fun _ => 0)
  let place (lgm : List ℤ) (exm : List ℤ) (len : ℕ) : List ℤ :=
    (List.range len).map fun i =>
      (((lg.zip lgm).find? (·.1.1 = i)).map (·.2)).getD
        ((((ex.zip exm).find? (·.1.1 = i)).map (·.2)).getD 0)
  if κ0 = 1 then .ok (.rwL N k (place [] nE L.length), L, false)
  else if κ0 ^ 2 = 1 then
    if b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
      .ok (.rwL (2 * N) (k.map (2 * ·)) (place [] (nE.map (2 * ·)) L.length), L, false)
    else .error .undefined
  else
    let relOK (N2 : ℕ) (m : List ℤ) : Bool :=
      decide (0 < N2 ∧ m.length = lg.length ∧
        npowB κ0 (2 * N2) = ((lg.zip m).foldr (fun bm acc => zpowB bm.1.2 bm.2 * acc) 1) ^ 2)
    -- (known debt 27, the restart alternative) the checked relation in normal form
    -- (`gcd(N, m) = 1`, `N > 0`), re-checked; the found one if the normal form fails the check
    let rel : Option (ℕ × List ℤ) := match cf.ops.logRel (lg.map (·.2)) κ0 with
      | some (N2, m) =>
        if relOK N2 m then
          let c := canonRel N2 m
          some (if relOK c.1 c.2 then c else (N2, m))
        else none
      | none => none
    match rel with
    | some (N2, m) =>
      .ok (.rwL (2 * N * N2) (k.map (2 * N2 * ·))
        (place (m.map (2 * ·)) (nE.map (2 * N2 * ·)) L.length), L, false)
    | none =>
      if L.length < cf.J then
        let i := L.length
        let L' := L ++ [.logK i 1 κ0 false]
        .ok (.rwL N k (place [] nE L'.length |>.set i 1), L', true)
      else .error (.internal "ledger full")

example : @Adr55Check.Builder.logConstAnn_C = @Risch.TB.logConstAnn := by pin_def Adr55Check.Builder.logConstAnn_C Risch.TB.logConstAnn
/-- (amendment, the lead 2026-11-26) The log entries' flags from the visits: exact iff an odd lone
use exists, else absolute (applied to the ledger and to its `K₀` mirror, same indices). -/
def setFlags_C {X : Type} (L : List (LedgerE K)) (vs : List (ℕ × AnnC K)) (L' : List (LedgerE X)) :
    List (LedgerE X) :=
  L'.zipIdx.map fun ei => match ei.1 with
    | .logK j c b _ => .logK j c b (!(oddLone L vs ei.2))
    | e => e

example : @Adr55Check.Builder.setFlags_C = @Risch.TB.setFlags := by pin_def Adr55Check.Builder.setFlags_C Risch.TB.setFlags
/-- (known debt 27, the restart alternative, PROPOSED for sign-off) -/
def genERebase_C (σ : List K) (L : List (LedgerE K)) (epos : List ℕ) (Q : K) : Option (List (ℕ × ℕ)) :=
  let as := L.map (·.a σ)
  match spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) with
  | some rr =>
    let fr := (List.finRange as.length).filter fun j => (rr j).den ≠ 1
    if fr ≠ [] ∧ !(fr.any fun j => isLogAt L j.1) then
      some (fr.map fun j => (epos.getD j.1 0, (rr j).den))
    else none
  | none => none
example : @Adr55Check.Builder.genERebase_C = @Risch.TB.genERebase := by pin_def Adr55Check.Builder.genERebase_C Risch.TB.genERebase

/-- **TB-D5 (v2). One step of the builder.** -/
def bstep_C (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (b : BSt K₀ K) (p : ℕ) : BR K₀ K :=
  let s := b.s
  let ch (c : ExprK K) := s.get (posOf sub c)
  let ch0 (c : ExprK K) := b.get0 (posOf sub c)
  let L := b.L
  let L0 : Option (List (LedgerE K₀)) := b.m0.map (·.2.2)
  let same (a0 : AnnC K₀) : Option (AnnC K₀ × List (LedgerE K₀)) := L0.map (a0, ·)
  let ap (a : AnnC K) (a0 : Option (AnnC K₀ × List (LedgerE K₀))) (gen : Option Bool) :=
    b.apply cf sub sub0 p a L a0 gen b.ev b.epos b.base
  match sub[p]? with
  | none => .fail (.internal "range") b
  | some node =>
  match node with
  | .inv c => match ch c with
    | some v => if v = 0 then .fail .undefined b else ap .plain (same .plain) none
    | none => .fail (.internal "child") b
  | .zpow c z => match ch c with
    | some v => if z < 0 ∧ v = 0 then .fail .undefined b else ap .plain (same .plain) none
    | none => .fail (.internal "child") b
  | .exp c => match ch c with
    | none => .fail (.internal "child") b
    | some v =>
      match spanQS s.T.w (s.T.D v) with
      | none =>
        let d := lookD rn.scale p 1
        let cs := lookD rn.lc p []
        let cv : List ℤ := (List.range s.n).map fun j =>
          if b.isExp.getD j false then 0 else lookD cs (b.gpos.getD j 0) 0
        let q : K := ((ch0 c).bind fun v0 => constOfK (v - LvlK.mapF cf.ι s.n v0)).getD 0
        -- (known debt 27, the restart alternative, signed off 2026-12-09) the dropped constant is
        -- placed by `ℚ`-relations: integral coordinates → drop `q`; fractional on exp entries only
        -- → a re-basing restart at `p` if `p` is uncharged (option (a), the lead 2026-12-09);
        -- otherwise (fractional elsewhere, or `p` charged) drop `0`
        match (if rn.charged.contains (1, p) then none
            else genERebase cf.σ L b.epos (q - s.shK cv)) with
        | some upd => .rescaleE upd p b
        | none =>
        let try1 := (solveZ cf.σ L (q - s.shK cv)).map fun m => AnnC.genE d cv q m
        let try2 := (solveZ cf.σ L (0 - s.shK cv)).map fun m => AnnC.genE d cv 0 m
        match try1 <|> try2 with
        | some a =>
          let a0 : AnnC K₀ := match a with
            | .genE d cv _ m => .genE d cv 0 m
            | _ => .plain
          -- (v2) the exp generator's radical `t` covers the piece `X` at the new level
          match b.apply cf sub sub0 p a L (same a0) (some true) b.ev b.epos b.base with
          | .go b' => .go ⟨b'.s, b'.anns, b'.L, b'.epos, b'.isExp, b'.gpos, b'.ev, b'.m0,
              b'.base ++ [(⟨s.n + 1, (X : Poly (LvlK K s.n))⟩, true)]⟩
          | r => r
        | none => .fail (.internal "genE: ledger") b
      | some r =>
        let bad := (List.finRange s.n).filter fun j => (r j).den ≠ 1
        let badL := bad.filter fun j => !(b.isExp.getD j.1 false)
        let badE := bad.filter fun j => b.isExp.getD j.1 false
        let unsplit := (badL.map fun l => b.gpos.getD l.1 0).filter fun g => !(rn.splitAt.contains g)
        if unsplit ≠ [] then .rescaleS unsplit.eraseDups b
        else if badL ≠ [] then
          let tryE (e : Fin s.n) : Option (ℕ × ℕ × List (ℕ × ℤ)) :=
            let q := (r e).den
            let pe := (r e).num
            (badL.foldr (fun l acc => acc.bind fun cl =>
              ((List.range q).find? fun (c : ℕ) => ((r l - (pe : ℚ) / q * (c : ℚ)).den = 1)).map
                fun c => (b.gpos.getD l.1 0, (c : ℤ)) :: cl) (some [])).map
              fun cl => (b.gpos.getD e.1 0, q, cl)
          match badE.findSome? tryE with
          -- (v5, H-2 (b)) every bad exp generator at once: the absorbing one with its log
          -- combination, the others by their denominators, so `p` is charged once
          | some u => .rescale (u :: (badE.filter (fun j => b.gpos.getD j.1 0 ≠ u.1)).map
              fun j => (b.gpos.getD j.1 0, (r j).den, [])) p b
          | none => .fail .rootOverLog b
        else if bad ≠ [] then .rescale (bad.map fun j => (b.gpos.getD j.1 0, (r j).den, [])) p b
        else
          let k : List ℤ := (List.finRange s.n).map fun j => (r j).num
          match constOfK (v - combZ (vecOf k s.n) s.T.theta) with
          | none => .fail (.internal "exp: not a constant") b
          | some q =>
            let Q := q + s.shK k
            let as := L.map (·.a cf.σ)
            let newE : BR K₀ K :=
              if L.length < cf.J then
                let i := L.length
                let a := Q / ((lookD rn.ediv p 1 : ℕ) : K)
                let L' := L ++ [.expK i a]
                let m := unitV L'.length i ((lookD rn.ediv p 1 : ℕ) : ℤ)
                let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
                  let L0 ← L0
                  let v0 ← ch0 c
                  let m0 ← b.m0
                  if h : m0.1.n = s.n then
                    let q0 ← constOfK (v0 - combZ (vecOf k s.n) (h ▸ m0.1.T.theta))
                    pure (.rwE k m, L0 ++ [.expK i (q0 / ((lookD rn.ediv p 1 : ℕ) : K₀))])
                  else none
                b.apply cf sub sub0 p (.rwE k m) L' a0 none b.ev (b.epos ++ [p]) b.base
              else .fail (.internal "ledger full") b
            match spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) with
            | some rr =>
              let fr := (List.finRange as.length).filter fun j => (rr j).den ≠ 1
              if fr = [] then
                let m := (List.finRange as.length).map fun j => (rr j).num
                ap (.rwE k m) (same (.rwE k m)) none
              -- (known debt 27, the restart alternative, option (a′)) fractional on exp entries
              -- only: a re-basing restart at an uncharged `p`; at a charged one `newE`, fallback (b)
              -- as on `main` (the ledger is then not free; `ranGen` claims nothing)
              else if !(fr.any (fun j => isLogAt L j.1)) && !(rn.charged.contains (1, p)) then
                .rescaleE (fr.map fun j => (b.epos.getD j.1 0, (rr j).den)) p b
              else
                -- an algebraic constant (a fractional multiple of a log constant, `e^{½ log 2}`):
                -- a new entry, the ledger not free (decision 1: no refusal; v3: `ranGen` is gated
                -- on `ledgerFreeB`, so this certificate's generic answer claims nothing)
                newE
            | none => newE
  | .log c => match ch c with
    | none => .fail (.internal "child") b
    | some v =>
      if v = 0 then .fail .undefined b else
      match spanQS s.T.w (s.T.D v / v) with
      | none =>
        if !(rn.splitAt.contains p) then
          ap (.genL (lookD rn.shift p 0)) (same (.genL 0)) (some false)
        else
        -- (v2, decision 2) split the argument over the coprime squarefree base
        let dc := decompLv s.n v
        let sp := splitIn b.base dc.1
        match dc.1, sp.2 with
        | [(_, 1)], [_] =>
          -- a single new piece: the argument itself is the generator (v1's `genL`)
          match b.apply cf sub sub0 p (.genL (lookD rn.shift p 0)) L (same (.genL 0)) (some false)
              b.ev b.epos sp.1 with
          | r => r
        | _, ws =>
          -- push the witness generators, then visit the position as a rewrite (next pass of
          -- `bstep` at the same position, now in span)
          let push : BR K₀ K := ws.foldl (fun acc u => match acc with
            | .go bb =>
              let uv : LvlK K bb.s.n := u.eval bb.s.n
              if uv = 0 then acc else
              match spanQS bb.s.T.w (bb.s.T.D uv / uv) with
              | some _ => acc
              | none =>
                let a0 := (u.mapO cf.ops.back).map fun u0 => (AnnC.genW u0 0)
                match visitC cf.σ bb.L sub bb.s p (.genW u (lookD rn.shift p 0)) with
                | .ok s' =>
                  let m0' : Option (Mirror K₀) := do
                    let (s0, an0, L0) ← bb.m0
                    let a0 ← a0
                    match visitC (List.replicate cf.J 0) L0 sub0 s0 p a0 with
                    | .ok s0' => some (s0', an0 ++ [(p, a0)], L0)
                    | .error _ => none
                  .go ⟨s', bb.anns ++ [(p, AnnC.genW u (lookD rn.shift p 0))], bb.L, bb.epos,
                    bb.isExp ++ [false], bb.gpos ++ [p], bb.ev, m0', bb.base⟩
                | .error m => .fail (.internal m) bb
            | r => r) (.go ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev, b.m0, sp.1⟩)
          match push with
          | .go bb => logRw cf sub sub0 bb p c
          | r => r
      | some _ => logRw cf sub sub0 b p c
  | _ => ap .plain (same .plain) none
where
  /-- The log position as a rewrite (in span). -/
  logRw (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K) (p : ℕ)
      (c : ExprK K) : BR K₀ K :=
    let s := b.s
    match s.get (posOf sub c) with
    | none => .fail (.internal "child") b
    | some v =>
      match spanQS s.T.w (s.T.D v / v) with
      | none => .fail (.internal "split: still not in span") b
      | some r =>
        let N := denL r
        let k : List ℤ := (List.finRange s.n).map fun j => ((N : ℚ) * r j).num
        match constOfK (npowB v N / radProdK (vecOf k s.n) s.T.rad) with
        | none => .fail (.internal "log: not a constant") b
        | some κ =>
          match logConstAnn cf b N k κ with
          | .error w => .fail w b
          | .ok (a, L', isNew) =>
            let L0 := b.m0.map (·.2.2)
            let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
              let L0 ← L0
              if isNew then
                let v0 ← b.get0 (posOf sub c)
                let m0 ← b.m0
                if h : m0.1.n = s.n then
                  let κ0 ← constOfK (npowB v0 N / radProdK (vecOf k s.n) (h ▸ m0.1.T.rad))
                  match a with
                  | .rwL N' k' m' => pure (.rwL N' k' m', L0 ++ [.logK L0.length 1 κ0 false])
                  | _ => none
                else none
              else match a with
                | .rwL N' k' m' => pure (.rwL N' k' m', L0)
                | _ => none
            let ev := if isNew then b.ev ++ [(p, List.ofFn r, N, b.L.length)] else b.ev
            let epos := if isNew then b.epos ++ [p] else b.epos
            b.apply cf sub sub0 p a L' a0 none ev epos b.base

example : @Adr55Check.Builder.bstep_C = @Risch.TB.bstep := by pin_def Adr55Check.Builder.bstep_C Risch.TB.bstep
/-- One pass over the positions (post-order), with a starting ledger and mirror ledger. -/
def bpass_C (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (L : List (LedgerE K)) (epos : List ℕ) (L0 : Option (List (LedgerE K₀))) : BR K₀ K :=
  let rec go : List ℕ → BSt K₀ K → BR K₀ K
    | [], b => .go b
    | p :: ps, b =>
      match bstep cf rn sub sub0 b p with
      | .go b' => go ps b'
      | r => r
  go (List.range sub.length)
    ⟨StC.init, [], L, epos, [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩

example : @Adr55Check.Builder.bpass_C = @Risch.TB.bpass := by
  have h0 : @Adr55Check.Builder.bpass_C.go = @Risch.TB.bpass.go := by
    repeat' (apply funext; intro)
    rename_i ps b
    induction ps generalizing b with
    | nil => rfl
    | cons p ps ih =>
      rw [Adr55Check.Builder.bpass_C.go, Risch.TB.bpass.go]
      split <;> simp_all
  repeat' (apply funext; intro)
  unfold Adr55Check.Builder.bpass_C Risch.TB.bpass; rw [h0]
def mergeScale_C (old : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)))
    (upd : List (ℕ × ℕ × List (ℕ × ℤ))) : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)) :=
  upd.foldl (fun (sc, lc) (p, d', c') =>
    let d := lookD sc p 1
    let c := lookD lc p []
    let keys := (c.map (·.1) ++ c'.map (·.1)).eraseDups
    let cNew := keys.map fun g => (g, lookD c g 0 + (d : ℤ) * lookD c' g 0)
    ((sc.filter (·.1 ≠ p)) ++ [(p, d * d')], (lc.filter (·.1 ≠ p)) ++ [(p, cNew)])) old

example : @Adr55Check.Builder.mergeScale_C = @Risch.TB.mergeScale := by pin_def Adr55Check.Builder.mergeScale_C Risch.TB.mergeScale
def mergeE_C (old : List (ℕ × ℕ)) (upd : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  upd.foldl (fun acc pd => (acc.filter (·.1 ≠ pd.1)) ++ [(pd.1, lookD acc pd.1 1 * pd.2)]) old

example : @Adr55Check.Builder.mergeE_C = @Risch.TB.mergeE := by pin_def Adr55Check.Builder.mergeE_C Risch.TB.mergeE
/-- The log generators' shifts that absorb pass 1's log constants (the prototype's choice: a log
generator in the relation, or a log generator whose `K`-multiple is an exp generator's argument). -/
def shiftsOf_C (cf : BCfg K₀ K) (b : BSt K₀ K) : List (ℕ × K) :=
  b.ev.foldl (fun acc (_, r, N, i) =>
    let c := cf.σ.getD i 0
    let ws := List.ofFn b.s.T.w
    let idx := (List.range r.length).filter fun j => r.getD j 0 ≠ 0
    let cand := idx.findSome? fun j =>
      if b.isExp.getD j false then none else
      let g := b.gpos.getD j 0
      if acc.any (·.1 = g) then none else some (g, c / ((N : K) * (r.getD j 0 : K)))
    let cand := cand <|> idx.findSome? fun j =>
      if !(b.isExp.getD j false) then none else
      (List.range j).findSome? fun l =>
        if b.isExp.getD l false then none else
        let g := b.gpos.getD l 0
        if acc.any (·.1 = g) then none else
        match ws[j]?, ws[l]? with
        | some wj, some wl =>
          if wl = 0 then none else
          match constOfK (wj / wl) with
          | some mm => if mm = 0 then none else
              some (g, c / ((N : K) * (r.getD j 0 : K) * mm))
          | none => none
        | _, _ => none
    match cand with
    | some gs => acc ++ [gs]
    | none => acc) []

example : @Adr55Check.Builder.shiftsOf_C = @Risch.TB.shiftsOf := by pin_def Adr55Check.Builder.shiftsOf_C Risch.TB.shiftsOf
/-- (stage 2) A rational `q` with `y = q`, by `spanQS` over `ℚ·1` (exact). -/
def ratOfK_C (y : K) : Option ℚ :=
  (spanQS (k := 0) (fun _ : Fin 1 => LvlK.cst 0 (1 : K)) (LvlK.cst 0 y)).map (· 0)

example : @Adr55Check.Builder.ratOfK_C = @Risch.TB.ratOfK := by pin_def Adr55Check.Builder.ratOfK_C Risch.TB.ratOfK
/-- (stage 2, the positivity witness: untrusted search, checked by `posOK`) A `log a` subterm, an
odd `n ∈ {±1, ±3, ±5, ±7}` and `q > 0` with `a`'s constant `= q·bⁿ` and every atom a `posAtom`. -/
def findPosW_C (sub : List (ExprK K)) (b : K) : Option (ℕ × ℤ × ℚ) :=
  (List.range sub.length).findSome? fun p => match sub[p]? with
    | some (ExprK.log a) =>
      if (flatP a).2.all (fun tk => posAtom sub tk.1) then
        ([1, -1, 3, -3, 5, -5, 7, -7] : List ℤ).findSome? fun n =>
          (ratOfK ((flatP a).1 / b ^ n)).bind fun q =>
            if posWitOK sub b (p, n, q) then some (p, n, q) else none
      else none
    | _ => none

example : @Adr55Check.Builder.findPosW_C = @Risch.TB.findPosW := by pin_def Adr55Check.Builder.findPosW_C Risch.TB.findPosW
/-- The certificate from a finished pass; the descent is the mirror's tower and top value. -/
def BSt.cert_C (cf : BCfg K₀ K) (sub : List (ExprK K)) (b : BSt K₀ K) : RepCertC K₀ K :=
  let dsc : Option (DescentC K₀) := do
    let (s0, _, L0) ← b.m0
    let v0 ← s0.get (sub.length - 1)
    let v ← b.s.get (sub.length - 1)
    if h : s0.n = b.s.n then
      if towEq (TowerK.mapF cf.ι (h ▸ s0.T)) b.s.T && LvlK.mapF cf.ι b.s.n (h ▸ v0) == v &&
          L0.map (LedgerE.map cf.ι) == b.L then
        -- (amendment, 2026-11-26) the shifts' witnesses, through the untrusted `back` (checked)
        let shs := b.anns.filterMap fun pa => match pa.2 with | .genL hh => some hh | _ => none
        let ws ← shs.mapM fun hh => match cf.ops.back hh with
          | some h₀ => some (h₀, none)
          | none => (List.range cf.J).findSome? fun i =>
              (cf.ops.back (hh / cf.σ.getD i 1)).map fun h₀ => (h₀, some i)
        -- (stage 2, the lead 2026-11-27) the positivity witnesses (computed, then re-checked by
        -- `posOK`); a descent only when every exact entry has one
        let Lf := setFlags b.L b.anns b.L
        let pw ← (List.range Lf.length).mapM fun i => match Lf[i]? with
          | some (LedgerE.logK _ _ bb false) => findPosW sub bb
          | _ => some (0, 0, 0)
        if posOK sub Lf pw then pure ⟨s0.n, s0.T, v0, setFlags b.L b.anns L0, ws, pw⟩ else none
      else none
    else none
  ⟨b.anns, setFlags b.L b.anns b.L, dsc⟩

example : @Adr55Check.Builder.BSt.cert_C = @Risch.TB.BSt.cert := by pin_def Adr55Check.Builder.BSt.cert_C Risch.TB.BSt.cert
/-- The empty state a pass starts from. -/
def BSt.init_C : BSt K₀ K :=
  ⟨StC.init, [], [], [], [], [], [], some (StC.init, [], []), []⟩

example : @Adr55Check.Builder.BSt.init_C = @Risch.TB.BSt.init := by pin_def Adr55Check.Builder.BSt.init_C Risch.TB.BSt.init
/-- **TB-D5 (v3, H2).** The number of exp/log subterms (each adds at most one ledger entry). -/
def nEL_C (e : ExprK K₀) : ℕ :=
  (e.subterms.filter fun s => match s with | .exp _ | .log _ => true | _ => false).length

example : @Adr55Check.Builder.nEL_C = @Risch.TB.nEL := by pin_def Adr55Check.Builder.nEL_C Risch.TB.nEL
/-- **TB-D5 (v3, H2). The fuel, computed from the input:** one pass plus one restart per exp
position (a tower rescale), per log position (a split) and per exp position (a re-basing of the
constants). TB-S12: sufficient on in-class SF inputs. -/
def fuelOf_C (e : ExprK K₀) : ℕ := (2 * nEL e + 1) * (nE e + 1)

example : @Adr55Check.Builder.fuelOf_C = @Risch.TB.fuelOf := by pin_def Adr55Check.Builder.fuelOf_C Risch.TB.fuelOf
/-- **TB-D8 (v3, R1).** The shapes of a subterm's value that the SF class tracks: `P` symbol-free;
`S` symbol-free plus a constant; `F` a constant times symbol-free; `C` an `x`-free value with an
exp or log (a symbol source); `T` anything else. -/
inductive SFc_C where
  | P | S | F | C | T
  deriving DecidableEq

#same_inductive Adr55Check.Builder.SFc_C Risch.TB.SFc
/-- `x` does not occur. -/
def xFreeE_C : ExprK K₀ → Bool
  | .x => false
  | .cst _ => true
  | .add a b | .mul a b => xFreeE a && xFreeE b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => xFreeE a

example : @Adr55Check.Builder.xFreeE_C = @Risch.TB.xFreeE := by pin_def Adr55Check.Builder.xFreeE_C Risch.TB.xFreeE
/-- An exp or a log occurs. -/
def hasELE_C : ExprK K₀ → Bool
  | .x | .cst _ => false
  | .add a b | .mul a b => hasELE a || hasELE b
  | .neg a | .inv a | .zpow a _ => hasELE a
  | .exp _ | .log _ => true

example : @Adr55Check.Builder.hasELE_C = @Risch.TB.hasELE := by pin_def Adr55Check.Builder.hasELE_C Risch.TB.hasELE
/-- **TB-D8 (v3, R1). The SF shape of each subterm**, computed on the input alone: an abstract
interpretation of where the constant symbols can go. An `x`-free subterm with an exp or log is a
symbol source (`C`); an exp's value is `F` (its argument's constant part becomes a factor); a log's is
`S` (a shift); sums keep `P`/`S`, products keep `P`/`F`, and `S` times an `x`-free **symbol-free**
(`P`) factor stays `S` (v4, re-review H-B: `S × C` is `T`, so `x^{log 3} = exp(log 3 · log x)` and
`exp((x + log 2)·log 3)` are outside: `(p + c)·c′` has the symbol `c′` in its derivative).
The second component: every exp's argument is `P`, `S` or `C` (its derivative is symbol-free) and
every log's argument is `P`, `F` or `C` (its log-derivative is symbol-free). -/
def sfShape_C : ExprK K₀ → SFc × Bool
  | .x => (.P, true)
  | .cst _ => (.P, true)
  | e@(.add a b) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a; let (cb, ob) := sfShape b
    (if ca = .P ∧ cb = .P then .P
     else if (ca = .P ∨ ca = .S ∨ ca = .C) ∧ (cb = .P ∨ cb = .S ∨ cb = .C) then .S else .T, oa && ob)
  | e@(.mul a b) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a; let (cb, ob) := sfShape b
    (if ca = .P ∧ cb = .P then .P
     else if (ca = .P ∨ ca = .F ∨ ca = .C) ∧ (cb = .P ∨ cb = .F ∨ cb = .C) then .F
     else if (ca = .S ∧ cb = .P ∧ xFreeE b) ∨ (cb = .S ∧ ca = .P ∧ xFreeE a) then .S
     else .T, oa && ob)
  | e@(.neg a) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else sfShape a
  | e@(.inv a) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a
    (if ca = .P then .P else if ca = .F then .F else if ca = .C then .C else .T, oa)
  | e@(.zpow a _) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a
    (if ca = .P then .P else if ca = .F then .F else if ca = .C then .C else .T, oa)
  | e@(.exp a) =>
    if xFreeE e then (.C, true) else
    let (ca, oa) := sfShape a
    (.F, oa && (ca = .P || ca = .S || ca = .C))
  | e@(.log a) =>
    if xFreeE e then (.C, true) else
    let (ca, oa) := sfShape a
    (.S, oa && (ca = .P || ca = .F || ca = .C))

example : @Adr55Check.Builder.sfShape_C = @Risch.TB.sfShape := by pin_def Adr55Check.Builder.sfShape_C Risch.TB.sfShape
/-- **TB-D8 (v3, R1; v4). The class: `sfIn`, a decidable subclass of SF**, decided on the input
alone (no run, producer or oracle): no constant symbol can reach a generator's derivation. It is a
strict subclass (re-review M-1): `exp(exp x)`, `log(log x)`, `exp(x + eˣ)` build symbol-free but are
outside it (an exp's value is always `F`, a log's always `S`); widening it is a recorded follow-up.
TB-S8 and TB-S12 assume it; TB-S8a states that the builder's tower is then symbol-free. -/
def sfIn_C (e₀ : ExprK K₀) : Bool := (sfShape e₀).2

example : @Adr55Check.Builder.sfIn_C = @Risch.TB.sfIn := by pin_def Adr55Check.Builder.sfIn_C Risch.TB.sfIn
/-- **TB-D5 (v5, re-review of v4 H-1). One pass of pass 1 and its restart decision**: the outcome
(`inl`: finished or refused), or a restart (`inr`) with the new choices (TB-S12's measure `charged`
grows, `passes` counts), whether it was a tower restart, and the state reached. -/
def loopStep_C (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (rn : BRun K)
    (tw : Bool) : (BR K₀ K × BRun K × Bool) ⊕ (BRun K × Bool × BSt K₀ K) :=
  -- (stage 2, the lead 2026-11-27, option 2) a restart must charge a nonempty list of pairs, new
  -- and pairwise distinct; otherwise the run refuses `outOfScope "repeat"` (TB-S12a by
  -- construction; on in-class inputs TB-S8 shows it never happens)
  let fresh (new : List (ℕ × ℕ)) : Bool :=
    !new.isEmpty && new.all (fun kp => !rn.charged.contains kp) && decide new.Nodup
  match bpass cf rn sub sub0 [] [] (some []) with
  | .rescale upd p b =>
    if !fresh [(0, p)] then .inl (.fail (.outOfScope "repeat") b, rn, tw) else
    let sc := mergeScale (rn.scale, rn.lc) upd
    let rn' : BRun K := { rn with scale := sc.1, lc := sc.2 }
    -- (known debt 27, the restart alternative) a new epoch: the re-basing charges are cleared
    let rn'' : BRun K := { rn' with charged := (rn.charged.filter (·.1 ≠ 1)) ++ [(0, p)] }
    .inr ({ rn'' with passes := rn.passes + 1 }, true, b)
  | .rescaleS ps b =>
    if !fresh (ps.map ((2, ·))) then .inl (.fail (.outOfScope "repeat") b, rn, tw) else
    let rn' : BRun K := { rn with splitAt := rn.splitAt ++ ps }
    let rn'' : BRun K := { rn' with charged := (rn.charged.filter (·.1 ≠ 1)) ++ ps.map ((2, ·)) }
    .inr ({ rn'' with passes := rn.passes + 1 }, tw, b)
  | .rescaleE upd p b =>
    if !fresh [(1, p)] then .inl (.fail (.outOfScope "repeat") b, rn, tw) else
    let rn' : BRun K := { rn with ediv := mergeE rn.ediv upd }
    let rn'' : BRun K := { rn' with charged := rn.charged ++ [(1, p)] }
    .inr ({ rn'' with passes := rn.passes + 1 }, tw, b)
  | r => .inl (r, rn, tw)

example : @Adr55Check.Builder.loopStep_C = @Risch.TB.loopStep := by pin_def Adr55Check.Builder.loopStep_C Risch.TB.loopStep
/-- **TB-D5 (v4).** Pass 1 with its restarts (tower rescale/rebase; splits; the exp constants'
basis), at most `fuel` passes. Returns the outcome (a refusal carries the last state reached: the
trace is total), the choices (with TB-S12's measure `charged` and the passes used), and whether a
tower restart happened. Fuel exhaustion refuses `outOfScope` (v3, decision 3). (v4, re-review H-A)
No cap on the exp constants' exponent: their powers are computed by repeated squaring
(`npowB`, `zpowB`), and the number of re-basings is bounded by the fuel. -/
def loopA_C (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ℕ → BRun K → Bool → BSt K₀ K → BR K₀ K × BRun K × Bool
  | 0, rn, tw, last => (.fail (.outOfScope "fuel") last, rn, tw)
  | fuel + 1, rn, tw, _ =>
    match loopStep cf sub sub0 rn tw with
    | .inl r => r
    | .inr (rn', tw', b) => loopA cf sub sub0 fuel rn' tw' b

example : @Adr55Check.Builder.loopA_C = @Risch.TB.loopA := by pin_def Adr55Check.Builder.loopA_C Risch.TB.loopA
/-- **(v5, re-review of v4 H-1)** The choices pass 1 reaches from `{}` by restarts (`loopStep`'s
`inr` steps). TB-S12a is stated on them. -/
inductive Reached_C (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) : BRun K → Prop
  | init : Reached_C cf sub sub0 {}
  | step {rn rn' : BRun K} {tw tw' : Bool} {b : BSt K₀ K} : Reached_C cf sub sub0 rn →
      loopStep cf sub sub0 rn tw = .inr (rn', tw', b) → Reached_C cf sub sub0 rn'

#same_inductive Adr55Check.Builder.Reached_C Risch.TB.Reached
/-- **(stage 2, the lead 2026-11-27) The fallback.** The first candidate that passes `repOfC`, with
the number of candidates skipped (`i` counts from the call); `internal` only if every candidate
fails, with the first failure's reason. -/
def pickC_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) :
    List (RepCertC K₀ K) → ℕ → Option String → Except RefuseC (RepCertC K₀ K) × ℕ
  | [], i, m => (.error (.internal s!"checker: {m.getD ""}"), i)
  | c :: cs, i, m =>
    match repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c with
    | .ok _ => (.ok c, i)
    | .error m' => pickC cf e₀ cs (i + 1) (m <|> some m')

example : @Adr55Check.Builder.pickC_C = @Risch.TB.pickC := by pin_def Adr55Check.Builder.pickC_C Risch.TB.pickC
open CompPoly CPolynomial in
/-- Every coefficient in `K` of a level element (numerators and denominators, through the levels). -/
def coeffsF_C : (n : ℕ) → LvlK K n → List K
  | 0, v => (List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff
  | n + 1, v => ((List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff).flatMap (coeffsF n)

example : @Adr55Check.Builder.coeffsF_C = @Risch.TB.coeffsF := by pin_def Adr55Check.Builder.coeffsF_C Risch.TB.coeffsF
/-- **(v2, measurement)** A computable reading of SF on a trace: every coefficient of every `wⱼ` has
a checked preimage under `ι` (`back`). The reach measurement compares it with `sfIn`. -/
def sfB_C (cf : BCfg K₀ K) (b : BSt K₀ K) : Bool :=
  (List.finRange b.s.n).all fun j => (coeffsF b.s.n (b.s.T.w j)).all fun c => (cf.ops.back c).isSome

example : @Adr55Check.Builder.sfB_C = @Risch.TB.sfB := by pin_def Adr55Check.Builder.sfB_C Risch.TB.sfB
/-- **ADR 0063 S2-D4 (v3, the lead 2026-12-10, options (A) and (A′)). The loop of `noLedgerB`**:
pass 1's restart chain from the given choices for at most the given number of passes; every pass must
end with an empty ledger and no witness generator among its annotations; `false` if the chain does
not end within the bound. -/
def noLedgerGo_C (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ℕ → BRun K → Bool → Bool
  | 0, _, _ => false
  | f + 1, rn, tw =>
    (let b := match bpass cf rn sub sub0 [] [] (some []) with
      | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b
     b.L.isEmpty && !(b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false)) &&
    (match loopStep cf sub sub0 rn tw with
      | .inl _ => true
      | .inr (rn', tw', _) => noLedgerGo cf sub sub0 f rn' tw')

example : @Adr55Check.Builder.noLedgerGo_C = @Risch.TB.noLedgerGo := by pin_def Adr55Check.Builder.noLedgerGo_C Risch.TB.noLedgerGo

/-- **ADR 0063 S2-D4 (v3). A computable sufficient check that pass 1 introduces no constant symbol
and no witness generator**: every pass of pass 1, from `{}` and every restart, ends with an empty
ledger (so no symbol occurs in any value) and pushes no witness generator, within `fuelOf e₀ + 1`
passes. Untrusted helper; its spec is what counts. -/
def noLedgerB_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Bool :=
  noLedgerGo cf (e₀.mapC cf.ι).subterms e₀.subterms (fuelOf e₀ + 1) {} false

example : @Adr55Check.Builder.noLedgerB_C = @Risch.TB.noLedgerB := by pin_def Adr55Check.Builder.noLedgerB_C Risch.TB.noLedgerB

/-- **ADR 0063 S4-D2c (signed off 2026-12-11). The loop of `noWitB`**: `noLedgerGo` without the
empty-ledger test. -/
def noWitGo_C (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ℕ → BRun K → Bool → Bool
  | 0, _, _ => false
  | f + 1, rn, tw =>
    (let b := match bpass cf rn sub sub0 [] [] (some []) with
      | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b
     !(b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false)) &&
    (match loopStep cf sub sub0 rn tw with
      | .inl _ => true
      | .inr (rn', tw', _) => noWitGo cf sub sub0 f rn' tw')

example : @Adr55Check.Builder.noWitGo_C = @Risch.TB.noWitGo := by pin_def Adr55Check.Builder.noWitGo_C Risch.TB.noWitGo

/-- **ADR 0063 S4-D2c (signed off 2026-12-11). A computable sufficient check that pass 1 pushes no
witness generator**, within `fuelOf e₀ + 1` passes. Untrusted helper; its spec (S4-S7) is what
counts. -/
def noWitB_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Bool :=
  noWitGo cf (e₀.mapC cf.ι).subterms e₀.subterms (fuelOf e₀ + 1) {} false

example : @Adr55Check.Builder.noWitB_C = @Risch.TB.noWitB := by pin_def Adr55Check.Builder.noWitB_C Risch.TB.noWitB

/-- **(ADR 0063 step 2)** The state a pass outcome carries (every outcome carries one: the trace is
total). Equal to `Sup.BR.st`; stated here so that `Interface.lean` can use it. -/
def BR.st_C : BR K₀ K → BSt K₀ K
  | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b

example : @Adr55Check.Builder.BR.st_C = @Risch.TB.BR.st := by pin_def Adr55Check.Builder.BR.st_C Risch.TB.BR.st

/-- **TB-D5 (v3). The builder with its trace.** Pass 1 with its restarts (`fuelOf e₀` passes); if
it met log constants, pass 2 with the shifts that absorb them (pass 1's ledger kept); pass 2's
certificate when its mirror gives a descent, else pass 1's; the result re-checked by `repOfC`, with
(stage 2) the fallback `pickC` (pass 2's, then pass 1's, then pass 1's without its descent; the
third component counts the candidates skipped). The trace is pass 1's last state (finished, refused or out of fuel): total
(v3, H2). It is a measurement output only: no statement reads it (v3: SF is `sfIn`, on the input). -/
def buildCT_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) :
    Except RefuseC (RepCertC K₀ K) × BSt K₀ K × ℕ :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  -- (stage 2, the lead 2026-11-27) the candidates are re-checked in order and the first that
  -- passes `repOfC` is returned, with the number of candidates skipped (`0`: no fallback); the
  -- refusal is `internal` only if every candidate fails (its reason is the first candidate's)
  let pick (cs : List (RepCertC K₀ K)) := pickC cf e₀ cs 0 none
  match loopA cf sub sub0 (fuelOf e₀) {} false BSt.init with
  | (.fail w b, _, _) =>
    -- (v5, review of v4 L-2) `rootOverLog` is claimed only on `sfIn` inputs; (ADR 0063 S4-D7, the
    -- lead's decision 3, keyed on `noWitB`; step 2's guard was keyed on `noLedgerB`) or on runs whose
    -- pass 1 pushes no witness generator; otherwise `outOfScope` (the `notFree` ADR's N4).
    -- (stage 2b, the lead 2026-11-28, option (A′)) a formal-zero refusal (`undefined`) after a
    -- witness generator answers `outOfScope`, claiming nothing, on every input (decided by the run,
    -- like `"repeat"`: TB-S8 shows it never happens on in-class inputs)
    (.error (if w = .rootOverLog ∧ sfIn e₀ = false ∧ noWitB cf e₀ = false then
        .outOfScope "witness generator in pass 1"
      else if w = .undefined ∧
        b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
        .outOfScope "undefined after a witness generator"
      else w), b, 0)
  | (.rescale _ _ b, _, _) | (.rescaleE _ _ b, _, _) | (.rescaleS _ b, _, _) =>
    (.error (.internal "rescale"), b, 0)
  | (.go b1, rn, _) =>
    let c1 := b1.cert cf sub
    let c1' : RepCertC K₀ K := { c1 with descent := none }
    let r := if b1.ev = [] then pick [c1, c1'] else
      match bpass cf { rn with shift := shiftsOf cf b1, charged := [] } sub sub0 b1.L b1.epos
          (b1.m0.map (·.2.2)) with
      | .go b2 =>
        let c2 := b2.cert cf sub
        -- (ADR 0063 D1(a), the lead 2026-12-11) pass 2's certificate only when it carries no
        -- witness generator, else pass 1's
        if c2.descent.isSome && !(c2.visit.any fun pa => match pa.2 with | .genW .. => true | _ => false)
        then pick [c2, c1, c1'] else pick [c1, c1']
      | _ => pick [c1, c1']
    (r.1, b1, r.2)

example : @Adr55Check.Builder.buildCT_C = @Risch.TB.buildCT := by pin_def Adr55Check.Builder.buildCT_C Risch.TB.buildCT
/-- **TB-D5 (v2). The builder.** -/
def buildC_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Except RefuseC (RepCertC K₀ K) := (buildCT cf e₀).1

example : @Adr55Check.Builder.buildC_C = @Risch.TB.buildC := by pin_def Adr55Check.Builder.buildC_C Risch.TB.buildC
/-- **(v4, re-review L-1; measurement)** The passes pass 1 used, and TB-S12's measure. -/
def passesC_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : ℕ × ℕ :=
  let rn := (loopA cf (e₀.mapC cf.ι).subterms e₀.subterms (fuelOf e₀) {} false BSt.init).2.1
  (rn.passes, rn.charged.length)

example : @Adr55Check.Builder.passesC_C = @Risch.TB.passesC := by pin_def Adr55Check.Builder.passesC_C Risch.TB.passesC
/-- **TB-D5 (v3). The trace** (total; a measurement output). -/
def traceC_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : BSt K₀ K := (buildCT cf e₀).2.1

example : @Adr55Check.Builder.traceC_C = @Risch.TB.traceC := by pin_def Adr55Check.Builder.traceC_C Risch.TB.traceC
/-- (stage 2) The candidates skipped by the fallback (`0`: none; a measurement output). -/
def fallbackC_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : ℕ := (buildCT cf e₀).2.2

example : @Adr55Check.Builder.fallbackC_C = @Risch.TB.fallbackC := by pin_def Adr55Check.Builder.fallbackC_C Risch.TB.fallbackC
/-- **TB-D5 (v2). The ledger-freedom check** (decision: symbols avoid every known relation): the log
entries' arguments are certified independent one by one (`logIndep`), and the exponents (the exp
entries' `a`, the log entries' `c·σᵢ`) are `ℚ`-independent (`spanQS`, exact). -/
def ledgerFreeB_C (cf : BCfg K₀ K) (L : List (LedgerE K)) : Bool :=
  let bs := L.filterMap fun e => match e with | .logK _ _ bb _ => some bb | _ => none
  let as := L.map (·.a cf.σ)
  (List.range bs.length).all (fun i => cf.ops.logIndep (bs.take i) (bs.getD i 0)) &&
    (List.range as.length).all fun i =>
      let pre := as.take i
      (spanQS (k := 0) (fun j : Fin pre.length => LvlK.cst 0 (pre.get j))
        (LvlK.cst 0 (as.getD i 0))).isNone

example : @Adr55Check.Builder.ledgerFreeB_C = @Risch.TB.ledgerFreeB := by pin_def Adr55Check.Builder.ledgerFreeB_C Risch.TB.ledgerFreeB
end Builder

end Adr55Check.Builder

/-! ## Definitions of `Risch/TB/Interface.lean`, pinned -/

/-!
# ADR 0055: the run, what an answer means, the class, the configuration over `FQ k` and the interface `TowerBuilderFQ` (TB-D6–TB-D8)

Moved verbatim from the signed-off draft `notes/decisions/0055-draft/signed/Draft.lean` (lines 1187–1591).
-/

namespace Adr55Check.Interface
open Risch.TB
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

/-! ## TB-D6: the run -/

section Run

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D6 (v2).** The certificate has a witness generator. -/
def RepCertC.hasW_C (c : RepCertC K₀ K) : Bool :=
  c.visit.any fun pa => match pa.2 with | .genW .. => true | _ => false

example : @Adr55Check.Interface.RepCertC.hasW_C = @Risch.TB.RepCertC.hasW := by pin_def Adr55Check.Interface.RepCertC.hasW_C Risch.TB.RepCertC.hasW
/-- **TB-D6.** The run's data: the inclusion, the builder's configuration. -/
structure RunC_C (K₀ K : Type) [Field K₀] [Field K] where
  cf : BCfg K₀ K

#same_inductive Adr55Check.Interface.RunC_C Risch.TB.RunC
/-- **TB-D6.** The answer. -/
inductive ResultC_C (e₀ : ExprK K₀) (R : RunC K₀ K) where
  /-- ADR 0044's run answered (conservativity: tried first, unchanged). -/
  | viaP (r : ParamResult e₀)
  /-- The symbols cancelled: S2's run on the tower and top value over `K₀` (a log tower). -/
  | ranAbs (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
      (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  /-- Not absorbed: S2's run over `K'`, the remaining symbols generic parameters (decision 1 (b)). -/
  | ranGen (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- **(v3, H3)** A checked certificate with a witness generator: claims nothing (the later ADR
  realizes witnesses in an extension `L' ⊇ L` and transfers both answers down). -/
  | withW (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  /-- **(v3, decision 6)** No descent and a ledger not certified free (`ledgerFreeB`): `ranGen`'s
  hypothesis would be known false or unknown, so this claims nothing. -/
  | notFree (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  /-- A checked representation with an exp step: S2b's (ADR 0051). Claims nothing yet. -/
  | toS2b (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  | refused (why : RefuseC)
  /-- The builder's certificate failed the checker (claims nothing). -/
  | unchecked (m : String)

#same_inductive Adr55Check.Interface.ResultC_C Risch.TB.ResultC
/-- **TB-D6 (v3). The run.** ADR 0044's run first (`buildS`); on its refusal, the tower builder; a
witness certificate claims nothing (H3); without a descent, `ranGen` only with a certified-free
ledger (decision 6). -/
def integrateC_C (R : RunC K₀ K) (e₀ : ExprK K₀) : ResultC e₀ R :=
  match integrateP buildS e₀ with
  | .ran c o h hL r => .viaP (.ran c o h hL r)
  | .refused _ =>
    let e := e₀.mapC R.cf.ι
    match buildC R.cf e₀ with
    | .error w => .refused w
    | .ok c =>
      match h : repOfC R.cf.ι R.cf.J R.cf.σ e c with
      | .error m => .unchecked m
      | .ok o =>
        if c.hasW then .withW c o h else
        match hd : o.descent with
        | some (T₀, top₀) =>
          if logTowerB T₀ then .ranAbs c o h T₀ top₀ hd (rischK₀ PD checkTowerS T₀ top₀)
          else .toS2b c o h
        | none =>
          if !ledgerFreeB R.cf o.ledger then .notFree c o h
          else if logTowerB o.T then .ranGen c o h hd (rischK₀ PD checkTowerS o.T o.top)
          else .toS2b c o h

example : @Adr55Check.Interface.integrateC_C = @Risch.TB.integrateC := by pin_def Adr55Check.Interface.integrateC_C Risch.TB.integrateC
end Run


/-! ## TB-D7: what an answer means -/

section Meaning

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **TB-D7.** A reading of `K'` agrees with the ledger: each entry's `E(a) = b` holds. -/
def LedgerConsistent_C (σ : List K) (Lg : List (LedgerE K)) (κ' : K →+* C) (S : ExpLog L) : Prop :=
  ∀ ent ∈ Lg, algebraMap C L (κ' (ent.a σ)) ∈ S.A ∧ match ent with
    | .logK _ _ _ true => S.E (2 * algebraMap C L (κ' (ent.a σ))) = algebraMap C L (κ' (ent.b σ)) ^ 2
    | _ => S.E (algebraMap C L (κ' (ent.a σ))) = algebraMap C L (κ' (ent.b σ))

example : @Adr55Check.Interface.LedgerConsistent_C = @Risch.TB.LedgerConsistent := by pin_def Adr55Check.Interface.LedgerConsistent_C Risch.TB.LedgerConsistent
/-- **TB-D7.** The ledger's data lie in `K₀` and, read by `κ`, each `log` entry's `b` lies in
`S.P` (its log is defined). -/
def LedgerDefined_C (ι : K₀ → K) (Lg : List (LedgerE K)) (κ : K₀ →+* C) (S : ExpLog L) : Prop :=
  ∀ ent ∈ Lg, match ent with
    | .logK _ c b ab => ∃ c₀ b₀, ι c₀ = c ∧ ι b₀ = b ∧ κ c₀ ≠ 0 ∧
        (if ab then algebraMap C L (κ b₀) ^ 2 ∈ S.P else algebraMap C L (κ b₀) ∈ S.P)
    | .expK _ a => ∃ a₀, ι a₀ = a

example : @Adr55Check.Interface.LedgerDefined_C = @Risch.TB.LedgerDefined := by pin_def Adr55Check.Interface.LedgerDefined_C Risch.TB.LedgerDefined
/-- **TB-D7.** `s` are the symbols' values the ledger determines: `sᵢ = Lg b / c` for a `log`
entry, `sᵢ = E a` for an `exp` entry; a symbol with no entry is `0`. -/
def LedgerValues_C (ι : K₀ → K) (J : ℕ) (Lg : List (LedgerE K)) (κ : K₀ →+* C) (S : ExpLog L)
    (s : List C) : Prop :=
  s.length = J ∧ ∀ i < J, match Lg[i]? with
    | some (.logK _ c b ab) => ∀ c₀ b₀, ι c₀ = c → ι b₀ = b →
        if ab then 2 * algebraMap C L (κ c₀) * algebraMap C L (s.getD i 0) =
            S.Lg (algebraMap C L (κ b₀) ^ 2)
        else algebraMap C L (κ c₀) * algebraMap C L (s.getD i 0) = S.Lg (algebraMap C L (κ b₀))
    | some (.expK _ a) => ∀ a₀, ι a₀ = a → algebraMap C L (s.getD i 0) = S.E (algebraMap C L (κ a₀))
    | none => s.getD i 0 = 0

example : @Adr55Check.Interface.LedgerValues_C = @Risch.TB.LedgerValues := by pin_def Adr55Check.Interface.LedgerValues_C Risch.TB.LedgerValues
/-- **TB-D7 (v3, H1).** What a certificate needs of the structure's domain `A`, instead of v2's
`QDiv` (which no structure with the true exponential on constants satisfies: review H1). A
specialization `ψ` of the polynomials in the symbols over `K₀` (`κ` on `K₀`, `s` the symbols'
values) under which the certificate's shifts and the ledger's exponents lie in `A`, and `A` closed
under division by every scale `d` of the certificate's rescaled exp generators. ADR 0040's `cS r`
meets the last for every `d` (`Ac_div`, proved below) and the first at real parameter values
(TB-S7). -/
def CertInA_C (ι : K₀ → K) (σ : List K) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (κ : K₀ →+* C)
    (s : List C) (S : ExpLog L) : Prop :=
  ∃ ψ : Subring.closure (Set.range ι ∪ {y | y ∈ σ}) →+* C,
    (∀ c₀ (h : ι c₀ ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ})), ψ ⟨ι c₀, h⟩ = κ c₀) ∧
    (∀ i < σ.length, ∀ h : σ.getD i 0 ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ}),
      ψ ⟨σ.getD i 0, h⟩ = s.getD i 0) ∧
    (∀ y ∈ o.sh ++ o.ledger.map (·.a σ),
      ∃ h : y ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ}), algebraMap C L (ψ ⟨y, h⟩) ∈ S.A) ∧
    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)

example : @Adr55Check.Interface.CertInA_C = @Risch.TB.CertInA := by pin_def Adr55Check.Interface.CertInA_C Risch.TB.CertInA
/-- **TB-D7′ (ADR 0063 E3, option (i), signed off 2026-12-11). What a certificate needs of `A`, read
through `κ'`** on the whole field `K'`: `CertInA`'s clauses with `ψ` replaced by `κ'`. -/
def CertInAκ_C (σ : List K) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (κ' : K →+* C) (S : ExpLog L) :
    Prop :=
  (∀ y ∈ o.sh ++ o.ledger.map (·.a σ), algebraMap C L (κ' y) ∈ S.A) ∧
    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)

example : @Adr55Check.Interface.CertInAκ_C = @Risch.TB.CertInAκ := by pin_def Adr55Check.Interface.CertInAκ_C Risch.TB.CertInAκ
/-- The log entries' arguments `bᵢ` and the exp entries' exponents `aⱼ`. -/
def logBs_C (Lg : List (LedgerE K)) : List K :=
  Lg.filterMap fun e => match e with | .logK _ _ b _ => some b | _ => none

example : @Adr55Check.Interface.logBs_C = @Risch.TB.logBs := by pin_def Adr55Check.Interface.logBs_C Risch.TB.logBs
def expAs_C (Lg : List (LedgerE K)) : List K :=
  Lg.filterMap fun e => match e with | .expK _ a => some a | _ => none

example : @Adr55Check.Interface.expAs_C = @Risch.TB.expAs := by pin_def Adr55Check.Interface.expAs_C Risch.TB.expAs
/-- **TB-D7 (v2). A free ledger** (decision: symbols avoid every known relation): the log entries'
arguments are multiplicatively independent modulo `±1`, and the exponents (`c·σᵢ` for log
entries, `a` for exp entries) are `ℚ`-linearly independent in `K'`. -/
def LedgerFree_C (σ : List K) (Lg : List (LedgerE K)) : Prop :=
  (∀ m : Fin (logBs Lg).length → ℤ, (∏ i, (logBs Lg).get i ^ m i) ^ 2 = 1 → m = 0) ∧
  (∀ r : Fin (Lg.map (·.a σ)).length → ℚ, ∑ i, (r i : K) * (Lg.map (·.a σ)).get i = 0 → r = 0)

example : @Adr55Check.Interface.LedgerFree_C = @Risch.TB.LedgerFree := by pin_def Adr55Check.Interface.LedgerFree_C Risch.TB.LedgerFree
/-- **TB-D7.** The answer's claim. `κ` reads `K₀`; `κ'` reads `K'` (used by `ranGen` only). -/
def ResultC.Holds_C {e₀ : ExprK K₀} {R : RunC K₀ K} (κ : K₀ →+* C) (S : ExpLog L) (X : L) :
    ResultC e₀ R → Prop
  | .viaP r => r.Holds κ S X
  | .ranAbs _ _ _ T₀ _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK T₀
    | .unknown => True
  | .ranGen _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .withW .. | .notFree .. | .toS2b .. | .refused _ | .unchecked _ => True

example : @Adr55Check.Interface.ResultC.Holds_C = @Risch.TB.ResultC.Holds := by pin_def Adr55Check.Interface.ResultC.Holds_C Risch.TB.ResultC.Holds
/-- **TB-D7 (v3). The hypotheses an answer needs, per kind** (the statement says where): `ranAbs`
needs the ledger's data defined, the symbols' values, and `CertInA` (no `QDiv`, no `SpecDefined`: the
specialization is TB-S2a, proved from `Defined`); `ranGen` needs a reading `κ'` of `K'` extending `κ`
and consistent with the ledger (the symbols as generic parameters; the run gives `ranGen` only with
a certified-free ledger), and `CertInA` at `κ'`. -/
def ResultC.Hyp_C {e₀ : ExprK K₀} {R : RunC K₀ K} (κ : K₀ →+* C) (S : ExpLog L) :
    ResultC e₀ R → Prop
  | .ranAbs c o _ _ _ _ _ => LedgerDefined R.cf.ι o.ledger κ S ∧
      ∃ s, LedgerValues R.cf.ι R.cf.J o.ledger κ S s ∧ CertInA R.cf.ι R.cf.σ c o κ s S
  | .ranGen c o _ _ _ => ∃ κ' : K →+* C, (∀ c₀, κ' (R.cf.ι c₀) = κ c₀) ∧
      LedgerConsistent R.cf.σ o.ledger κ' S ∧ CertInA R.cf.ι R.cf.σ c o κ (R.cf.σ.map κ') S
  | _ => True

example : @Adr55Check.Interface.ResultC.Hyp_C = @Risch.TB.ResultC.Hyp := by pin_def Adr55Check.Interface.ResultC.Hyp_C Risch.TB.ResultC.Hyp
end Meaning

/-! ## TB-D8: the class (stated without the builder) and the interface -/

section Class

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D8 (v3, H1).** ADR 0040's model is the one the classes are stated in: `cS r` at a real
point, with real parameter values (`ValidC` was modelled on ADR 0053's `TanValid`, which has no
`QDiv`; review H1). -/
def RealK_C (κ : K₀ →+* ℂ) : Prop := ∀ c, (κ c).im = 0

example : @Adr55Check.Interface.RealK_C = @Risch.TB.RealK := by pin_def Adr55Check.Interface.RealK_C Risch.TB.RealK
open Risch.Analytic in
/-- **TB-D8 (v3).** Valid: defined in ADR 0040's `cS r` at a real point, for real parameter values. -/
def ValidC_C (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))

example : @Adr55Check.Interface.ValidC_C = @Risch.TB.ValidC := by pin_def Adr55Check.Interface.ValidC_C Risch.TB.ValidC
/-- **TB-D8.** The exp/log subterms form a transcendental chain **in post-order** (v3, review L4:
the class depends on the order of the subterms, as the builder does: `eˣ + e^{x/2}` is outside it,
`e^{x/2} + eˣ` inside): each exp or log subterm's value is in the field generated over the constants
by `X` and the earlier subterms' values, or transcendental over it (never algebraic of degree
`≥ 2`). -/
def ChainTrans_C {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    (σ' : K₀ →+* L) (S : ExpLog L) (X : L) (e₀ : ExprK K₀) : Prop :=
  ∀ p < e₀.subterms.length, (match e₀.subterms.getD p .x with
      | .exp _ | .log _ => True
      | _ => False) →
    let F := IntermediateField.adjoin C
      (insert X {y | ∃ q < p, y = (e₀.subterms.getD q .x).eval σ' S X})
    let v := (e₀.subterms.getD p .x).eval σ' S X
    IsAlgebraic F v → v ∈ F

example : @Adr55Check.Interface.ChainTrans_C = @Risch.TB.ChainTrans := by pin_def Adr55Check.Interface.ChainTrans_C Risch.TB.ChainTrans
open Risch.Analytic in
/-- **TB-D8 (v3). The transcendental class (post-order):** defined in `cS r` at real parameter
values, its exp/log subterms form a transcendental chain there. -/
def InTransClass_C (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀

example : @Adr55Check.Interface.InTransClass_C = @Risch.TB.InTransClass := by pin_def Adr55Check.Interface.InTransClass_C Risch.TB.InTransClass
end Class

/-! ## The configuration over `FQ k` (v2: `J` symbols, `J` the input's exp/log count) -/

/-- **TB-D8 (v2).** The symbols `σᵢ = c_{k+1+i}` of `FQ (k + J)`. -/
def symsFQ_C (k J : ℕ) : List (FQ (k + J)) :=
  (List.range J).map fun i => if h : k + 1 + i < k + J + 1 then FQ.fvar (k + J) ⟨k + 1 + i, h⟩ else 0

example : @Adr55Check.Interface.symsFQ_C = @Risch.TB.symsFQ := by pin_def Adr55Check.Interface.symsFQ_C Risch.TB.symsFQ
/-- **TB-D8 (v3, H4). A representative of `FQ`'s elements: an untrusted argument** of the run (every
use is checked, `FQ.mk r = x`), so `Risch/` needs no `@[implemented_by]` (ADR 0052 R2(a)). The
compiled one (`Quot.unquot`) lives with the runner and the tests, outside `Risch/`; every statement
holds for every representative. -/
abbrev FQRep_C := ∀ {n : ℕ}, FQ n → FQpair n

example : @Adr55Check.Interface.FQRep_C = @Risch.TB.FQRep := by pin_def Adr55Check.Interface.FQRep_C Risch.TB.FQRep
namespace FQOps

open Risch.TB.FQOps
open Risch.FF

/-- A checked representative. -/
def rep?_C (rep : FQRep) {k : ℕ} (x : FQ k) : Option (FQpair k) :=
  let r := rep x
  if FQ.mk r = x then some r else none

example : @Adr55Check.Interface.FQOps.rep?_C = @Risch.TB.FQOps.rep? := by pin_def Adr55Check.Interface.FQOps.rep?_C Risch.TB.FQOps.rep?
mutual
/-- Evaluation of a sparse polynomial at a rational point. -/
def evalSP_C (pt : ℕ → ℚ) : SP → ℚ
  | .c z => z
  | .p v ts => evalTs pt v ts
def evalTs_C (pt : ℕ → ℚ) (v : ℕ) : List (ℕ × SP) → ℚ
  | [] => 0
  | (d, a) :: ts => evalSP pt a * pt v ^ d + evalTs pt v ts
end

example : @Adr55Check.Interface.FQOps.evalSP_C = @Risch.TB.FQOps.evalSP := by pin_def Adr55Check.Interface.FQOps.evalSP_C Risch.TB.FQOps.evalSP
example : @Adr55Check.Interface.FQOps.evalTs_C = @Risch.TB.FQOps.evalTs := by pin_def Adr55Check.Interface.FQOps.evalTs_C Risch.TB.FQOps.evalTs
/-- The value of a checked representative at a point (`none` if its denominator vanishes). -/
def evalAt_C (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (x : FQ k) : Option ℚ := do
  let r ← rep? rep x
  let d := evalSP pt r.d.val
  if d = 0 then none else some (evalSP pt r.n.val / d)

example : @Adr55Check.Interface.FQOps.evalAt_C = @Risch.TB.FQOps.evalAt := by pin_def Adr55Check.Interface.FQOps.evalAt_C Risch.TB.FQOps.evalAt
/-- The points tried (two). -/
def points_C : List (ℕ → ℚ) := [fun i => (3 + 2 * i : ℚ), fun i => (7 + 5 * i : ℚ)]

example : @Adr55Check.Interface.FQOps.points_C = @Risch.TB.FQOps.points := by pin_def Adr55Check.Interface.FQOps.points_C Risch.TB.FQOps.points
/-- One refinement step of a list of naturals toward a coprime base: the first pair with a common
factor `g > 1` is replaced by `g`, `a/g`, `b/g` (ones dropped). -/
def refineStep_C (xs : List ℕ) : Option (List ℕ) :=
  let xs := xs.filter (· > 1)
  (List.range xs.length).findSome? fun i => (List.range xs.length).findSome? fun j =>
    if i < j then
      let a := xs.getD i 1; let b := xs.getD j 1; let g := Nat.gcd a b
      if g > 1 then
        some (((xs.eraseIdx j).eraseIdx i ++ [g, a / g, b / g]).filter (· > 1))
      else none
    else none

example : @Adr55Check.Interface.FQOps.refineStep_C = @Risch.TB.FQOps.refineStep := by pin_def Adr55Check.Interface.FQOps.refineStep_C Risch.TB.FQOps.refineStep
/-- A coprime base of the naturals `> 1` in `xs` (gcd refinement, fuel; untrusted: every use checks
the reconstruction). -/
def cbase_C : ℕ → List ℕ → List ℕ
  | 0, xs => xs.filter (· > 1)
  | fuel + 1, xs => match refineStep xs with
    | some ys => cbase fuel ys
    | none => (xs.filter (· > 1)).eraseDups

example : @Adr55Check.Interface.FQOps.cbase_C = @Risch.TB.FQOps.cbase := by pin_def Adr55Check.Interface.FQOps.cbase_C Risch.TB.FQOps.cbase
/-- The multiplicity of `f > 1` in `n ≥ 1`. -/
def multB_C : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, f, n => if f > 1 ∧ n > 0 ∧ n % f = 0 then multB fuel f (n / f) + 1 else 0

example : @Adr55Check.Interface.FQOps.multB_C = @Risch.TB.FQOps.multB := by pin_def Adr55Check.Interface.FQOps.multB_C Risch.TB.FQOps.multB
/-- Exponent vectors of nonzero rationals over a coprime base of their numerators and denominators
(signs dropped), as elements of `ℚ(x)` (`Σ eᵢ xⁱ`) so that `spanQS` decides their `ℚ`-span exactly;
`none` unless every rational is reconstructed exactly from its vector. -/
def expVecs_C (qs : List ℚ) : Option (List (LvlK ℚ 0)) :=
  let ns := qs.flatMap fun q => [q.num.natAbs, q.den]
  let ps := cbase (Nat.log 2 ns.prod + 1) ns
  let e (f n : ℕ) : ℕ := multB (Nat.log 2 n + 1) f n
  let ok := qs.all fun q =>
    (ps.map fun f => f ^ e f q.num.natAbs).prod = q.num.natAbs ∧
      (ps.map fun f => f ^ e f q.den).prod = q.den
  -- (amendment, the lead 2026-11-25, decision 2) the base is checked here, not assumed of `cbase`
  -- (whose fuel can run out): every element `> 1` and the elements pairwise coprime
  let cop := ps.all (· > 1) && decide (ps.Pairwise Nat.Coprime)
  if !(ok && cop) then none else
  some <| qs.map fun q => (ps.zipIdx.map fun pi =>
    LvlK.cst 0 ((((e pi.1 q.num.natAbs : ℤ) - (e pi.1 q.den : ℤ) : ℤ) : ℚ)) * LvlK.x 0 ^ pi.2).sum

example : @Adr55Check.Interface.FQOps.expVecs_C = @Risch.TB.FQOps.expVecs := by pin_def Adr55Check.Interface.FQOps.expVecs_C Risch.TB.FQOps.expVecs
/-- Independence of `bs ++ [κ]` certified at a point: every exponent vector outside the span of the
earlier ones (sound: TB-S10a). -/
def indepAt_C (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Bool :=
  match (bs ++ [κ]).mapM (evalAt rep pt) with
  | none => false
  | some qs =>
    if qs.any (· = 0) then false else
    match expVecs qs with
    | none => false
    | some vs =>
    (List.range vs.length).all fun i =>
      let pre := vs.take i
      (spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD i 0)).isNone

example : @Adr55Check.Interface.FQOps.indepAt_C = @Risch.TB.FQOps.indepAt := by pin_def Adr55Check.Interface.FQOps.indepAt_C Risch.TB.FQOps.indepAt
/-- A candidate relation `κ^N = ± Π bᵢ^{mᵢ}` from a point (checked by the builder). -/
def relAt_C (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) :
    Option (ℕ × List ℤ) := do
  let qs ← (bs ++ [κ]).mapM (evalAt rep pt)
  if qs.any (· = 0) then none else
  let vs ← expVecs qs
  let pre := vs.take bs.length
  let r ← spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)
  let N := denL r
  let m := (List.finRange pre.length).map fun j => ((N : ℚ) * r j).num
  if 0 < N ∧ npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2 then
    pure (N, m) else none

example : @Adr55Check.Interface.FQOps.relAt_C = @Risch.TB.FQOps.relAt := by pin_def Adr55Check.Interface.FQOps.relAt_C Risch.TB.FQOps.relAt
-- amendment S (ADR 0055 amendment S, from ADR 0051 v3.8): the searched point
/-- `ℕ → ℤ`, onto: `0, −1, 1, −2, 2, …` (amendment S, ADR 0051 v3.8). -/
def zz_C (n : ℕ) : ℚ := if n % 2 = 0 then ((n / 2 : ℕ) : ℚ) else -(((n + 1) / 2 : ℕ) : ℚ)

example : @Adr55Check.Interface.FQOps.zz_C = @Risch.TB.FQOps.zz := by pin_def Adr55Check.Interface.FQOps.zz_C Risch.TB.FQOps.zz
/-- The `i`-th component of `n` under iterated `Nat.unpair`. -/
def ptComp_C : ℕ → ℕ → ℕ
  | n, 0 => n.unpair.1
  | n, i + 1 => ptComp n.unpair.2 i

example : @Adr55Check.Interface.FQOps.ptComp_C = @Risch.TB.FQOps.ptComp := by pin_def Adr55Check.Interface.FQOps.ptComp_C Risch.TB.FQOps.ptComp
def ptEnum_C (n : ℕ) : ℕ → ℚ := fun i => zz (ptComp n i)

example : @Adr55Check.Interface.FQOps.ptEnum_C = @Risch.TB.FQOps.ptEnum := by pin_def Adr55Check.Interface.FQOps.ptEnum_C Risch.TB.FQOps.ptEnum
-- amendment S′ (the lead, 2026-12-01; from ADR 0051 v3.3, R-2): the per-entry stop condition
-- (`Risch/TB/Point.lean`, with the point layer above it, split from `Interface.lean`; merged ahead of
-- C-S9c and `searchPt`'s second stage, the lead 2026-12-03)
def outSpanAt_C (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Bool :=
  match (bs ++ [κ]).mapM (evalAt rep pt) with
  | none => false
  | some qs =>
    if qs.any (· = 0) then false else
    match expVecs qs with
    | none => false
    | some vs =>
      let pre := vs.take bs.length
      (spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)).isNone

example : @Adr55Check.Interface.FQOps.outSpanAt_C = @Risch.TB.FQOps.outSpanAt := by pin_def Adr55Check.Interface.FQOps.outSpanAt_C Risch.TB.FQOps.outSpanAt
def decEntry_C (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Bool :=
  outSpanAt rep pt bs κ || (relAt rep pt bs κ).isSome

example : @Adr55Check.Interface.FQOps.decEntry_C = @Risch.TB.FQOps.decEntry := by pin_def Adr55Check.Interface.FQOps.decEntry_C Risch.TB.FQOps.decEntry
def searchFuel_C : ℕ := 64

example : @Adr55Check.Interface.FQOps.searchFuel_C = @Risch.TB.FQOps.searchFuel := by pin_def Adr55Check.Interface.FQOps.searchFuel_C Risch.TB.FQOps.searchFuel
-- amendment S″ (the lead, 2026-12-08, option (b); ADR 0051 known debt 27 step 0): an untrusted stage of
-- points with every coordinate nonzero, before `Nat.find`; every use relies only on `decPt_spec`
def nzPrimes_C (c : ℕ) : List ℕ := ((List.range (20 * c + 30)).filter fun n => Nat.Prime n).take c

example : @Adr55Check.Interface.FQOps.nzPrimes_C = @Risch.TB.FQOps.nzPrimes := by pin_def Adr55Check.Interface.FQOps.nzPrimes_C Risch.TB.FQOps.nzPrimes
def nzPt_C (k j : ℕ) : ℕ → ℚ :=
  let ps := nzPrimes ((k + 1) * (j + 1))
  fun i => if i ≤ k then (if j % 2 = 0 then 1 else -1) * ((ps.getD ((k + 1) * j + i) 2 : ℕ) : ℚ)
    else 0

example : @Adr55Check.Interface.FQOps.nzPt_C = @Risch.TB.FQOps.nzPt := by pin_def Adr55Check.Interface.FQOps.nzPt_C Risch.TB.FQOps.nzPt
def nzFuel_C : ℕ := 16

example : @Adr55Check.Interface.FQOps.nzFuel_C = @Risch.TB.FQOps.nzFuel := by pin_def Adr55Check.Interface.FQOps.nzFuel_C Risch.TB.FQOps.nzFuel
def decPt_C (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome) : ℕ → ℚ :=
  match (List.range nzFuel).find? (fun j => decEntry rep (nzPt k j) bs κ) with
  | some j => nzPt k j
  | none => ptEnum (Nat.find (exists_decPt rep bs κ h))

example : @Adr55Check.Interface.FQOps.decPt_C = @Risch.TB.FQOps.decPt := by pin_def Adr55Check.Interface.FQOps.decPt_C Risch.TB.FQOps.decPt
def searchPt_C (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k) : Option (ℕ → ℚ) :=
  ((List.range searchFuel).findSome? fun n =>
    if indepAt rep (ptEnum n) bs κ || (relAt rep (ptEnum n) bs κ).isSome then some (ptEnum n)
    else none).orElse fun _ =>
  if h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome then
    some (decPt rep bs κ h)
  else none

example : @Adr55Check.Interface.FQOps.searchPt_C = @Risch.TB.FQOps.searchPt := by pin_def Adr55Check.Interface.FQOps.searchPt_C Risch.TB.FQOps.searchPt
def pointsFor_C (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k) : List (ℕ → ℚ) :=
  points ++ (searchPt rep bs κ).toList

example : @Adr55Check.Interface.FQOps.pointsFor_C = @Risch.TB.FQOps.pointsFor := by pin_def Adr55Check.Interface.FQOps.pointsFor_C Risch.TB.FQOps.pointsFor
/-- The variable of a symbol (its representative `c_v`). -/
def varOf_C (rep : FQRep) {k : ℕ} (x : FQ k) : Option ℕ :=
  match (rep x).n.val with
  | .p v [(1, .c 1)] => some v
  | _ => none

example : @Adr55Check.Interface.FQOps.varOf_C = @Risch.TB.FQOps.varOf := by pin_def Adr55Check.Interface.FQOps.varOf_C Risch.TB.FQOps.varOf
mutual
/-- The order of a sparse polynomial in variable `v` (coefficients have smaller variables). -/
def ordV_C (v : ℕ) : SP → ℕ
  | .c _ => 0
  | .p w ts => if w = v then ordD ts else if w < v then 0 else ordTs v ts
def ordD_C : List (ℕ × SP) → ℕ
  | [] => 0
  | [(d, _)] => d
  | (d, _) :: ts => min d (ordD ts)
def ordTs_C (v : ℕ) : List (ℕ × SP) → ℕ
  | [] => 0
  | [(_, a)] => ordV v a
  | (_, a) :: ts => min (ordV v a) (ordTs v ts)
end

example : @Adr55Check.Interface.FQOps.ordV_C = @Risch.TB.FQOps.ordV := by pin_def Adr55Check.Interface.FQOps.ordV_C Risch.TB.FQOps.ordV
example : @Adr55Check.Interface.FQOps.ordD_C = @Risch.TB.FQOps.ordD := by pin_def Adr55Check.Interface.FQOps.ordD_C Risch.TB.FQOps.ordD
example : @Adr55Check.Interface.FQOps.ordTs_C = @Risch.TB.FQOps.ordTs := by pin_def Adr55Check.Interface.FQOps.ordTs_C Risch.TB.FQOps.ordTs
/-- **(v3)** The FQ constant operations from a representative (untrusted proposers whose outputs
the builder checks; `logIndep` is a sound check for every representative, TB-S10a). -/
def opsFQ_C (rep : FQRep) (k J : ℕ) : ConstOps (FQ k) (FQ (k + J)) where
  back x := do
    let r ← rep? rep x
    if h : SP.wfB r.n.val = true ∧ SP.bdB (k + 1) r.n.val = true ∧ SP.wfB r.d.val = true ∧
        SP.bdB (k + 1) r.d.val = true then
      let y : FQ k := FQ.mk ⟨⟨r.n.val, SP.wfB_sound h.1, SP.bdB_sound h.2.1⟩,
        ⟨r.d.val, SP.wfB_sound h.2.2.1, SP.bdB_sound h.2.2.2⟩, r.hd⟩
      if FQL.liftFn J y = x then some y else none
    else none
  splitSym syms κ := do
    let r ← rep? rep κ
    let vs ← syms.mapM (varOf rep)
    let n : List ℤ := vs.map fun v => (ordV v r.n.val : ℤ) - (ordV v r.d.val : ℤ)
    pure (κ / ((syms.zip n).foldr (fun sn acc => zpowB sn.1 sn.2 * acc) 1), n)
  logRel bs κ := (points.findSome? fun pt => relAt rep pt bs κ).orElse fun _ =>
    (searchPt rep bs κ).bind fun pt => relAt rep pt bs κ
  logIndep bs κ := points.any (fun pt => indepAt rep pt bs κ) ||
    (searchPt rep bs κ).any fun pt => indepAt rep pt bs κ
  -- (known debt 27 step 1) the `j`-th symbol is the parameter `c_{k+1+j}`: `c_{k+1+j} ↦ c_{k+1+j}ᵈ`
  rebase j d x := if h : k + 1 + j < k + J + 1 then FQ.rebase ⟨k + 1 + j, h⟩ d x else x

example : @Adr55Check.Interface.FQOps.opsFQ_C = @Risch.TB.FQOps.opsFQ := by pin_def Adr55Check.Interface.FQOps.opsFQ_C Risch.TB.FQOps.opsFQ
end FQOps

/-- **TB-D8 (v3).** The run over `FQ k` with `J` symbols and a representative. -/
def cfFQ_C (rep : FQRep) (k J : ℕ) : BCfg (FQ k) (FQ (k + J)) :=
  ⟨FQL.liftFn J, J, symsFQ k J, FQOps.opsFQ rep k J⟩

example : @Adr55Check.Interface.cfFQ_C = @Risch.TB.cfFQ := by pin_def Adr55Check.Interface.cfFQ_C Risch.TB.cfFQ
section NoLedger

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **ADR 0063 S2-D2c (v3: the hypothesis, the lead 2026-12-10, options (A) and (A′)).** Every pass
of pass 1, from every restart choice `Reached` from `{}`, ends with an empty ledger and no witness
generator among its annotations. -/
def NoLedgerRun_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    (BR.st (bpass cf rn sub sub0 [] [] (some []))).L = [] ∧
    (BR.st (bpass cf rn sub sub0 [] [] (some []))).anns.all
      (fun pa => match pa.2 with | .genW .. => false | _ => true) = true

example : @Adr55Check.Interface.NoLedgerRun_C = @Risch.TB.NoLedgerRun := by pin_def Adr55Check.Interface.NoLedgerRun_C Risch.TB.NoLedgerRun

/-- **ADR 0063 S2-D2a.** A state's tower is symbol-free: every `wⱼ` is the image of a `K₀` element. -/
def SymFreeSt_C (cf : BCfg K₀ K) (b : BSt K₀ K) : Prop :=
  ∀ j : Fin b.s.n, ∃ w₀ : LvlK K₀ b.s.n, LvlK.mapF cf.ι b.s.n w₀ = b.s.T.w j

example : @Adr55Check.Interface.SymFreeSt_C = @Risch.TB.SymFreeSt := by pin_def Adr55Check.Interface.SymFreeSt_C Risch.TB.SymFreeSt

/-- **ADR 0063 S2-D2b.** Every pass of pass 1 from every reached choice ends in a symbol-free state. -/
def NoSymRun_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn → SymFreeSt cf (BR.st (bpass cf rn sub sub0 [] [] (some [])))

example : @Adr55Check.Interface.NoSymRun_C = @Risch.TB.NoSymRun := by pin_def Adr55Check.Interface.NoSymRun_C Risch.TB.NoSymRun

/-- **ADR 0063 S4-D2 (signed off 2026-12-11). No witness generator in pass 1**: every pass of
pass 1, from every restart choice `Reached` from `{}`, ends with no witness generator among its
annotations. `NoLedgerRun` without its empty-ledger half. -/
def NoWitRun_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    (BR.st (bpass cf rn sub sub0 [] [] (some []))).anns.all
      (fun pa => match pa.2 with | .genW .. => false | _ => true) = true

example : @Adr55Check.Interface.NoWitRun_C = @Risch.TB.NoWitRun := by pin_def Adr55Check.Interface.NoWitRun_C Risch.TB.NoWitRun

/-- **ADR 0063 (signed off 2026-12-11, with S4-D1h).** The symbols pass 1's ledgers use: the indices
of the entries of every reached pass. -/
def usedSyms_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Set ℕ :=
  {i | ∃ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn ∧
    ∃ ent ∈ (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L,
      ent.idx = i}

example : @Adr55Check.Interface.usedSyms_C = @Risch.TB.usedSyms := by pin_def Adr55Check.Interface.usedSyms_C Risch.TB.usedSyms

/-- **ADR 0063 S4-D1 (signed off 2026-12-11; internal). The run's ledger read at the actual
constants by one ring hom**: `κ` extends to `κ' : K →+* ℂ` (injective, since `K` is a field) under
which every reached pass-1 ledger is consistent in `cS r` (TB-D7's `LedgerConsistent`: each entry's
`E(a) = b`). -/
def IndepRun_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) (κ : K₀ →+* ℂ) (r : ℝ) : Prop :=
  ∃ κ' : K →+* ℂ, (∀ c₀, κ' (cf.ι c₀) = κ c₀) ∧
    ∀ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn →
      LedgerConsistent cf.σ
        (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L κ'
        (Risch.Analytic.cS r)

example : @Adr55Check.Interface.IndepRun_C = @Risch.TB.IndepRun := by pin_def Adr55Check.Interface.IndepRun_C Risch.TB.IndepRun

/-- **ADR 0063 S4-D1h (signed off 2026-12-11; the headlines' form, the lead's decision 2). The
ledger's constants are algebraically independent over `κ(K₀)`**: there are values `s` of the used
symbols, `AlgebraicIndependent` over the subfield `κ.fieldRange` of `ℂ`, such that every reading
`κ'` of `K` that extends `κ` and sends each used symbol to its value reads every reached pass-1
ledger consistently in `cS r`. (So `s` are the actual constants: `log 2`, `e`, `e^{κ c₀}`, ….) -/
def LedgerIndep_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) (κ : K₀ →+* ℂ) (r : ℝ) : Prop :=
  ∃ s : ℕ → ℂ, AlgebraicIndependent κ.fieldRange (fun i : usedSyms cf e₀ => s i) ∧
    ∀ κ' : K →+* ℂ, (∀ c₀, κ' (cf.ι c₀) = κ c₀) → (∀ i ∈ usedSyms cf e₀, κ' (cf.σ.getD i 0) = s i) →
      ∀ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn →
        LedgerConsistent cf.σ
          (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L κ'
          (Risch.Analytic.cS r)

example : @Adr55Check.Interface.LedgerIndep_C = @Risch.TB.LedgerIndep := by pin_def Adr55Check.Interface.LedgerIndep_C Risch.TB.LedgerIndep

end NoLedger

section Meaning4

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

open Risch.Analytic in
/-- **TB-D8 (v7; ADR 0063 S4-D6, signed off 2026-12-11: takes the run's configuration). What a
refusal claims.** `undefined`: `e₀` is defined in no `cS r` at real parameter values. `rootOverLog`:
wherever `e₀` is defined there **and the run is in step 4's class there** (`sfIn`, or an empty-ledger
witness-free pass 1, or a witness-free pass 1 whose ledger constants are independent), its post-order
chain is not transcendental. `outOfScope`: nothing (the fuel). `internal`: `False`. -/
def RefuseC.Meaning_C (cf : BCfg K₀ K) (e₀ : ExprK K₀) : RefuseC → Prop
  | .undefined => ¬ ValidC e₀
  | .rootOverLog => ∀ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ →
      e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
      (sfIn e₀ = true ∨ NoLedgerRun cf e₀ ∨ (NoWitRun cf e₀ ∧ LedgerIndep cf e₀ κ r)) →
      ¬ ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀
  | .outOfScope _ => True
  | .internal _ => False

example : @Adr55Check.Interface.RefuseC.Meaning_C = @Risch.TB.RefuseC.Meaning := by pin_def Adr55Check.Interface.RefuseC.Meaning_C Risch.TB.RefuseC.Meaning
end Meaning4

open Risch.Analytic in
/-- **ADR 0063 S4-D4 (signed off 2026-12-11). The transcendental class with independent ledger
constants**, for a representative `rep`: defined at real parameter values `κ`, transcendental chain
there, and the run's ledger constants independent over `κ(FQ k)` there (the same `κ`, `r`). -/
def InTransClassI_C {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  ∃ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ ∧
    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r

example : @Adr55Check.Interface.InTransClassI_C = @Risch.TB.InTransClassI := by pin_def Adr55Check.Interface.InTransClassI_C Risch.TB.InTransClassI

/-- **TB-D8 (v3).** The builder over `FQ k`, with as many symbols as the input has exp/log
subterms (decision 1), for a representative `rep` (untrusted, H4). -/
def buildFQ_C (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) :
    Except RefuseC (RepCertC (FQ k) (FQ (k + nEL e₀))) :=
  buildC (cfFQ rep k (nEL e₀)) e₀

example : @Adr55Check.Interface.buildFQ_C = @Risch.TB.buildFQ := by pin_def Adr55Check.Interface.buildFQ_C Risch.TB.buildFQ
open Risch.Analytic in
/-- **TB-D8 (v4). The interface over `FQ k`** (ADR 0052 decision 5): for every representative, the
certificates pass the checker; on `sfIn` inputs in the class the builder returns a certificate
(v4, re-review H-A: no run-decided escape; the builder that refuses everything is not an instance,
`0055-draft/v4/negctl/TrivialTB.lean`); refusals mean what they say; a certified-free ledger is free.
This completeness is the **builder's** (a tower is built). Answer-level completeness is S2b's: on
`sfIn` inputs the run may still claim nothing (`withW` for witness certificates, as CE2; `notFree`;
`toS2b` for exp towers; re-review M-2). -/
structure TowerBuilderFQ_C (k : ℕ) where
  build : FQRep → (e₀ : ExprK (FQ k)) → Except RefuseC (RepCertC (FQ k) (FQ (k + nEL e₀)))
  checked : ∀ rep e₀ c, build rep e₀ = .ok c →
    ∃ o, repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o
  complete : ∀ rep e₀ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ →
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ →
    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨
      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) →
    ∃ c, build rep e₀ = .ok c
  refused_meaning : ∀ rep e₀ why, build rep e₀ = .error why → why.Meaning (cfFQ rep k (nEL e₀)) e₀
  ledger_free : ∀ rep e₀ c, build rep e₀ = .ok c →
    ledgerFreeB (cfFQ rep k (nEL e₀)) c.ledger = true → LedgerFree (symsFQ k (nEL e₀)) c.ledger

#same_inductive Adr55Check.Interface.TowerBuilderFQ_C Risch.TB.TowerBuilderFQ
end Adr55Check.Interface

/-! ## Known debt 27 step 1 (ADR 0051; for sign-off): a lawful re-basing

`ConstOps.rebase` is untrusted. Every lemma that uses it assumes `RebaseLawful`, which is pinned
here with the statement that the configuration over `FQ` satisfies it. -/

namespace Adr55Check.Rebase

open Risch Risch.FF Risch.TB

/-- **(known debt 27 step 1) A lawful re-basing.** -/
structure RebaseLawful_C {K₀ K : Type} [Field K₀] [Field K] (cf : BCfg K₀ K) : Prop where
  /-- each `rebase j d` is a ring hom -/
  hom : ∀ j d, ∃ f : K →+* K, ⇑f = cf.ops.rebase j d
  /-- and injective -/
  inj : ∀ j d, Function.Injective (cf.ops.rebase j d)
  /-- `σⱼ ↦ σⱼᵈ` -/
  self : ∀ j d, j < cf.σ.length → 0 < d → cf.ops.rebase j d (cf.σ.getD j 0) = cf.σ.getD j 0 ^ d
  /-- the other symbols are fixed -/
  other : ∀ i j d, i < cf.σ.length → j < cf.σ.length → i ≠ j →
    cf.ops.rebase j d (cf.σ.getD i 0) = cf.σ.getD i 0
  /-- the image of `ι` is fixed -/
  fixι : ∀ j d (x : K₀), j < cf.σ.length → cf.ops.rebase j d (cf.ι x) = cf.ι x

#same_inductive Adr55Check.Rebase.RebaseLawful_C Risch.TB.RebaseLawful

theorem rebaseLawful_cfFQ (rep : FQRep) (k J : ℕ) : RebaseLawful (cfFQ rep k J) := by
  first | exact _root_.Risch.TB.rebaseLawful_cfFQ rep k J
#same_type Adr55Check.Rebase.rebaseLawful_cfFQ _root_.Risch.TB.rebaseLawful_cfFQ
#same_binders Adr55Check.Rebase.rebaseLawful_cfFQ _root_.Risch.TB.rebaseLawful_cfFQ

end Adr55Check.Rebase
