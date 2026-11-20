import Risch.Const.Biquadratic
import Risch.Const.F5K
import Risch.Const.Model
import Risch.Const.StageNoK

/-!
# ADR 0026's signed-off statements, machine-checked against the repository

The statements of ADR 0026 (signed off by the lead 2026-11-16, draft v2.1, Appendix A): the interval
layer's I-a–I-h″ (`Risch/Interval/`, stage S1) and KC1–KC8 (`Risch/Const/`, stages S2 and S3; KC5
and KC7 are body equations, not sign-off items, and are pinned too). Each copy is the signed-off
text, proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl`
and `#same_binders copy repo` (as ADR 0033's check). If a repository statement drifts from its
signed-off text, this file stops compiling. Negative control: `scripts/test_adr26_statements.py`.
Docstrings are not compared. Differences from Appendix A's text: none (the statements are copied
from `~/scratch/adr26/lean/Draft.lean`, the draft the re-review read, by script).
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

namespace Adr26Check

open Risch Risch.Build Risch.Interval Risch.Const
open scoped Differential

section Interval

-- ratI_mem (I-a): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem ratI_mem (q : ℚ) (prec : ℕ) : Mem q (ratI q prec) := by
  apply _root_.Risch.Interval.ratI_mem <;> assumption

example : type_of% @ratI_mem = type_of% @_root_.Risch.Interval.ratI_mem := rfl
#same_binders ratI_mem _root_.Risch.Interval.ratI_mem

-- invI_mem (I-b): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem invI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) : Mem x⁻¹ (invI prec I) := by
  apply _root_.Risch.Interval.invI_mem <;> assumption

example : type_of% @invI_mem = type_of% @_root_.Risch.Interval.invI_mem := rfl
#same_binders invI_mem _root_.Risch.Interval.invI_mem

-- expI_mem (I-c): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem expI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :
    Mem (Real.exp x) (expI prec I) := by
  apply _root_.Risch.Interval.expI_mem <;> assumption

example : type_of% @expI_mem = type_of% @_root_.Risch.Interval.expI_mem := rfl
#same_binders expI_mem _root_.Risch.Interval.expI_mem

-- logI_mem (I-d): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem logI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :
    Mem (Real.log x) (logI prec I) := by
  apply _root_.Risch.Interval.logI_mem <;> assumption

example : type_of% @logI_mem = type_of% @_root_.Risch.Interval.logI_mem := rfl
#same_binders logI_mem _root_.Risch.Interval.logI_mem

-- sqrtI_mem (I-e): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem sqrtI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :
    Mem (Real.sqrt x) (sqrtI prec I) := by
  apply _root_.Risch.Interval.sqrtI_mem <;> assumption

example : type_of% @sqrtI_mem = type_of% @_root_.Risch.Interval.sqrtI_mem := rfl
#same_binders sqrtI_mem _root_.Risch.Interval.sqrtI_mem

-- piI_mem (I-f): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem piI_mem (prec : ℕ) : Mem Real.pi (piI prec) := by
  apply _root_.Risch.Interval.piI_mem <;> assumption

example : type_of% @piI_mem = type_of% @_root_.Risch.Interval.piI_mem := rfl
#same_binders piI_mem _root_.Risch.Interval.piI_mem

-- evalIAt_mem (I-g): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem evalIAt_mem (prec : ℕ) {r : ℝ} {X : DI} (hr : Mem r X) (e : Expr) :
    Mem (realValAt r e) (evalIAt prec X e) := by
  apply _root_.Risch.Interval.evalIAt_mem <;> assumption

example : type_of% @evalIAt_mem = type_of% @_root_.Risch.Interval.evalIAt_mem := rfl
#same_binders evalIAt_mem _root_.Risch.Interval.evalIAt_mem

-- evalI_mem (I-g′): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem evalI_mem (prec : ℕ) (e : Expr) : Mem (realVal e) (evalI prec e) := by
  apply _root_.Risch.Interval.evalI_mem <;> assumption

example : type_of% @evalI_mem = type_of% @_root_.Risch.Interval.evalI_mem := rfl
#same_binders evalI_mem _root_.Risch.Interval.evalI_mem

-- nearI_mem (I-g″): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem nearI_mem (x₀ : ℚ) (prec : ℕ) {r : ℝ} (hr : |r - x₀| ≤ 1 / 2 ^ prec) :
    Mem r (nearI x₀ prec) := by
  apply _root_.Risch.Interval.nearI_mem <;> assumption

example : type_of% @nearI_mem = type_of% @_root_.Risch.Interval.nearI_mem := rfl
#same_binders nearI_mem _root_.Risch.Interval.nearI_mem

-- checkRealAt_sound (I-h): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem checkRealAt_sound {prec : ℕ} {X : DI} {r : ℝ} (hr : Mem r X) {c : Expr.Cond}
    (h : checkRealAt prec X c = true) : c.RealHoldsAt r := by
  apply _root_.Risch.Interval.checkRealAt_sound <;> assumption

example : type_of% @checkRealAt_sound = type_of% @_root_.Risch.Interval.checkRealAt_sound := rfl
#same_binders checkRealAt_sound _root_.Risch.Interval.checkRealAt_sound

-- checkReal_sound (I-h′): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem checkReal_sound {prec : ℕ} {c : Expr.Cond} (h : checkReal prec c = true) : c.RealHolds := by
  apply _root_.Risch.Interval.checkReal_sound <;> assumption

example : type_of% @checkReal_sound = type_of% @_root_.Risch.Interval.checkReal_sound := rfl
#same_binders checkReal_sound _root_.Risch.Interval.checkReal_sound

end Interval

section Const

variable {L : Type} [Field L] [Differential L]

-- walkC_sound (KC1): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem walkC_sound [CharZero L] (e : Expr) (vs : List (ℕ × Ann)) (s : St)
    (hw : walk e.subterms vs = .ok s) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined S X) :
    ∃ (A : Subring (Lvl s.n)) (ψ : A →+* L),
      (∀ a (ha : a ∈ A), ∃ hD : s.T.D a ∈ A, ψ ⟨s.T.D a, hD⟩ = (ψ ⟨a, ha⟩)′) ∧
      ∀ pv ∈ s.val, ∃ h : pv.2 ∈ A, ψ ⟨pv.2, h⟩ = (e.subterms.getD pv.1 .x).eval S X := by
  apply _root_.Risch.Const.walkC_sound <;> assumption

example : type_of% @walkC_sound = type_of% @_root_.Risch.Const.walkC_sound := rfl
#same_binders walkC_sound _root_.Risch.Const.walkC_sound

-- structOK_sound (KC2): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem structOK_sound [CharZero L] (S : ExpLog L) (X : L) (c : Expr.Cond)
    (h : structOK c = true) (hd : (condArg c).Defined S X) : c.Holds S X := by
  apply _root_.Risch.Const.structOK_sound <;> assumption

example : type_of% @structOK_sound = type_of% @_root_.Risch.Const.structOK_sound := rfl
#same_binders structOK_sound _root_.Risch.Const.structOK_sound

-- integrateC_sound (KC3): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem integrateC_sound [CharZero L] (e G : Expr) (x₀ : ℚ) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (he : e.Defined S X) : (integrateC e G x₀).Holds S X := by
  apply _root_.Risch.Const.integrateC_sound <;> assumption

example : type_of% @integrateC_sound = type_of% @_root_.Risch.Const.integrateC_sound := rfl
#same_binders integrateC_sound _root_.Risch.Const.integrateC_sound

-- integrateC_real (KC4): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem integrateC_real (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ cd ∈ sideConds e G .realOnly, cd.RealHolds := by
  apply _root_.Risch.Const.integrateC_real <;> assumption

example : type_of% @integrateC_real = type_of% @_root_.Risch.Const.integrateC_real := rfl
#same_binders integrateC_real _root_.Risch.Const.integrateC_real

-- integrateC_sample (KC8): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem integrateC_sample (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p → ∀ cd ∈ e.conditions ++ G.conditions, cd.RealHoldsAt r := by
  apply _root_.Risch.Const.integrateC_sample <;> assumption

example : type_of% @integrateC_sample = type_of% @_root_.Risch.Const.integrateC_sample := rfl
#same_binders integrateC_sample _root_.Risch.Const.integrateC_sample

-- integrateC_build (KC5): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem integrateC_build (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    buildC (Expr.add e G) = .rep c := by
  apply _root_.Risch.Const.integrateC_build <;> assumption

example : type_of% @integrateC_build = type_of% @_root_.Risch.Const.integrateC_build := rfl
#same_binders integrateC_build _root_.Risch.Const.integrateC_build

-- integrateC_nonvacuous (KC6): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem integrateC_nonvacuous (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    letI : Differential (Lvl s.n) := ⟨s.T.D⟩
    ∃ S : ExpLog (Lvl s.n), e.Defined S (Lvl.x s.n) ∧ G.Defined S (Lvl.x s.n) := by
  apply _root_.Risch.Const.integrateC_nonvacuous <;> assumption

example : type_of% @integrateC_nonvacuous = type_of% @_root_.Risch.Const.integrateC_nonvacuous := rfl
#same_binders integrateC_nonvacuous _root_.Risch.Const.integrateC_nonvacuous

-- buildC_rep_order (KC7): text of ADR 0026 Appendix A (signed off 2026-11-16)
theorem buildC_rep_order (e : Expr) (c : RepCert) (hb : buildC e = .rep c) :
    c.visit.map Prod.fst = visitOrderC e := by
  apply _root_.Risch.Const.buildC_rep_order <;> assumption

example : type_of% @buildC_rep_order = type_of% @_root_.Risch.Const.buildC_rep_order := rfl
#same_binders buildC_rep_order _root_.Risch.Const.buildC_rep_order

end Const

end Adr26Check
