import Risch.Build.EndToEnd
import Risch.Build.Parse

/-!
# ADR 0008's signed-off statements, machine-checked against the repository

The statements of ADR 0008 (signed off 2026-11-09, v3; Appendix A, "Statements for sign-off"),
each copied verbatim from Appendix A with its section variables, proved by the repository lemma
of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as
ADRs 0006/0007/0014's checks). If a repository statement drifts from its signed-off text, this
file stops compiling. Negative control: `scripts/test_adr8_statements.py`. Docstrings are not
compared; the definitions (D1–D8) are not restated here.
-/

universe u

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

open Risch
open scoped Differential

namespace Risch.Test.Adr8Statements

open Risch.Build

namespace ExpLog

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L)

-- E_zero: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem E_zero : S.E 0 = 1 := by
  exact _root_.Risch.Build.ExpLog.E_zero (S := S)

example : type_of% @E_zero.{u} = type_of% @_root_.Risch.Build.ExpLog.E_zero.{u} := rfl
#same_binders E_zero _root_.Risch.Build.ExpLog.E_zero

-- Lg_mul: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem Lg_mul {p q : L} (hp : p ∈ S.P) (hq : q ∈ S.P) : S.Lg (p * q) = S.Lg p + S.Lg q := by
  exact _root_.Risch.Build.ExpLog.Lg_mul (p := p) (q := q) (hp := hp) (hq := hq) (S := S)

example : type_of% @Lg_mul.{u} = type_of% @_root_.Risch.Build.ExpLog.Lg_mul.{u} := rfl
#same_binders Lg_mul _root_.Risch.Build.ExpLog.Lg_mul

-- deriv_Lg: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem deriv_Lg {p : L} (hp : p ∈ S.P) : (S.Lg p)′ = p′ / p := by
  exact _root_.Risch.Build.ExpLog.deriv_Lg (p := p) (hp := hp) (S := S)

example : type_of% @deriv_Lg.{u} = type_of% @_root_.Risch.Build.ExpLog.deriv_Lg.{u} := rfl
#same_binders deriv_Lg _root_.Risch.Build.ExpLog.deriv_Lg

-- expLog_nonempty: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem expLog_nonempty (L : Type u) [Field L] [Differential L] : Nonempty (ExpLog L) := by
  exact _root_.Risch.Build.ExpLog.expLog_nonempty (L := L)

example : type_of% @expLog_nonempty.{u} = type_of% @_root_.Risch.Build.ExpLog.expLog_nonempty.{u} := rfl
#same_binders expLog_nonempty _root_.Risch.Build.ExpLog.expLog_nonempty

-- E_neg_mul: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem E_neg_mul {a : L} (ha : a ∈ S.A) : S.E (-a) * S.E a = 1 := by
  exact _root_.Risch.Build.ExpLog.E_neg_mul (a := a) (ha := ha) (S := S)

example : type_of% @E_neg_mul.{u} = type_of% @_root_.Risch.Build.ExpLog.E_neg_mul.{u} := rfl
#same_binders E_neg_mul _root_.Risch.Build.ExpLog.E_neg_mul

-- div_mem_P: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem div_mem_P {p q : L} (hp : p ∈ S.P) (hq : q ∈ S.P) : p / q ∈ S.P := by
  exact _root_.Risch.Build.ExpLog.div_mem_P (p := p) (q := q) (hp := hp) (hq := hq) (S := S)

example : type_of% @div_mem_P.{u} = type_of% @_root_.Risch.Build.ExpLog.div_mem_P.{u} := rfl
#same_binders div_mem_P _root_.Risch.Build.ExpLog.div_mem_P

-- neg_one_not_mem_P: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem neg_one_not_mem_P [CharZero L] : (-1 : L) ∉ S.P := by
  exact _root_.Risch.Build.ExpLog.neg_one_not_mem_P (S := S)

example : type_of% @neg_one_not_mem_P.{u} = type_of% @_root_.Risch.Build.ExpLog.neg_one_not_mem_P.{u} := rfl
#same_binders neg_one_not_mem_P _root_.Risch.Build.ExpLog.neg_one_not_mem_P

end ExpLog

namespace Expr

variable {L : Type u} [Field L] [Differential L]

-- defined_iff: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem defined_iff (S : ExpLog L) (X : L) (e : Expr) :
    e.Defined S X ↔ ∀ s ∈ e.subterms, s.LocalOK S X := by
  exact _root_.Risch.Build.Expr.defined_iff (S := S) (X := X) (e := e)

example : type_of% @defined_iff.{u} = type_of% @_root_.Risch.Build.Expr.defined_iff.{u} := rfl
#same_binders defined_iff _root_.Risch.Build.Expr.defined_iff

-- defined_iff_conditions: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem defined_iff_conditions (S : ExpLog L) (X : L) (e : Expr) :
    e.Defined S X ↔ ∀ c ∈ e.conditions, c.Holds S X := by
  exact _root_.Risch.Build.Expr.defined_iff_conditions (S := S) (X := X) (e := e)

example : type_of% @defined_iff_conditions.{u} = type_of% @_root_.Risch.Build.Expr.defined_iff_conditions.{u} := rfl
#same_binders defined_iff_conditions _root_.Risch.Build.Expr.defined_iff_conditions

end Expr

section

variable {L : Type u} [Field L] [Differential L]

-- exists_base: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem exists_base [CharZero L] (X : L) (hX : X′ = 1) :
    ∃ φ : Lvl 0 →+* L, (∀ a, φ ((Tower.base : Tower 0).D a) = (φ a)′) ∧ φ (Lvl.x 0) = X := by
  exact _root_.Risch.Build.exists_base (X := X) (hX := hX)

example : type_of% @exists_base.{u} = type_of% @_root_.Risch.Build.exists_base.{u} := rfl
#same_binders exists_base _root_.Risch.Build.exists_base

-- no_hom_charP: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem no_hom_charP {F : Type u} [Field F] (p : ℕ) [CharP F p] (hp : p ≠ 0) (φ : Lvl 0 →+* F) :
    False := by
  exact _root_.Risch.Build.no_hom_charP (F := F) (p := p) (hp := hp) (φ := φ)

example : type_of% @no_hom_charP.{u} = type_of% @_root_.Risch.Build.no_hom_charP.{u} := rfl
#same_binders no_hom_charP _root_.Risch.Build.no_hom_charP

-- extend_step: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem extend_step {k : ℕ} (T : Tower k) (s : Step k) (hT : IsRegularTower (T.snoc s))
    (φ : Lvl k →+* L) (hφ : ∀ a, φ (T.D a) = (φ a)′) (y : L) (hy : StepLaw T φ s y) :
    ∃ ψ : Lvl (k + 1) →+* L, (∀ a, ψ ((T.snoc s).D a) = (ψ a)′) ∧
      (∀ a, ψ (Lvl.up a) = φ a) ∧ ψ (Lvl.t k) = y := by
  exact _root_.Risch.Build.extend_step (k := k) (T := T) (s := s) (hT := hT) (φ := φ) (hφ := hφ) (y := y) (hy := hy)

example : type_of% @extend_step.{u} = type_of% @_root_.Risch.Build.extend_step.{u} := rfl
#same_binders extend_step _root_.Risch.Build.extend_step

-- repOf_sound: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem repOf_sound [CharZero L] (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    IsRegularTower o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined S X →
      ∃ φ : Lvl o.n →+* L, IsRep e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval S X := by
  exact _root_.Risch.Build.repOf_sound (e := e) (c := c) (o := o) (h := h)

example : type_of% @repOf_sound.{u} = type_of% @_root_.Risch.Build.repOf_sound.{u} := rfl
#same_binders repOf_sound _root_.Risch.Build.repOf_sound

-- report_undefined: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem report_undefined [CharZero L] (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) (hk : o.kind = .undefined) (S : ExpLog L) (X : L)
    (hX : X′ = 1) : ¬ e.Defined S X := by
  exact _root_.Risch.Build.report_undefined (e := e) (w := w) (o := o) (h := h) (hk := hk) (S := S) (X := X) (hX := hX)

example : type_of% @report_undefined.{u} = type_of% @_root_.Risch.Build.report_undefined.{u} := rfl
#same_binders report_undefined _root_.Risch.Build.report_undefined

-- report_sound: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem report_sound [CharZero L] (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) : IsRegularTower o.T ∧
    ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined S X → o.Holds e w.rep S X := by
  exact _root_.Risch.Build.report_sound (e := e) (w := w) (o := o) (h := h)

example : type_of% @report_sound.{u} = type_of% @_root_.Risch.Build.report_sound.{u} := rfl
#same_binders report_sound _root_.Risch.Build.report_sound

-- log_add_log_neg_undefined: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem log_add_log_neg_undefined [CharZero L] (S : ExpLog L) (u : Expr) (X : L) :
    ¬ (Expr.add (.log u) (.log (.neg u))).Defined S X := by
  exact _root_.Risch.Build.log_add_log_neg_undefined (S := S) (u := u) (X := X)

example : type_of% @log_add_log_neg_undefined.{u} = type_of% @_root_.Risch.Build.log_add_log_neg_undefined.{u} := rfl
#same_binders log_add_log_neg_undefined _root_.Risch.Build.log_add_log_neg_undefined

-- log_neg_one_undefined: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem log_neg_one_undefined [CharZero L] (S : ExpLog L) (X : L) :
    ¬ (Expr.log (.rat (-1))).Defined S X := by
  exact _root_.Risch.Build.log_neg_one_undefined (S := S) (X := X)

example : type_of% @log_neg_one_undefined.{u} = type_of% @_root_.Risch.Build.log_neg_one_undefined.{u} := rfl
#same_binders log_neg_one_undefined _root_.Risch.Build.log_neg_one_undefined

-- logConst_ne_zero: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem logConst_ne_zero [CharZero L] (S : ExpLog L) {c : L} (hc : c ∈ S.A) {κ : ℚ} (hκ : κ ≠ 1)
    (hE : S.E c = κ) : c ≠ 0 := by
  exact _root_.Risch.Build.logConst_ne_zero (S := S) (c := c) (hc := hc) (κ := κ) (hκ := hκ) (hE := hE)

example : type_of% @logConst_ne_zero.{u} = type_of% @_root_.Risch.Build.logConst_ne_zero.{u} := rfl
#same_binders logConst_ne_zero _root_.Risch.Build.logConst_ne_zero

-- integrateExpr_ran: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem integrateExpr_ran (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (r : RischResult o.T o.top) (hr : integrateExpr e = .ran c o h r) : r = risch o.T o.top := by
  exact _root_.Risch.Build.integrateExpr_ran (e := e) (c := c) (o := o) (h := h) (r := r) (hr := hr)

example : type_of% @integrateExpr_ran = type_of% @_root_.Risch.Build.integrateExpr_ran := rfl
#same_binders integrateExpr_ran _root_.Risch.Build.integrateExpr_ran

-- integrateExpr_ran_build: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem integrateExpr_ran_build (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (r : RischResult o.T o.top) (hr : integrateExpr e = .ran c o h r) : build e = .rep c := by
  exact _root_.Risch.Build.integrateExpr_ran_build (e := e) (c := c) (o := o) (h := h) (r := r) (hr := hr)

example : type_of% @integrateExpr_ran_build = type_of% @_root_.Risch.Build.integrateExpr_ran_build := rfl
#same_binders integrateExpr_ran_build _root_.Risch.Build.integrateExpr_ran_build

-- integrateExpr_report_build: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem integrateExpr_report_build (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) (hr : integrateExpr e = .report w o h) : build e = .report w := by
  exact _root_.Risch.Build.integrateExpr_report_build (e := e) (w := w) (o := o) (h := h) (hr := hr)

example : type_of% @integrateExpr_report_build = type_of% @_root_.Risch.Build.integrateExpr_report_build := rfl
#same_binders integrateExpr_report_build _root_.Risch.Build.integrateExpr_report_build

-- build_rep_order: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem build_rep_order (e : Expr) (c : RepCert) (hb : build e = .rep c) :
    c.visit.map Prod.fst = visitOrder e := by
  exact _root_.Risch.Build.build_rep_order (e := e) (c := c) (hb := hb)

example : type_of% @build_rep_order = type_of% @_root_.Risch.Build.build_rep_order := rfl
#same_binders build_rep_order _root_.Risch.Build.build_rep_order

-- build_report_order: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem build_report_order (e : Expr) (w : ReportCert) (hb : build e = .report w) :
    ∃ rest, visitOrder e = w.visit.map Prod.fst ++ w.pos :: rest := by
  exact _root_.Risch.Build.build_report_order (e := e) (w := w) (hb := hb)

example : type_of% @build_report_order = type_of% @_root_.Risch.Build.build_report_order := rfl
#same_binders build_report_order _root_.Risch.Build.build_report_order

-- integrateExpr_ne_failed: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem integrateExpr_ne_failed (e : Expr) (m : String) : integrateExpr e ≠ .failed m := by
  exact _root_.Risch.Build.integrateExpr_ne_failed (e := e) (m := m)

example : type_of% @integrateExpr_ne_failed = type_of% @_root_.Risch.Build.integrateExpr_ne_failed := rfl
#same_binders integrateExpr_ne_failed _root_.Risch.Build.integrateExpr_ne_failed

-- ran_sound: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem ran_sound (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) {C : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (ExprResult.ran c o h (risch o.T o.top)).Holds S X := by
  exact _root_.Risch.Build.ran_sound (e := e) (c := c) (o := o) (h := h) (C := C) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @ran_sound.{u} = type_of% @_root_.Risch.Build.ran_sound.{u} := rfl
#same_binders ran_sound _root_.Risch.Build.ran_sound

-- integrateExpr_sound: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem integrateExpr_sound (e : Expr) {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (integrateExpr e).Holds S X := by
  exact _root_.Risch.Build.integrateExpr_sound (e := e) (C := C) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @integrateExpr_sound.{u} = type_of% @_root_.Risch.Build.integrateExpr_sound.{u} := rfl
#same_binders integrateExpr_sound _root_.Risch.Build.integrateExpr_sound

-- e2eModel: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem e2eModel (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  exact _root_.Risch.Build.e2eModel (e := e) (c := c) (o := o) (h := h)

example : type_of% @e2eModel = type_of% @_root_.Risch.Build.e2eModel := rfl
#same_binders e2eModel _root_.Risch.Build.e2eModel

-- ran_no_flip: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem ran_no_flip (e : Expr) (c₁ c₂ : RepCert) (o₁ o₂ : RepOut) (h₁ : repOf e c₁ = .ok o₁)
    (h₂ : repOf e c₂ = .ok o₂) (hi : ∃ a b, risch o₁.T o₁.top = .integral a b)
    (hn : risch o₂.T o₂.top = .notElementary) : False := by
  exact _root_.Risch.Build.ran_no_flip (e := e) (c₁ := c₁) (c₂ := c₂) (o₁ := o₁) (o₂ := o₂) (h₁ := h₁) (h₂ := h₂) (hi := hi) (hn := hn)

example : type_of% @ran_no_flip = type_of% @_root_.Risch.Build.ran_no_flip := rfl
#same_binders ran_no_flip _root_.Risch.Build.ran_no_flip

-- towerModel: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem towerModel (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    letI : Differential (Lvl o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (Lvl o.n), e.Defined S (Lvl.x o.n) ∧ e.eval S (Lvl.x o.n) = o.top := by
  exact _root_.Risch.Build.towerModel (e := e) (c := c) (o := o) (h := h)

example : type_of% @towerModel = type_of% @_root_.Risch.Build.towerModel := rfl
#same_binders towerModel _root_.Risch.Build.towerModel

-- logTwo_not_forced: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem logTwo_not_forced :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : CharZero L) (S : ExpLog L) (X : L),
      X′ = 1 ∧ (Expr.log (.mul (.rat 2) .x)).Defined S X ∧ (Expr.log .x).Defined S X ∧
      (Expr.log (.mul (.rat 2) .x)).eval S X ≠ (Expr.log .x).eval S X := by
  exact _root_.Risch.Build.logTwo_not_forced

example : type_of% @logTwo_not_forced = type_of% @_root_.Risch.Build.logTwo_not_forced := rfl
#same_binders logTwo_not_forced _root_.Risch.Build.logTwo_not_forced

end

section


-- logNegTwo_defined: text of ADR 0008 Appendix A (v3, signed off 2026-11-09)
theorem logNegTwo_defined :
    letI : Differential (Lvl 0) := ⟨(Tower.base : Tower 0).D⟩
    ∃ S : ExpLog (Lvl 0), (Lvl.x 0)′ = 1 ∧ (Expr.log (.rat (-2))).Defined S (Lvl.x 0) := by
  exact _root_.Risch.Build.logNegTwo_defined

example : type_of% @logNegTwo_defined = type_of% @_root_.Risch.Build.logNegTwo_defined := rfl
#same_binders logNegTwo_defined _root_.Risch.Build.logNegTwo_defined

end

end Risch.Test.Adr8Statements
