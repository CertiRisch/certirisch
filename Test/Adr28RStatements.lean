import Risch.Route.Run4

/-!
# ADR 0028 amendment R's signed-off statements, machine-checked against the repository

Amendment R (routing G0X into the user-facing run; signed off 2026-11-15 as draft v2, Appendix A):
the statements RR5–RR14, each restated verbatim (docstring and statement, as signed off) and proved
by the repository lemma of the same name in `Risch/Route/Run4.lean`, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADRs 0024 and 0028). If a
repository statement drifts from its signed-off text, this file stops compiling. Docstrings are
not compared.

The definitions RR1–RR4 are pinned by review L-2's three `rfl` examples at the end: a changed body
of `Routed4.Holds` (RR3) or `Routed4.verdict` (RR4) makes one of them fail to elaborate.

Negative control: `scripts/test_adr28R_statements.py` (including the review's C5/C6: RR3's `g0x`
or `base` case replaced by `True`). Generated from Appendix A by `~/scratch/adr28r/stmt/gen.py`;
edit by hand only with a signed-off amendment.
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

namespace Risch.Route.Adr28RStatements

open Risch Risch.Build Risch.NLM Risch.Route
open scoped Differential

/-- **RR5 (conservativity).** Where `routeExpr3` has a verdict, the extended run is `routeExpr3`'s
answer. **Proved.** -/
theorem routeExpr4_base_of_verdict (pr : Producers) (pr2 : Producers2) (e : Expr) {b : Bool}
    (h : (routeExpr3 pr pr2 e).verdict = some b) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  apply _root_.Risch.Route.routeExpr4_base_of_verdict <;> assumption

example : type_of% @routeExpr4_base_of_verdict = type_of% @_root_.Risch.Route.routeExpr4_base_of_verdict := rfl
#same_binders routeExpr4_base_of_verdict _root_.Risch.Route.routeExpr4_base_of_verdict

/-- **RR6 (no answer lost, no flip).** A verdict of `routeExpr3` is `routeExpr4`'s. **Proved.** -/
theorem routeExpr4_verdict_of (pr : Producers) (pr2 : Producers2) (e : Expr) (b : Bool)
    (h : (routeExpr3 pr pr2 e).verdict = some b) : (routeExpr4 pr pr2 e).verdict = some b := by
  apply _root_.Risch.Route.routeExpr4_verdict_of <;> assumption

example : type_of% @routeExpr4_verdict_of = type_of% @_root_.Risch.Route.routeExpr4_verdict_of := rfl
#same_binders routeExpr4_verdict_of _root_.Risch.Route.routeExpr4_verdict_of

/-- **RR7 (where it acts).** Where `routeExpr3` has no verdict and `runG0X` refuses, the extended
run is `routeExpr3`'s answer. **Proved.** -/
theorem routeExpr4_base_of_refused (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : (routeExpr3 pr pr2 e).verdict = none) {msg : String} (hr : runG0X e = .refused msg) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  apply _root_.Risch.Route.routeExpr4_base_of_refused <;> assumption

example : type_of% @routeExpr4_base_of_refused = type_of% @_root_.Risch.Route.routeExpr4_base_of_refused := rfl
#same_binders routeExpr4_base_of_refused _root_.Risch.Route.routeExpr4_base_of_refused

/-- **RR8 (provenance, rule 9c).** A `g0x` answer is `runG0X e`, computed from `e` alone, after
`routeExpr3` had no verdict; never a refusal. **Proved.** -/
theorem routeExpr4_g0x (pr : Producers) (pr2 : Producers2) (e : Expr) (r : G0XResult e)
    (h : routeExpr4 pr pr2 e = .g0x r) :
    (routeExpr3 pr pr2 e).verdict = none ∧ r = runG0X e ∧ ∀ msg, r ≠ .refused msg := by
  apply _root_.Risch.Route.routeExpr4_g0x <;> assumption

example : type_of% @routeExpr4_g0x = type_of% @_root_.Risch.Route.routeExpr4_g0x := rfl
#same_binders routeExpr4_g0x _root_.Risch.Route.routeExpr4_g0x

section Sound

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **RR9 (soundness).** Under E2E's hypotheses every answer of the extended run holds (RR3): ADR
0024's W8a on `base`, ADR 0028's X-S7 on `g0x`. **Proved.** -/
theorem routeExpr4_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr4 pr pr2 e).Holds C S X := by
  apply _root_.Risch.Route.routeExpr4_sound <;> assumption

example : type_of% @routeExpr4_sound.{u} = type_of% @_root_.Risch.Route.routeExpr4_sound.{u} := rfl
#same_binders routeExpr4_sound _root_.Risch.Route.routeExpr4_sound

/-- **RR10 (W8b's form).** A `true` verdict is an elementary integral (any constants). **Proved.** -/
theorem routeExpr4_integral (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr4 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  exact _root_.Risch.Route.routeExpr4_integral pr pr2 e hconst hC S X hX hgen hdef h

example : type_of% @routeExpr4_integral.{u} = type_of% @_root_.Risch.Route.routeExpr4_integral.{u} := rfl
#same_binders routeExpr4_integral _root_.Risch.Route.routeExpr4_integral

/-- **RR11 (W8c's form).** A `false` verdict that holds means no elementary integral. **Proved.** -/
theorem verdict4_false_holds {e : Expr} {S : ExpLog L} {X : L} (r : Routed4 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  exact _root_.Risch.Route.verdict4_false_holds (C := C) r h hH

example : type_of% @verdict4_false_holds.{u} = type_of% @_root_.Risch.Route.verdict4_false_holds.{u} := rfl
#same_binders verdict4_false_holds _root_.Risch.Route.verdict4_false_holds

end Sound

/-- **RR12 (W8d's form, no flip).** No `true`/`false` pair from two runs (any producers) on one
`e` with a model of E2E's hypotheses; with RR6, also a `routeExpr3` run against a `routeExpr4`
run. **Proved.** (Its `hmod` on the 16 G0X entries: ADR 0030's follow-up F5.) -/
theorem routed4_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr4 pr pr2 e).verdict = some true ∧ (routeExpr4 pr' pr2' e).verdict = some false) := by
  apply _root_.Risch.Route.routed4_no_flip <;> assumption

example : type_of% @routed4_no_flip = type_of% @_root_.Risch.Route.routed4_no_flip := rfl
#same_binders routed4_no_flip _root_.Risch.Route.routed4_no_flip

/-- **RR13 (review L-3).** On an input in G0X, neither of ADR 0014/0017's radical problems exists:
`toG0X` forces one radicand `a·e^{qx} + b` with `b` non-constant (`notPowerGuard`), so `toXY`'s
radical branch meets a bare `x` (`toLvl0 none` fails) and `toXYk` needs a rational radicand.
*Stated; proof at stage R1.* -/
theorem toG0X_toXY {e : Expr} {P : G0XProblem} (h : toG0X e = some P) :
    toXY e = none ∧ toXYk e = none := by
  apply _root_.Risch.Route.toG0X_toXY <;> assumption

example : type_of% @toG0X_toXY = type_of% @_root_.Risch.Route.toG0X_toXY := rfl
#same_binders toG0X_toXY _root_.Risch.Route.toG0X_toXY

/-- **RR14 (the corollary).** On an input in G0X, `routeExpr4` does not depend on the producers:
every producer call of `routeExpr`, `routeExpr2`, `routeExpr3` sits behind `toXY`/`toXYk`.
*Stated; proof at stage R1.* -/
theorem routeExpr4_producers {e : Expr} {P : G0XProblem} (h : toG0X e = some P)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    routeExpr4 pr pr2 e = routeExpr4 pr' pr2' e := by
  apply _root_.Risch.Route.routeExpr4_producers <;> assumption

example : type_of% @routeExpr4_producers = type_of% @_root_.Risch.Route.routeExpr4_producers := rfl
#same_binders routeExpr4_producers _root_.Risch.Route.routeExpr4_producers

/-- **RR15 (amendment R2: the allowlist).** A `g0x` answer replaces exactly a checked
`report rootOverLog` of `routeExpr3`: never a report of another kind (`undefined` among them),
`unknown` with cited questions, `invalidTower` or `failed`. **Proved.** -/
theorem routeExpr4_g0x_trigger (pr : Producers) (pr2 : Producers2) (e : Expr) (r : G0XResult e)
    (h : routeExpr4 pr pr2 e = .g0x r) :
    ∃ w o h, routeExpr3 pr pr2 e = .base (.base (.direct (.report w o h))) ∧
      o.kind = .rootOverLog := by
  apply _root_.Risch.Route.routeExpr4_g0x_trigger <;> assumption

example : type_of% @routeExpr4_g0x_trigger = type_of% @_root_.Risch.Route.routeExpr4_g0x_trigger := rfl
#same_binders routeExpr4_g0x_trigger _root_.Risch.Route.routeExpr4_g0x_trigger

/-- **RR16 (amendment R2).** Wherever the trigger does not hold, the extended run is
`routeExpr3`'s answer. **Proved.** -/
theorem routeExpr4_base_of_not_trigger (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : g0xTrigger (routeExpr3 pr pr2 e) = false) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  apply _root_.Risch.Route.routeExpr4_base_of_not_trigger <;> assumption

example : type_of% @routeExpr4_base_of_not_trigger =
    type_of% @_root_.Risch.Route.routeExpr4_base_of_not_trigger := rfl
#same_binders routeExpr4_base_of_not_trigger _root_.Risch.Route.routeExpr4_base_of_not_trigger

/-- **RR17 (amendment R2, RR16's case of ADR 0031 R's H-1).** A checked `undefined` report of
`routeExpr3` is kept. **Proved.** -/
theorem routeExpr4_base_of_undefined (pr : Producers) (pr2 : Producers2) (e : Expr)
    {w : ReportCert} {o : ReportOut} {h : checkReport e w = .ok o}
    (h3 : routeExpr3 pr pr2 e = .base (.base (.direct (.report w o h))))
    (hk : o.kind = .undefined) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  apply _root_.Risch.Route.routeExpr4_base_of_undefined <;> assumption

example : type_of% @routeExpr4_base_of_undefined =
    type_of% @_root_.Risch.Route.routeExpr4_base_of_undefined := rfl
#same_binders routeExpr4_base_of_undefined _root_.Risch.Route.routeExpr4_base_of_undefined

end Risch.Route.Adr28RStatements

/-! ## Review L-2: RR3 and RR4 pinned by `rfl` -/

namespace Risch.Route.Adr28RPins

open Risch.Build Risch.NLM Risch.Route

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

example {e : Expr} (S : ExpLog L) (X : L) (r : G0XResult e) :
    (Routed4.g0x r).Holds C S X = r.Holds C S X := rfl
example {e : Expr} (S : ExpLog L) (X : L) (r : Routed3 e) :
    (Routed4.base r).Holds C S X = r.Holds C S X := rfl
example {e : Expr} (r : Routed3 e) : (Routed4.base r).verdict = r.verdict := rfl

/-! Amendment R2: RR2′ (the run) and the allowlist pinned by `rfl` -/

example {e : Expr} (w : ReportCert) (o : ReportOut) (h : checkReport e w = .ok o) :
    g0xTrigger (Routed3.base (.base (.direct (.report w o h)))) = (o.kind == .rootOverLog) := rfl
example (pr : Producers) (pr2 : Producers2) (e : Expr) :
    routeExpr4 pr pr2 e =
      if g0xTrigger (routeExpr3 pr pr2 e) then
        (match runG0X e with
         | .refused _ => .base (routeExpr3 pr pr2 e)
         | r => .g0x r)
      else .base (routeExpr3 pr pr2 e) := rfl

end Risch.Route.Adr28RPins

