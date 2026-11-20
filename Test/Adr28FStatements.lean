import Risch.NLM.EvenPart

/-!
# ADR 0028 amendment F's statements (draft, for sign-off), machine-checked against the repository

The statements of ADR 0028 amendment F (G0X's complete certificate; option (a), the lead,
2026-11-20; ADR 0011 amendment A's pattern): S-G0 `deriv_up_x`, S-G1a `certVal_baseInt_charZero`
(the review's M-1), S-G1 `G0XFull.val_baseInt`, S-G3
`G0XResult.holds_iff_holdsPre`, S-G7b `G0XResult.fullCert_val`, S-G7c
`G0XResult.fullCert_isSome_iff`. Each copy is the repository's text, proved by the repository
lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`
(as ADR 0042's check). X-S7, X-S9, X-S10 (restated over the amended X9) stay in
`Test/Adr28Statements.lean`, RR3 in `Test/Adr28RStatements.lean`.

**Body pins**: X9 as amended (D-G2) written out with `certVal C … (baseInt w)`, its other
clauses, the pre-amendment body `HoldsPre`, and D-G1 (`fullCert` per constructor, `G0XFull.val`),
each `Iff.rfl` or `rfl`, so a changed body fails to compile even when its type is unchanged.
**The signature**: X9 with `[CharZero C]`, compared with a copy by `rfl`.

Negative controls: `scripts/test_adr28F_statements.py`. Docstrings are not compared.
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
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

universe u

namespace Adr28FCheck

open Risch Risch.Build Risch.G0 Risch.NLM Risch.Hyp.EvenPart
open scoped Differential

/-! ## Body pins, each `Iff.rfl` or `rfl` -/

section Pins

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- X9 as amended (D-G2): the complete certificate's identity, `∫w` by `baseInt`.
example {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1)
    (c₀ : ℚ) (w : Lvl 0) :
    (G0XResult.integral P h v c₀ w).Holds C S X ↔
      (HasElementaryIntegral L (e.eval S X) ∧
      ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧
        (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
        (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
        e.eval S X = ρ P.F ∧
        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +
          certVal C (ρ.comp Lvl.up) (baseInt w)) := Iff.rfl
example {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (j : ℕ)
    (m : ℤ) :
    (G0XResult.notElementary P h j m).Holds C S X ↔
      ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := Iff.rfl
example {e : Expr} (S : ExpLog L) (X : L) (msg : String) :
    (G0XResult.refused (e := e) msg).Holds C S X ↔ True := Iff.rfl
-- X9 before amendment F (`HoldsPre`), verbatim.
example {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1)
    (c₀ : ℚ) (w : Lvl 0) :
    (G0XResult.integral P h v c₀ w).HoldsPre S X ↔
      (HasElementaryIntegral L (e.eval S X) ∧
      ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧
        (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
        (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
        e.eval S X = ρ P.F ∧
        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w)) :=
  Iff.rfl
example {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (j : ℕ)
    (m : ℤ) :
    (G0XResult.notElementary P h j m).HoldsPre S X ↔
      ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := Iff.rfl
-- D-G1.
example {e : Expr} (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    (G0XResult.integral P h v c₀ w).fullCert = some ⟨v, c₀, w, baseInt w⟩ := rfl
example {e : Expr} (P : G0XProblem) (h : toG0X e = some P) (j : ℕ) (m : ℤ) :
    (G0XResult.notElementary P h j m).fullCert = none := rfl
example {e : Expr} (msg : String) : (G0XResult.refused (e := e) msg).fullCert = none := rfl
example (ρ : Lvl 1 →+* L) (f : G0XFull) :
    G0XFull.val C ρ f = (ρ f.v)′ + (f.c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +
      certVal C (ρ.comp Lvl.up) f.base := rfl


end Pins

/-! ## The signature: X9 takes `[CharZero C]` (amendment F's signature change) -/

section Sigs

example : type_of% @G0XResult.Holds.{u} =
    ({L : Type u} → [Field L] → [Differential L] → {e : Expr} → (C : Type u) → [Field C] →
      [CharZero C] → [Algebra C L] → ExpLog L → L → G0XResult e → Prop) := rfl
example : type_of% @G0XResult.HoldsPre.{u} =
    ({L : Type u} → [Field L] → [Differential L] → {e : Expr} → ExpLog L → L → G0XResult e →
      Prop) := rfl

end Sigs

/-! ## The statements -/

section SecU

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]


-- deriv_up_x (Risch/NLM/EvenPart.lean)
theorem deriv_up_x (α β : Lvl 0) (n : ℕ) (ρ : Lvl 1 →+* L)
    (hD : ∀ g, ρ (Dη α β n g) = (ρ g)′) : ((ρ.comp Lvl.up) (Lvl.x 0))′ = 1 := by
  apply _root_.Risch.NLM.deriv_up_x <;> assumption
example : type_of% @deriv_up_x.{u} = type_of% @_root_.Risch.NLM.deriv_up_x.{u} := rfl
#same_binders deriv_up_x _root_.Risch.NLM.deriv_up_x

-- certVal_baseInt_charZero (Risch/NLM/EvenPart.lean)
theorem certVal_baseInt_charZero (ev : Lvl 0 →+* L) (hx : (ev (Lvl.x 0))′ = 1) (A : Lvl 0) :
    certVal C ev (baseInt A) = ev A := by
  apply _root_.Risch.NLM.certVal_baseInt_charZero <;> assumption
example : type_of% @certVal_baseInt_charZero.{u} = type_of% @_root_.Risch.NLM.certVal_baseInt_charZero.{u} := rfl
#same_binders certVal_baseInt_charZero _root_.Risch.NLM.certVal_baseInt_charZero

-- G0XFull.val_baseInt (Risch/NLM/EvenPart.lean)
theorem G0XFull.val_baseInt (α β : Lvl 0) (n : ℕ)
    (ρ : Lvl 1 →+* L) (hD : ∀ g, ρ (Dη α β n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩ =
      (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) := by
  apply _root_.Risch.NLM.G0XFull.val_baseInt <;> assumption
example : type_of% @G0XFull.val_baseInt.{u} = type_of% @_root_.Risch.NLM.G0XFull.val_baseInt.{u} := rfl
#same_binders G0XFull.val_baseInt _root_.Risch.NLM.G0XFull.val_baseInt

-- G0XResult.holds_iff_holdsPre (Risch/NLM/EvenPart.lean)
theorem G0XResult.holds_iff_holdsPre {e : Expr}
    (S : ExpLog L) (X : L) (r : G0XResult e) : r.Holds C S X ↔ r.HoldsPre S X := by
  apply _root_.Risch.NLM.G0XResult.holds_iff_holdsPre <;> assumption
example : type_of% @G0XResult.holds_iff_holdsPre.{u} = type_of% @_root_.Risch.NLM.G0XResult.holds_iff_holdsPre.{u} := rfl
#same_binders G0XResult.holds_iff_holdsPre _root_.Risch.NLM.G0XResult.holds_iff_holdsPre

-- G0XResult.fullCert_val (Risch/NLM/EvenPart.lean)
omit [IsAlgClosed C] in
theorem G0XResult.fullCert_val {e : Expr} (S : ExpLog L) (X : L) (r : G0XResult e)
    (H : r.Holds C S X) {f : G0XFull} (hf : r.fullCert = some f) :
    ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧ e.eval S X = G0XFull.val C ρ f := by
  apply _root_.Risch.NLM.G0XResult.fullCert_val <;> assumption
example : type_of% @G0XResult.fullCert_val.{u} = type_of% @_root_.Risch.NLM.G0XResult.fullCert_val.{u} := rfl
#same_binders G0XResult.fullCert_val _root_.Risch.NLM.G0XResult.fullCert_val

-- G0XResult.fullCert_isSome_iff (Risch/NLM/EvenPart.lean)
theorem G0XResult.fullCert_isSome_iff {e : Expr} (r : G0XResult e) :
    r.fullCert.isSome ↔ ∃ P h v c₀ w, r = .integral P h v c₀ w := by
  apply _root_.Risch.NLM.G0XResult.fullCert_isSome_iff <;> assumption
example : type_of% @G0XResult.fullCert_isSome_iff = type_of% @_root_.Risch.NLM.G0XResult.fullCert_isSome_iff := rfl
#same_binders G0XResult.fullCert_isSome_iff _root_.Risch.NLM.G0XResult.fullCert_isSome_iff


end SecU

end Adr28FCheck
