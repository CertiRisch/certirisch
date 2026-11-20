import Risch.NLM.EvenPart
import Risch.Super.EvenPart

/-!
# ADR 0011 amendment B's statements (draft, for sign-off), machine-checked against the repository

The statements of ADR 0011 amendment B (G0X's and Super's complete certificates; G0X option (a),
the lead, 2026-11-20): S-G0 `deriv_up_x`, S-G1 `G0XFull.val_baseInt`, S-G3
`G0XResult.holds_iff_holdsPre`, S-G7b `G0XResult.fullCert_val`, S-G7c
`G0XResult.fullCert_isSome_iff`; S-S1 `SupFull.val_ofCert`, S-S3 `SupResult.holds_iff_holdsPre`,
S-S7b `SupResult.fullCert_val`, S-S7c `SupResult.fullCert_isSome_iff`. Each copy is the
repository's text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0042's check).
X-S7, X-S9, X-S10 (restated over the amended X9) stay in `Test/Adr28Statements.lean`, RR3 in
`Test/Adr28RStatements.lean`, H8′ in `Test/SupSignedOff.lean`.

**Body pins**: the two amended meanings (X9, D-G2; E7′, D-S2) written out with `certVal C … (baseInt
…)`, every other clause of them, the pre-amendment bodies `HoldsPre`, D-G1 and D-S1 (every
`fullCert` per constructor, `G0XFull.val`, `SupFull.val`, `SupFull.ofCert`), each `Iff.rfl` or
`rfl`, so a changed body fails to compile even when its type is unchanged (`SupSignedOff`'s
H8′ copy elaborates the same text against any body, so it does not pin E7′). **The signatures**:
X9 and E7′ with `[CharZero C]`, compared with copies by `rfl` (type and body).

Negative controls: `scripts/test_adr11B_statements.py`. Docstrings are not compared.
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

namespace Adr11BCheck

open Risch Risch.Build Risch.G0 Risch.NLM Risch.Super Risch.Hyp.EvenPart
open scoped Differential

/-! ## Body pins (D-G1, D-G2, D-S1, D-S2), each `Iff.rfl` or `rfl` -/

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
-- X9 before amendment B (`HoldsPre`), verbatim.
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

-- E7′ as amended (D-S2): `∫a₀` by `baseInt`, then the certificate's `Σ_k (h_k + b_k)·y^k`.
example {inp : SupInput} (R : SupRealization inp C L) (c : SupCert) (h) :
    (SupResult.integral (inp := inp) c h).Holds R ↔
      (inp.src.hasGen = false ∧ R.srcVal = certVal C R.ev (baseInt (inp.a.getD 0 0)) +
        ((((ks inp).map fun k => (k, (c.comp k).h + (c.comp k).lin.solVal)).map
          fun kc => R.ev kc.2 * R.y ^ kc.1).sum)′) := Iff.rfl
example {inp : SupInput} (R : SupRealization inp C L) (c : SupCert) (k : ℕ) (h) :
    (SupResult.notElementary (inp := inp) c k h).Holds R ↔
      (inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal) := Iff.rfl
example {inp : SupInput} (R : SupRealization inp C L) (why : SupRefuse) :
    (SupResult.refused (inp := inp) why).Holds R ↔ True := Iff.rfl
-- E7′ before amendment B (`HoldsPre`), verbatim.
example {inp : SupInput} (R : SupRealization inp C L) (c : SupCert) (h) :
    (SupResult.integral (inp := inp) c h).HoldsPre R ↔
      (inp.src.hasGen = false ∧ R.srcVal = R.ev (inp.a.getD 0 0) + (R.antideriv c)′) := Iff.rfl
example {inp : SupInput} (R : SupRealization inp C L) (c : SupCert) (k : ℕ) (h) :
    (SupResult.notElementary (inp := inp) c k h).HoldsPre R ↔
      (inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal) := Iff.rfl
-- D-S1.
example (inp : SupInput) (c : SupCert) :
    SupFull.ofCert inp c = ⟨baseInt (inp.a.getD 0 0),
      (ks inp).map fun k => (k, (c.comp k).h + (c.comp k).lin.solVal)⟩ := rfl
example {inp : SupInput} (c : SupCert) (h) :
    (SupResult.integral (inp := inp) c h).fullCert = some (SupFull.ofCert inp c) := rfl
example {inp : SupInput} (c : SupCert) (k : ℕ) (h) :
    (SupResult.notElementary (inp := inp) c k h).fullCert = none := rfl
example {inp : SupInput} (why : SupRefuse) : (SupResult.refused (inp := inp) why).fullCert = none :=
  rfl
example {inp : SupInput} (R : SupRealization inp C L) (f : SupFull inp) :
    SupFull.val R f = certVal C R.ev f.base +
      ((f.coeffs.map fun kc => R.ev kc.2 * R.y ^ kc.1).sum)′ := rfl

end Pins

/-! ## The signatures: X9 and E7′ take `[CharZero C]` (amendment B's signature change) -/

section Sigs

example : type_of% @G0XResult.Holds.{u} =
    ({L : Type u} → [Field L] → [Differential L] → {e : Expr} → (C : Type u) → [Field C] →
      [CharZero C] → [Algebra C L] → ExpLog L → L → G0XResult e → Prop) := rfl
example : type_of% @G0XResult.HoldsPre.{u} =
    ({L : Type u} → [Field L] → [Differential L] → {e : Expr} → ExpLog L → L → G0XResult e →
      Prop) := rfl
example : type_of% @SupResult.Holds.{u} =
    ({C L : Type u} → [Field C] → [CharZero C] → [Field L] → [Differential L] → [Algebra C L] →
      {inp : SupInput} → SupRealization inp C L → SupResult inp → Prop) := rfl
example : type_of% @SupResult.HoldsPre.{u} =
    ({C L : Type u} → [Field C] → [Field L] → [Differential L] → [Algebra C L] →
      {inp : SupInput} → SupRealization inp C L → SupResult inp → Prop) := rfl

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

-- G0XFull.val_baseInt (Risch/NLM/EvenPart.lean)
theorem G0XFull.val_baseInt (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (α β : Lvl 0) (n : ℕ)
    (ρ : Lvl 1 →+* L) (hD : ∀ g, ρ (Dη α β n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩ =
      (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) := by
  apply _root_.Risch.NLM.G0XFull.val_baseInt <;> assumption
example : type_of% @G0XFull.val_baseInt.{u} = type_of% @_root_.Risch.NLM.G0XFull.val_baseInt.{u} := rfl
#same_binders G0XFull.val_baseInt _root_.Risch.NLM.G0XFull.val_baseInt

-- G0XResult.holds_iff_holdsPre (Risch/NLM/EvenPart.lean)
theorem G0XResult.holds_iff_holdsPre (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {e : Expr}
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

-- SupFull.val_ofCert (Risch/Super/EvenPart.lean)
theorem SupFull.val_ofCert {inp : SupInput} (R : SupRealization inp C L) (c : SupCert) :
    SupFull.val R (SupFull.ofCert inp c) = R.ev (inp.a.getD 0 0) + (R.antideriv c)′ := by
  apply _root_.Risch.Super.SupFull.val_ofCert <;> assumption
example : type_of% @SupFull.val_ofCert.{u} = type_of% @_root_.Risch.Super.SupFull.val_ofCert.{u} := rfl
#same_binders SupFull.val_ofCert _root_.Risch.Super.SupFull.val_ofCert

-- SupResult.holds_iff_holdsPre (Risch/Super/EvenPart.lean)
theorem SupResult.holds_iff_holdsPre {inp : SupInput} (R : SupRealization inp C L)
    (r : SupResult inp) : r.Holds R ↔ r.HoldsPre R := by
  apply _root_.Risch.Super.SupResult.holds_iff_holdsPre <;> assumption
example : type_of% @SupResult.holds_iff_holdsPre.{u} = type_of% @_root_.Risch.Super.SupResult.holds_iff_holdsPre.{u} := rfl
#same_binders SupResult.holds_iff_holdsPre _root_.Risch.Super.SupResult.holds_iff_holdsPre

-- SupResult.fullCert_val (Risch/Super/EvenPart.lean)
omit [IsAlgClosed C] in
theorem SupResult.fullCert_val {inp : SupInput} (R : SupRealization inp C L) (r : SupResult inp)
    (h : r.Holds R) {f : SupFull inp} (hf : r.fullCert = some f) : R.srcVal = SupFull.val R f := by
  apply _root_.Risch.Super.SupResult.fullCert_val <;> assumption
example : type_of% @SupResult.fullCert_val.{u} = type_of% @_root_.Risch.Super.SupResult.fullCert_val.{u} := rfl
#same_binders SupResult.fullCert_val _root_.Risch.Super.SupResult.fullCert_val

-- SupResult.fullCert_isSome_iff (Risch/Super/EvenPart.lean)
theorem SupResult.fullCert_isSome_iff {inp : SupInput} (r : SupResult inp) :
    r.fullCert.isSome ↔ ∃ c hc, r = .integral c hc := by
  apply _root_.Risch.Super.SupResult.fullCert_isSome_iff <;> assumption
example : type_of% @SupResult.fullCert_isSome_iff = type_of% @_root_.Risch.Super.SupResult.fullCert_isSome_iff := rfl
#same_binders SupResult.fullCert_isSome_iff _root_.Risch.Super.SupResult.fullCert_isSome_iff

end SecU


end Adr11BCheck
