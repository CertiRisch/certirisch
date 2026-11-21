import Risch.Super.EvenPart

/-!
# ADR 0019 amendment F's statements (draft, for sign-off), machine-checked against the repository

The statements of ADR 0019 amendment F (Super's complete certificate; the lead, 2026-11-20;
ADR 0011 amendment A's pattern): S-S1 `SupFull.val_ofCert`, S-S3 `SupResult.holds_iff_holdsPre`,
S-S7b `SupResult.fullCert_val`, S-S7c `SupResult.fullCert_isSome_iff`. Each copy is the
repository's text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0042's check). H8′
stays in `Test/SupSignedOff.lean`.

**Body pins**: E7′ as amended (D-S2) written out with `certVal C … (baseInt …)`, its other
clauses, the pre-amendment body `HoldsPre`, and D-S1 (`fullCert` per constructor, `SupFull.val`,
`SupFull.ofCert`), each `Iff.rfl` or `rfl`, so a changed body fails to compile even when its type
is unchanged (`SupSignedOff`'s H8′ copy elaborates the same text against any body, so it does not
pin E7′). **The signature**: E7′ with `[CharZero C]`, compared with a copy by `rfl`.

Negative controls: `scripts/test_adr19F_statements.py`. Docstrings are not compared.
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

namespace Adr19FCheck

open Risch Risch.G0 Risch.Super Risch.Hyp.EvenPart
open scoped Differential

/-! ## Body pins, each `Iff.rfl` or `rfl` -/

section Pins

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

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
-- E7′ before amendment F (`HoldsPre`), verbatim.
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

/-! ## The signature: E7′ takes `[CharZero C]` (amendment F's signature change) -/

section Sigs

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

end Adr19FCheck
