import Risch

/-!
# ADR 0032's signed-off statements, machine-checked against the repository

The statements of ADR 0032 (accepted 2026-11-15, draft v2, Appendix A; amendment A1) proved so far:
GI-S2 (`GReal.deriv_bL`) and GI-S3 (`GReal.herm_sound`), stage GI1; GI-S1 (`checkCurveG_absIrr`, as
restated by amendment A1) and GI-S9 (`exists_gReal`, as restated by amendment A1), stage GI2; GI-S4
(`residueFree_algebraic`), stages GI2–GI3.
Each copy is the signed-off text,
proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADR 0023's, 0025's and 0029's checks; the statements are
universe-polymorphic, so `type_of%` compares both at universe `0`). If a repository statement
drifts from its signed-off text, this file stops compiling. GI-D5's degree condition (amendment
A1) is pinned by an `example` reading the field `GReal.deg`. The file grows with each stage.
Negative control: `scripts/test_adr32_statements.py`. Docstrings are not compared.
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


namespace Adr32Check

open Risch Risch.GC Risch.GCInt CompPoly
open scoped Differential

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

-- GReal.deriv_bL (GI-S2): text of ADR 0032 Appendix A (accepted 2026-11-15)
theorem GReal.deriv_bL (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (h : checkDeriv inp.C c.B c.dw = true) (i : ℕ) (hi : i < inp.C.n) :
    R.vx c.dw.E * (R.bL c.B i)′ = ∑ k ∈ Finset.range inp.C.n, R.vx (mget c.dw.M i k) * R.bL c.B k := by
  exact _root_.Risch.GCInt.GReal.deriv_bL R c hc h i hi

example : type_of% @GReal.deriv_bL.{0} = type_of% @_root_.Risch.GCInt.GReal.deriv_bL.{0} := rfl
#same_binders GReal.deriv_bL _root_.Risch.GCInt.GReal.deriv_bL

-- GReal.herm_sound (GI-S3): text of ADR 0032 Appendix A (accepted 2026-11-15)
theorem GReal.herm_sound (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hs : checkSrcG inp c = true) (h : checkHerm inp.C c.B c.dw c.g c.hw = true) :
    R.gVal = (R.eVal c.B c.hw.h)′ + R.eVal c.B c.hw.r := by
  exact _root_.Risch.GCInt.GReal.herm_sound R c hc hs h

example : type_of% @GReal.herm_sound.{0} = type_of% @_root_.Risch.GCInt.GReal.herm_sound.{0} := rfl
#same_binders GReal.herm_sound _root_.Risch.GCInt.GReal.herm_sound

-- checkCurveG_absIrr (GI-S1): text of ADR 0032 amendment A1 (signed off 2026-11-15)
theorem checkCurveG_absIrr (c : GCert) (h : checkCurveG inp c = true) :
    Irreducible (inp.C.toPoly.map ((algebraMap (Polynomial (AlgebraicClosure ℚ))
      (RatFunc (AlgebraicClosure ℚ))).comp (Polynomial.mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) := by
  exact _root_.Risch.GCInt.checkCurveG_absIrr c h

example : type_of% @checkCurveG_absIrr = type_of% @_root_.Risch.GCInt.checkCurveG_absIrr := rfl
#same_binders checkCurveG_absIrr _root_.Risch.GCInt.checkCurveG_absIrr

-- residueFree_algebraic (GI-S4): text of ADR 0032 Appendix A (accepted 2026-11-15)
theorem residueFree_algebraic (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    (hi : checkResInf inp.C c = true)
    (he : HasElementaryIntegralAnyConstants L (R.eVal c.B c.hw.r)) :
    ∃ v : L, v′ = R.eVal c.B c.hw.r := by
  exact _root_.Risch.GCInt.residueFree_algebraic R c hc hh hn hi he

example : type_of% @residueFree_algebraic.{0} = type_of% @_root_.Risch.GCInt.residueFree_algebraic.{0} := rfl
#same_binders residueFree_algebraic _root_.Risch.GCInt.residueFree_algebraic

-- exists_gReal (GI-S9): text of ADR 0032 amendment A1 (signed off 2026-11-15)
theorem exists_gReal (c : GCert) (hc : checkCurveG inp c = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (_ : CharZero L), Nonempty (GReal inp (AlgebraicClosure ℚ) L) := by
  exact _root_.Risch.GCInt.exists_gReal c hc

example : type_of% @exists_gReal = type_of% @_root_.Risch.GCInt.exists_gReal := rfl
#same_binders exists_gReal _root_.Risch.GCInt.exists_gReal

-- GI-D5's degree condition (amendment A1, the lead 2026-11-15): pinned, so removing the field from
-- `GReal` (or changing its type) stops this file compiling.
example (R : GReal inp Ck L) : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n := R.deg

end Adr32Check
