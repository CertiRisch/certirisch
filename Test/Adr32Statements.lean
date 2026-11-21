import Risch.GCInt.GIS7

/-!
# ADR 0032's signed-off statements, machine-checked against the repository

The statements of ADR 0032 (accepted 2026-11-15, draft v2, Appendix A; amendment A1) proved so far:
GI-S2 (`GReal.deriv_bL`) and GI-S3 (`GReal.herm_sound`), stage GI1; GI-S1 (`checkCurveG_absIrr`, as
restated by amendment A1) and GI-S9 (`exists_gReal`, as restated by amendment A1), stage GI2; GI-S4
(`residueFree_algebraic`), stages GI2–GI3; GI-S5 (`antideriv_bound`), GI-S6
(`checkLinG_incons_sound`), GI-S7 (`rischGC_sound`), GI-S8 (`rischGC_refused_iff`) and GI-S10
(`rischGC_consistent`), stage GI4 (all of ADR 0032's statements). **Amendment B** (signed off
2026-11-21): GI-S1 and GI-S9 keep their texts; AB-S1 (`irreducible_of_checkEis`), AB-S3
(`checkCurveG_eis_irrel`) and AB-S5 (`checkCurveG_spec`) are added, and AB-D1's `checkEis` and
AB-D2's `checkCurveG` are pinned to their signed-off bodies by `rfl`.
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

-- antideriv_bound (GI-S5): text of ADR 0032 Appendix A (accepted 2026-11-15)
theorem antideriv_bound (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    (mD : Mults) (hD : dInf inp.C c = some mD) (hl : checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc = true)
    (v : L) (hv : v′ = R.eVal c.B c.hw.r) :
    ∃ (a : Ck) (cs : ℕ × ℕ → Ck), v = algebraMap Ck L a +
      ((gIdx inp.C.n c.lc).map fun ji => algebraMap Ck L (cs ji) * R.eVal c.B (wElt inp.C.n c.s c.lc ji)).sum := by
  exact _root_.Risch.GCInt.antideriv_bound R c hc hh hn mD hD hl v hv

example : type_of% @antideriv_bound.{0} = type_of% @_root_.Risch.GCInt.antideriv_bound.{0} := rfl
#same_binders antideriv_bound _root_.Risch.GCInt.antideriv_bound

-- checkLinG_incons_sound (GI-S6): text of ADR 0032 Appendix A (accepted 2026-11-15)
theorem checkLinG_incons_sound (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)
    (lam : List (List ℚ)) (hlam : c.lin = .incons lam)
    (h : checkLinG inp.C.n c = true) (cs : ℕ × ℕ → Ck) :
    (((gIdx inp.C.n c.lc).map fun ji =>
      algebraMap Ck L (cs ji) * R.eVal c.B (wElt inp.C.n c.s c.lc ji)).sum)′ ≠ R.eVal c.B c.hw.r := by
  exact _root_.Risch.GCInt.checkLinG_incons_sound R c hc hd hh lam hlam h cs

example : type_of% @checkLinG_incons_sound.{0} = type_of% @_root_.Risch.GCInt.checkLinG_incons_sound.{0} := rfl
#same_binders checkLinG_incons_sound _root_.Risch.GCInt.checkLinG_incons_sound

-- rischGC_sound (GI-S7): text of ADR 0032 Appendix A (accepted 2026-11-15)
theorem rischGC_sound (prod : GInput → GCert) (inp : GInput) (R : GReal inp Ck L) :
    (rischGC prod inp).Holds R := by
  exact _root_.Risch.GCInt.rischGC_sound prod inp R

example : type_of% @rischGC_sound.{0} = type_of% @_root_.Risch.GCInt.rischGC_sound.{0} := rfl
#same_binders rischGC_sound _root_.Risch.GCInt.rischGC_sound

-- rischGC_refused_iff (GI-S8): text of ADR 0032 Appendix A (accepted 2026-11-15)
theorem rischGC_refused_iff (prod : GInput → GCert) (inp : GInput) (r : GRefuse) :
    rischGC prod inp = .refused r ↔
      let c := prod inp
      (r = .notCurve ∧ checkCurveG inp c = false) ∨
      (r = .sourceMismatch ∧ checkCurveG inp c = true ∧ checkSrcG inp c = false) ∨
      (r = .hermiteRejected ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = false) ∨
      (r = .residueFinite ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = true ∧ checkNil inp.C c.mc c.hw.r c.k c.Q = false) ∨
      (r = .residueAtInfinity ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = true ∧ checkNil inp.C c.mc c.hw.r c.k c.Q = true ∧
        checkResInf inp.C c = false) ∨
      (r = .boundRejected ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = true ∧ checkNil inp.C c.mc c.hw.r c.k c.Q = true ∧
        checkResInf inp.C c = true ∧
        ∀ mD, dInf inp.C c = some mD → checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc = false) ∨
      (r = .linRejected ∧ checkCurveG inp c = true ∧ checkSrcG inp c = true ∧
        checkHerm inp.C c.B c.dw c.g c.hw = true ∧ checkNil inp.C c.mc c.hw.r c.k c.Q = true ∧
        checkResInf inp.C c = true ∧
        (∃ mD, dInf inp.C c = some mD ∧ checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc = true) ∧
        checkLinG inp.C.n c = false) := by
  exact _root_.Risch.GCInt.rischGC_refused_iff prod inp r

example : type_of% @rischGC_refused_iff = type_of% @_root_.Risch.GCInt.rischGC_refused_iff := rfl
#same_binders rischGC_refused_iff _root_.Risch.GCInt.rischGC_refused_iff

-- rischGC_consistent (GI-S10): text of ADR 0032 Appendix A (accepted 2026-11-15)
theorem rischGC_consistent (p₁ p₂ : GInput → GCert) (inp : GInput) (c₁ c₂ : GCert)
    (h₁ : rischGC p₁ inp = .integral c₁) (h₂ : rischGC p₂ inp = .notElementary c₂) : False := by
  exact _root_.Risch.GCInt.rischGC_consistent p₁ p₂ inp c₁ c₂ h₁ h₂

example : type_of% @rischGC_consistent = type_of% @_root_.Risch.GCInt.rischGC_consistent := rfl
#same_binders rischGC_consistent _root_.Risch.GCInt.rischGC_consistent

-- exists_gReal (GI-S9): text of ADR 0032 amendment A1 (signed off 2026-11-15)
theorem exists_gReal (c : GCert) (hc : checkCurveG inp c = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (_ : CharZero L), Nonempty (GReal inp (AlgebraicClosure ℚ) L) := by
  exact _root_.Risch.GCInt.exists_gReal c hc

example : type_of% @exists_gReal = type_of% @_root_.Risch.GCInt.exists_gReal := rfl
#same_binders exists_gReal _root_.Risch.GCInt.exists_gReal

-- irreducible_of_checkEis (AB-S1): text of ADR 0032 amendment B (signed off 2026-11-21)
theorem irreducible_of_checkEis (C : Curve) (w : EisW) (h : checkEis C w = true)
    (Ck : Type u) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] :
    Irreducible (C.toPoly.map ((algebraMap (Polynomial Ck) (RatFunc Ck)).comp
      (Polynomial.mapRingHom (algebraMap ℚ Ck)))) := by
  exact _root_.Risch.GCInt.irreducible_of_checkEis C w h Ck

example : type_of% @irreducible_of_checkEis.{0} = type_of% @_root_.Risch.GCInt.irreducible_of_checkEis.{0} := rfl
#same_binders irreducible_of_checkEis _root_.Risch.GCInt.irreducible_of_checkEis

-- checkCurveG_eis_irrel (AB-S3, conservativity): ADR 0032 amendment B, in the library's form (the
-- draft's `checkCurveGB_of_checkCurveG`: a certificate accepted without a witness, i.e. by the check
-- before the amendment, is accepted with any witness)
theorem checkCurveG_eis_irrel (c : GCert) (w : EisW)
    (h : checkCurveG inp { c with eis := default } = true) :
    checkCurveG inp { c with eis := w } = true := by
  exact _root_.Risch.GCInt.checkCurveG_eis_irrel c w h

example : type_of% @checkCurveG_eis_irrel = type_of% @_root_.Risch.GCInt.checkCurveG_eis_irrel := rfl
#same_binders checkCurveG_eis_irrel _root_.Risch.GCInt.checkCurveG_eis_irrel

-- checkCurveG_spec (AB-S5): ADR 0032 amendment B (the draft's `checkCurveGB_spec`)
theorem checkCurveG_spec (c : GCert) (h : checkCurveG inp c = true) :
    checkIrr inp.C c.a c.irr = true ∧ checkSupp inp.C c.B c.mc c.Bi c.mci c.s = true ∧
      checkCover inp.C c.s c.cov = true ∧
      ((c.s.placeAt c.A).μ.natDegree = 1 ∨ checkEis inp.C c.eis = true) := by
  exact _root_.Risch.GCInt.checkCurveG_spec c h

example : type_of% @checkCurveG_spec = type_of% @_root_.Risch.GCInt.checkCurveG_spec := rfl
#same_binders checkCurveG_spec _root_.Risch.GCInt.checkCurveG_spec

-- AB-D1 and AB-D2 (amendment B): the signed-off bodies of `checkEis` and of the amended
-- `checkCurveG`, pinned by `rfl`, so a change to either definition stops this file compiling.
example : checkEis = fun (C : Curve) (w : EisW) =>
    decide (1 ≤ w.pi.natDegree) && C.Valid &&
    lget C.low 0 == w.pi * w.U &&
    (List.range C.n).all (fun i => decide (i = 0) || lget C.low i == w.pi * lget w.qs i) &&
    w.s * w.pi + w.t * CPolynomial.derivative w.pi == 1 &&
    w.u * w.pi + w.v * w.U == 1 := rfl

example : checkCurveG = fun (inp : GInput) (c : GCert) =>
    checkIrr inp.C c.a c.irr && checkSupp inp.C c.B c.mc c.Bi c.mci c.s &&
    (if c.A.1 then c.A.2.2 < c.s.inf.places.length
     else c.A.2.1 < c.s.fins.length && c.A.2.2 < ((c.s.fins.getD c.A.2.1 default).places).length) &&
    ((c.s.placeAt c.A).μ.natDegree == 1 || checkEis inp.C c.eis) &&
    checkCover inp.C c.s c.cov := rfl

-- the default witness (AB-D2's `eis := default`) fails `checkEis` on every curve
example (C : Curve) : checkEis C default = false := checkEis_default C

-- GI-D5's degree condition (amendment A1, the lead 2026-11-15): pinned, so removing the field from
-- `GReal` (or changing its type) stops this file compiling.
example (R : GReal inp Ck L) : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n := R.deg

end Adr32Check
