import Risch.AlgC.M1.Run
import Risch.AlgC.M1.FibreOf
import Risch.AlgC.F2.Deliver
import Risch.AlgC.M1.DPlaceOver
import Risch.AlgC.M1.TragerSuper
import Risch.AlgC.M1.Transfer
import Risch.AlgC.M1.ResDivSpec
import Risch.AlgC.M1.OrdRedComplete
import Risch.AlgC.M1.RunM1Total
import Risch.AlgC.M1.RunNEMain

/-!
# ADR 0054's signed-off statements and definitions (stage M1⁰), machine-checked against the repository

ADR 0054 (milestone 1 of the algebraic integrator; signed off by the lead 2026-11-22 as draft v3,
Appendix A, with amendment A). Each theorem copy is the signed-off text, proved by the
repository's theorem of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`.
M1-S14 (`checkLP_lcOf`) is amendment A item 3's text, which replaced the draft's; M1-D15
(`resRational`, `resZero`) is amendment A item 4's, with its `red`. The definitions are pinned by
copies of their bodies equal to the repository's (`rfl`), the structure `Service` by its
constructor's type. `integrateM10`'s body (M1-D20⁰) was a placeholder in the draft; the copy here is
the built body, pinned for the trust-base sign-off.

Built at M1⁰ and checked here: M1-S1–S3, S4, S4c, S6, S7, S8, S13⁰, S14, S15, S16, S17, S20⁰, S21,
S24, S24s; M1-D1–D7, D15, D18, D19, D20⁰, `red`. Built at M1c and checked here: M1-S5
(`checkFibre_fibreOf`) and amendment B's `fibreOf_π` and M1-S5c (`fibreOf_places`). Built at M1e and
checked here: M1-S13, S22 and S9 (amendment C's texts), S11 with amendment D's definitions
(`clearExp`, `precPFin`, `precPInf`, `precP`, `Mults.smul`, `fibreOfN`'s signature) and lemmas
(`checkPrinP_prec`, `fibreOf_eq`, M1-S5ᴺ, `fibreOfN_π`, `fibreOfN_prec`, `wdivFun_smul`,
`wdivFun_fibreOfN`), M1-D21's `embR_x`/`embR_y` (amendment C's review L-1), S18 (amendment C's text)
and M1-D22's `DOver`. Built at M1e (second part) and checked here: M1-S19 (amendment C's text) with
M1-D22's `resDivOf` signature. Built at M1f and checked here: M1-S10s (`ordRed_sound`) and M1-S10
(`ordRed_complete`) in amendment E's texts (with `hint` and item 6's `hsep`), item 7's `ordFuel_bound`,
and the bodies of item 6's `SepRed` (with its strengthened third clause) and of `ordFuel`; `ordRed`'s
body is not pinned (a producer) but is `#guard`ed under R2 (the M20 debt). Built at M1g-a and
checked here: `integrateM1_integral`, `integrateM1_ne_refused`, `completeOn_M1_of`, and the run's
bodies (`solveRest`, `resBranch` as changed at M1g-b, `integrateM1`). Built at M1g-b and checked
here: M1-S20 `completeOn_M1` (on `S1b`), and amendment F v3's M1-S25 `principal_descent` with
S25a `res_unseen`, S25b `dplace_surj`, S25c `powB_integral_Ck`, S25d `integral_of_orders`. Not
built yet, so not checked: M1-S4b (left M1⁰ by amendment A item 2), S12, S23, and
M1-D23 (`basePt`) with M1-D3ᵇ (`S1b`), all later stages. The producers' bodies (M1-D8–D14, D16, D17, D24, D25) were stubs in the
draft and are not pinned. If a repository statement or definition drifts from its signed-off
text, this file stops compiling. Rule R2: the run and the services are `#guard`ed on valid in-scope
inputs. Negative control: `scripts/test_adr54_statements.py`. Docstrings are not compared.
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

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ## Theorems -/

namespace Adr54Check.T
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain
open Risch.AlgC.M1
open scoped Differential

-- checkEis_eisOf: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem checkEis_eisOf (C : Curve) (h : superM1 C = true) : checkEis C (eisOf C) = true := by
  first | (apply _root_.Risch.AlgC.M1.checkEis_eisOf <;> assumption) | exact _root_.Risch.AlgC.M1.checkEis_eisOf
example : type_of% @Adr54Check.T.checkEis_eisOf = type_of% @_root_.Risch.AlgC.M1.checkEis_eisOf := rfl
#same_binders Adr54Check.T.checkEis_eisOf _root_.Risch.AlgC.M1.checkEis_eisOf

-- irreducible_of_checkEis': text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem irreducible_of_checkEis' (C : Curve) (w : EisW) (h : checkEis C w = true) :
    Irreducible C.toPolyK := by
  first | (apply _root_.Risch.AlgC.M1.irreducible_of_checkEis' <;> assumption) | exact _root_.Risch.AlgC.M1.irreducible_of_checkEis'
example : type_of% @Adr54Check.T.irreducible_of_checkEis' = type_of% @_root_.Risch.AlgC.M1.irreducible_of_checkEis' := rfl
#same_binders Adr54Check.T.irreducible_of_checkEis' _root_.Risch.AlgC.M1.irreducible_of_checkEis'

-- valid_of_superM1: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem valid_of_superM1 (inp : AlgInput) (h : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    inp.Valid := by
  first | (apply _root_.Risch.AlgC.M1.valid_of_superM1 <;> assumption) | exact _root_.Risch.AlgC.M1.valid_of_superM1
example : type_of% @Adr54Check.T.valid_of_superM1 = type_of% @_root_.Risch.AlgC.M1.valid_of_superM1 := rfl
#same_binders Adr54Check.T.valid_of_superM1 _root_.Risch.AlgC.M1.valid_of_superM1

-- powB_span: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem powB_span (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) :
    (powB C.n).span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by
  first | (apply _root_.Risch.AlgC.M1.powB_span <;> assumption) | exact _root_.Risch.AlgC.M1.powB_span
example : type_of% @Adr54Check.T.powB_span = type_of% @_root_.Risch.AlgC.M1.powB_span := rfl
#same_binders Adr54Check.T.powB_span _root_.Risch.AlgC.M1.powB_span

-- checkC01_mcPow: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem checkC01_mcPow (C : Curve) (h : superM1 C = true) :
    checkC01 C (powB C.n) (mcPow C) = true := by
  first | (apply _root_.Risch.AlgC.M1.checkC01_mcPow <;> assumption) | exact _root_.Risch.AlgC.M1.checkC01_mcPow
example : type_of% @Adr54Check.T.checkC01_mcPow = type_of% @_root_.Risch.AlgC.M1.checkC01_mcPow := rfl
#same_binders Adr54Check.T.checkC01_mcPow _root_.Risch.AlgC.M1.checkC01_mcPow

-- checkC01_mcInf: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem checkC01_mcInf (C : Curve) (h : superM1 C = true) :
    checkC01 C.atInf (biInf C) (mcInf C) = true := by
  first | (apply _root_.Risch.AlgC.M1.checkC01_mcInf <;> assumption) | exact _root_.Risch.AlgC.M1.checkC01_mcInf
example : type_of% @Adr54Check.T.checkC01_mcInf = type_of% @_root_.Risch.AlgC.M1.checkC01_mcInf := rfl
#same_binders Adr54Check.T.checkC01_mcInf _root_.Risch.AlgC.M1.checkC01_mcInf

-- prinP_sound: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem prinP_sound (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (mD mE : Mults)
    (pc : PCert) (h : checkPrinP C s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C (powB C.n) s pc) := by
  first | (apply _root_.Risch.AlgC.M1.prinP_sound <;> assumption) | exact _root_.Risch.AlgC.M1.prinP_sound
example : type_of% @Adr54Check.T.prinP_sound = type_of% @_root_.Risch.AlgC.M1.prinP_sound := rfl
#same_binders Adr54Check.T.prinP_sound _root_.Risch.AlgC.M1.prinP_sound

-- LP_basis: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem LP_basis (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (m : Mults) (lc : LCert)
    (h : checkLP C s m lc = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span ℚ (Set.range (basisL C (powB C.n) s lc)) ∧
      LinearIndependent ℚ (basisL C (powB C.n) s lc) := by
  first | (apply _root_.Risch.AlgC.M1.LP_basis <;> assumption) | exact _root_.Risch.AlgC.M1.LP_basis
example : type_of% @Adr54Check.T.LP_basis = type_of% @_root_.Risch.AlgC.M1.LP_basis := rfl
#same_binders Adr54Check.T.LP_basis _root_.Risch.AlgC.M1.LP_basis

-- checkFibre_fibreInfOf: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem checkFibre_fibreInfOf (C : Curve) (h : superM1 C = true) :
    checkFibre C.atInf (biInf C) (fibreInfOf C) = true := by
  first | (apply _root_.Risch.AlgC.M1.checkFibre_fibreInfOf <;> assumption) | exact _root_.Risch.AlgC.M1.checkFibre_fibreInfOf
example : type_of% @Adr54Check.T.checkFibre_fibreInfOf = type_of% @_root_.Risch.AlgC.M1.checkFibre_fibreInfOf := rfl
#same_binders Adr54Check.T.checkFibre_fibreInfOf _root_.Risch.AlgC.M1.checkFibre_fibreInfOf

-- elementary_iff_upper: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem elementary_iff_upper {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔
      Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R) := by
  first | (apply _root_.Risch.AlgC.M1.elementary_iff_upper <;> assumption) | exact _root_.Risch.AlgC.M1.elementary_iff_upper
example : type_of% @Adr54Check.T.elementary_iff_upper = type_of% @_root_.Risch.AlgC.M1.elementary_iff_upper := rfl
#same_binders Adr54Check.T.elementary_iff_upper _root_.Risch.AlgC.M1.elementary_iff_upper

-- checkHerm_hermOf: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem checkHerm_hermOf (C : Curve) (h : superM1 C = true) (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C (powB C.n) (derivOf C) g (hermOf C g) = true := by
  first | (apply _root_.Risch.AlgC.M1.checkHerm_hermOf <;> assumption) | exact _root_.Risch.AlgC.M1.checkHerm_hermOf
example : type_of% @Adr54Check.T.checkHerm_hermOf = type_of% @_root_.Risch.AlgC.M1.checkHerm_hermOf := rfl
#same_binders Adr54Check.T.checkHerm_hermOf _root_.Risch.AlgC.M1.checkHerm_hermOf

-- elementary_iff_of_residueFree: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem elementary_iff_of_residueFree {inp : AlgInput} (hS : superM1 inp.C = true)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  first | (apply _root_.Risch.AlgC.M1.elementary_iff_of_residueFree <;> assumption) | exact _root_.Risch.AlgC.M1.elementary_iff_of_residueFree
example : type_of% @Adr54Check.T.elementary_iff_of_residueFree = type_of% @_root_.Risch.AlgC.M1.elementary_iff_of_residueFree := rfl
#same_binders Adr54Check.T.elementary_iff_of_residueFree _root_.Risch.AlgC.M1.elementary_iff_of_residueFree

-- checkLP_lcOf: text of ADR 0054 amendment A item 3 (signed off 2026-11-22)
theorem checkLP_lcOf (C : Curve) [Fact (Irreducible C.toPolyK)]
    (hs : checkSuppP C ⟨[], fibreInfOf C⟩ = true) (mD : Mults)
    (hm : checkMults ⟨[], fibreInfOf C⟩ mD = true) :
    checkLP C ⟨[], fibreInfOf C⟩ mD (lcOf C ⟨[], fibreInfOf C⟩ mD) = true := by
  first | (apply _root_.Risch.AlgC.M1.checkLP_lcOf <;> assumption) | exact _root_.Risch.AlgC.M1.checkLP_lcOf
example : type_of% @Adr54Check.T.checkLP_lcOf = type_of% @_root_.Risch.AlgC.M1.checkLP_lcOf := rfl
#same_binders Adr54Check.T.checkLP_lcOf _root_.Risch.AlgC.M1.checkLP_lcOf

-- checkLinG_linOf: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem checkLinG_linOf (n : ℕ) (c : GCert) : checkLinG n { c with lin := linOf n c } = true := by
  first | (apply _root_.Risch.AlgC.M1.checkLinG_linOf <;> assumption) | exact _root_.Risch.AlgC.M1.checkLinG_linOf
example : type_of% @Adr54Check.T.checkLinG_linOf = type_of% @_root_.Risch.AlgC.M1.checkLinG_linOf := rfl
#same_binders Adr54Check.T.checkLinG_linOf _root_.Risch.AlgC.M1.checkLinG_linOf

-- linOf_iff: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem linOf_iff {inp : AlgInput} (hS : S10 inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    (∃ cs, linOf inp.C.n (gcertOf inp) = .sol cs) ↔ ∃ v : L, v′ = R.gVal - g0Val R := by
  first | (apply _root_.Risch.AlgC.M1.linOf_iff <;> assumption) | exact _root_.Risch.AlgC.M1.linOf_iff
example : type_of% @Adr54Check.T.linOf_iff = type_of% @_root_.Risch.AlgC.M1.linOf_iff := rfl
#same_binders Adr54Check.T.linOf_iff _root_.Risch.AlgC.M1.linOf_iff

-- lin_sol_derivP: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem lin_sol_derivP {inp : AlgInput} (hS : S10 inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hh : checkHerm inp.C (powB inp.C.n) (derivOf inp.C) (gcertOf inp).g (gcertOf inp).hw = true)
    (mD : Mults) (hmD : dInf inp.C (gcertOf inp) = some mD)
    (hL : checkLP inp.C (gcertOf inp).s mD (gcertOf inp).lc = true)
    (hlin : checkLinG inp.C.n (gcertOf inp) = true) (cs : List ℚ) (hcs : (gcertOf inp).lin = .sol cs)
    (ρ : Ck) :
    (R.eval ρ (antiderOf (gcertOf inp) cs) + R.eval ρ (ratAnti inp))′ = R.gVal := by
  first | (apply _root_.Risch.AlgC.M1.lin_sol_derivP <;> assumption) | exact _root_.Risch.AlgC.M1.lin_sol_derivP
example : type_of% @Adr54Check.T.lin_sol_derivP = type_of% @_root_.Risch.AlgC.M1.lin_sol_derivP := rfl
#same_binders Adr54Check.T.lin_sol_derivP _root_.Risch.AlgC.M1.lin_sol_derivP

-- resZero_iff: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem resZero_iff (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    resZero inp = true ↔ ResidueFree inp := by
  first | (apply _root_.Risch.AlgC.M1.resZero_iff <;> assumption) | exact _root_.Risch.AlgC.M1.resZero_iff
example : type_of% @Adr54Check.T.resZero_iff = type_of% @_root_.Risch.AlgC.M1.resZero_iff := rfl
#same_binders Adr54Check.T.resZero_iff _root_.Risch.AlgC.M1.resZero_iff

-- completeOn_M10: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem completeOn_M10 : CompleteOn S10 integrateM10 := by
  first | (apply _root_.Risch.AlgC.M1.completeOn_M10 <;> assumption) | exact _root_.Risch.AlgC.M1.completeOn_M10
example : type_of% @Adr54Check.T.completeOn_M10 = type_of% @_root_.Risch.AlgC.M1.completeOn_M10 := rfl
#same_binders Adr54Check.T.completeOn_M10 _root_.Risch.AlgC.M1.completeOn_M10

-- checkFibre_fibreOf: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
theorem checkFibre_fibreOf (F : FactorDeliverable) (C : Curve) (h : superM1 C = true) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :
    checkFibre C (powB C.n) (fibreOf F C π) = true := by
  first | (apply _root_.Risch.AlgC.M1.checkFibre_fibreOf <;> assumption) | exact _root_.Risch.AlgC.M1.checkFibre_fibreOf
example : type_of% @Adr54Check.T.checkFibre_fibreOf = type_of% @_root_.Risch.AlgC.M1.checkFibre_fibreOf := rfl
#same_binders Adr54Check.T.checkFibre_fibreOf _root_.Risch.AlgC.M1.checkFibre_fibreOf

-- fibreOf_π: text of ADR 0054 amendment B item 1 (signed off 2026-11-22)
theorem fibreOf_π (F : FactorDeliverable) (C : Curve) (π : PQ) : (fibreOf F C π).π = π := by
  first | (apply _root_.Risch.AlgC.M1.fibreOf_π <;> assumption) | exact _root_.Risch.AlgC.M1.fibreOf_π
example : type_of% @Adr54Check.T.fibreOf_π = type_of% @_root_.Risch.AlgC.M1.fibreOf_π := rfl
#same_binders Adr54Check.T.fibreOf_π _root_.Risch.AlgC.M1.fibreOf_π

-- fibreOf_places: text of ADR 0054 amendment B item 3 (signed off 2026-11-22; Appendix A)
theorem fibreOf_places (F : FactorDeliverable) (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) (π : PQ) (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :
    ∃ P : Fin (fibreOf F C π).places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly ((fibreOf F C π).places.get i).μ)),
        IsExpansion C ((fibreOf F C π).places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = ((fibreOf F C π).places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = ((fibreOf F C π).places.get i).μ.natDegree / π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃ i, Q = P i := by
  first | (apply _root_.Risch.AlgC.M1.fibreOf_places <;> assumption) | exact _root_.Risch.AlgC.M1.fibreOf_places
example : type_of% @Adr54Check.T.fibreOf_places = type_of% @_root_.Risch.AlgC.M1.fibreOf_places := rfl
#same_binders Adr54Check.T.fibreOf_places _root_.Risch.AlgC.M1.fibreOf_places

-- Built at M1e (stage order of the ADR): M1-S13, S22 and S9 (amendment C), S11 with amendment D's
-- definitions and lemmas, M1-D21's embR_x and embR_y, S18 (amendment C).

-- resRational_iff: text of ADR 0054 Appendix A (signed off 2026-11-22, draft v3)
theorem resRational_iff (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    resRational inp = true ↔ RationalResidues inp := by
  first | (apply _root_.Risch.AlgC.M1.resRational_iff <;> assumption) | exact _root_.Risch.AlgC.M1.resRational_iff
example : type_of% @Adr54Check.T.resRational_iff = type_of% @_root_.Risch.AlgC.M1.resRational_iff := rfl
#same_binders Adr54Check.T.resRational_iff _root_.Risch.AlgC.M1.resRational_iff

-- res_upper_branch: text of ADR 0054 amendment C (signed off 2026-11-23)
theorem res_upper_branch {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hy : (p.φ R.y).order ≠ 0) : p.res (R.gVal - g0Val R) = 0 := by
  first | (apply _root_.Risch.AlgC.M1.res_upper_branch <;> assumption) | exact _root_.Risch.AlgC.M1.res_upper_branch
example : type_of% @Adr54Check.T.res_upper_branch = type_of% @_root_.Risch.AlgC.M1.res_upper_branch := rfl
#same_binders Adr54Check.T.res_upper_branch _root_.Risch.AlgC.M1.res_upper_branch

-- trager_super: text of ADR 0054 amendment C (signed off 2026-11-23)
theorem trager_super {inp : AlgInput} (hS : S1 inp) (hlen : inp.num.length ≤ inp.C.n)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : Ck) = (m : Ck) * p.res (R.gVal - g0Val R) := by
  first | (apply _root_.Risch.AlgC.M1.trager_super <;> assumption) | exact _root_.Risch.AlgC.M1.trager_super
example : type_of% @Adr54Check.T.trager_super = type_of% @_root_.Risch.AlgC.M1.trager_super := rfl
#same_binders Adr54Check.T.trager_super _root_.Risch.AlgC.M1.trager_super

-- checkPrinP_prec: text of ADR 0054 amendment D (signed off 2026-11-23)
theorem checkPrinP_prec (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (mD : Mults) (pc : PCert)
    (h : checkPrinP C s mD (Mults.zeroOn s) pc = true) : precPFin s mD = true := by
  exact _root_.Risch.AlgC.M1.checkPrinP_prec C s mD pc h
example : type_of% @Adr54Check.T.checkPrinP_prec = type_of% @_root_.Risch.AlgC.M1.checkPrinP_prec := rfl
#same_binders Adr54Check.T.checkPrinP_prec _root_.Risch.AlgC.M1.checkPrinP_prec

-- prinOf_spec: text of ADR 0054 amendment D (signed off 2026-11-23)
theorem prinOf_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults) (hm : checkMults s mD = true)
    (hp : precP C s mD = true) :
    (∀ pc, prinOf C s mD = some pc → checkPrinP C s mD (Mults.zeroOn s) pc = true) ∧
    ((∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s mD ∧ PrincipalRel C E 0 a) →
      (prinOf C s mD).isSome) := by
  first | (apply _root_.Risch.AlgC.M1.prinOf_spec <;> assumption) | exact _root_.Risch.AlgC.M1.prinOf_spec
example : type_of% @Adr54Check.T.prinOf_spec = type_of% @_root_.Risch.AlgC.M1.prinOf_spec := rfl
#same_binders Adr54Check.T.prinOf_spec _root_.Risch.AlgC.M1.prinOf_spec

-- fibreOf_eq: text of ADR 0054 amendment D (signed off 2026-11-23)
theorem fibreOf_eq (F : FactorDeliverable) (C : Curve) (π : PQ) : fibreOf F C π = fibreOfN F C π 2 := by
  first | (apply _root_.Risch.AlgC.M1.fibreOf_eq <;> assumption) | exact _root_.Risch.AlgC.M1.fibreOf_eq
example : type_of% @Adr54Check.T.fibreOf_eq = type_of% @_root_.Risch.AlgC.M1.fibreOf_eq := rfl
#same_binders Adr54Check.T.fibreOf_eq _root_.Risch.AlgC.M1.fibreOf_eq

-- checkFibre_fibreOfN: text of ADR 0054 amendment D (signed off 2026-11-23)
theorem checkFibre_fibreOfN (F : FactorDeliverable) (C : Curve) (h : superM1 C = true) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) (N : ℕ) (hN : 2 ≤ N) :
    checkFibre C (powB C.n) (fibreOfN F C π N) = true := by
  first | (apply _root_.Risch.AlgC.M1.checkFibre_fibreOfN <;> assumption) | exact _root_.Risch.AlgC.M1.checkFibre_fibreOfN
example : type_of% @Adr54Check.T.checkFibre_fibreOfN = type_of% @_root_.Risch.AlgC.M1.checkFibre_fibreOfN := rfl
#same_binders Adr54Check.T.checkFibre_fibreOfN _root_.Risch.AlgC.M1.checkFibre_fibreOfN

-- fibreOfN_π: text of ADR 0054 amendment D (signed off 2026-11-23)
theorem fibreOfN_π (F : FactorDeliverable) (C : Curve) (π : PQ) (N : ℕ) : (fibreOfN F C π N).π = π := by
  first | (apply _root_.Risch.AlgC.M1.fibreOfN_π <;> assumption) | exact _root_.Risch.AlgC.M1.fibreOfN_π
example : type_of% @Adr54Check.T.fibreOfN_π = type_of% @_root_.Risch.AlgC.M1.fibreOfN_π := rfl
#same_binders Adr54Check.T.fibreOfN_π _root_.Risch.AlgC.M1.fibreOfN_π

-- fibreOfN_prec: text of ADR 0054 amendment D (signed off 2026-11-23)
theorem fibreOfN_prec (F : FactorDeliverable) (C : Curve) (h : superM1 C = true) (π : PQ) (N : ℕ)
    (hN : 2 ≤ N) : ∀ w ∈ (fibreOfN F C π N).places, w.ys.length = N ∧ w.e ≤ C.n := by
  first | (apply _root_.Risch.AlgC.M1.fibreOfN_prec <;> assumption) | exact _root_.Risch.AlgC.M1.fibreOfN_prec
example : type_of% @Adr54Check.T.fibreOfN_prec = type_of% @_root_.Risch.AlgC.M1.fibreOfN_prec := rfl
#same_binders Adr54Check.T.fibreOfN_prec _root_.Risch.AlgC.M1.fibreOfN_prec

-- wdivFun_smul: text of ADR 0054 amendment D (signed off 2026-11-23)
theorem wdivFun_smul (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp) (k : ℤ) (m : Mults) :
    wdivFun C s (Mults.smul k m) = k • wdivFun C s m := by
  first | (apply _root_.Risch.AlgC.M1.wdivFun_smul <;> assumption) | exact _root_.Risch.AlgC.M1.wdivFun_smul
example : type_of% @Adr54Check.T.wdivFun_smul = type_of% @_root_.Risch.AlgC.M1.wdivFun_smul := rfl
#same_binders Adr54Check.T.wdivFun_smul _root_.Risch.AlgC.M1.wdivFun_smul

-- wdivFun_fibreOfN: text of ADR 0054 amendment D (signed off 2026-11-23)
theorem wdivFun_fibreOfN (F : FactorDeliverable) (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true)
    (hfib : ∀ fw ∈ s.fins, fw = fibreOf F C fw.π) (N' : ℕ) (hN : 2 ≤ N') (m : Mults) :
    checkSuppP C ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩ = true ∧
    checkMults ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩ m = checkMults s m ∧
    wdivFun C ⟨s.fins.map fun fw => fibreOfN F C fw.π N', s.inf⟩ m = wdivFun C s m := by
  first | (apply _root_.Risch.AlgC.M1.wdivFun_fibreOfN <;> assumption) | exact _root_.Risch.AlgC.M1.wdivFun_fibreOfN
example : type_of% @Adr54Check.T.wdivFun_fibreOfN = type_of% @_root_.Risch.AlgC.M1.wdivFun_fibreOfN := rfl
#same_binders Adr54Check.T.wdivFun_fibreOfN _root_.Risch.AlgC.M1.wdivFun_fibreOfN

-- embR_x: text of ADR 0054 amendment C's review L-1 (decided 2026-11-23: embR_x, embR_y proved and pinned)
theorem embR_x {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) :
    embR R (xF inp.C) = R.x := by
  first | (apply _root_.Risch.AlgC.M1.embR_x <;> assumption) | exact _root_.Risch.AlgC.M1.embR_x
example : type_of% @Adr54Check.T.embR_x = type_of% @_root_.Risch.AlgC.M1.embR_x := rfl
#same_binders Adr54Check.T.embR_x _root_.Risch.AlgC.M1.embR_x

-- embR_y: text of ADR 0054 amendment C's review L-1 (decided 2026-11-23: embR_x, embR_y proved and pinned)
theorem embR_y {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) :
    embR R (yF inp.C) = R.y := by
  first | (apply _root_.Risch.AlgC.M1.embR_y <;> assumption) | exact _root_.Risch.AlgC.M1.embR_y
example : type_of% @Adr54Check.T.embR_y = type_of% @_root_.Risch.AlgC.M1.embR_y := rfl
#same_binders Adr54Check.T.embR_y _root_.Risch.AlgC.M1.embR_y

-- dplace_over: text of ADR 0054 amendment C (signed off 2026-11-23)
theorem dplace_over {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hp : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (embR R a)).order ≠ 0) :
    ∃ (P : Place inp.C) (k : ℕ), DOver R p P k := by
  first | (apply _root_.Risch.AlgC.M1.dplace_over <;> assumption) | exact _root_.Risch.AlgC.M1.dplace_over
example : type_of% @Adr54Check.T.dplace_over = type_of% @_root_.Risch.AlgC.M1.dplace_over := rfl
#same_binders Adr54Check.T.dplace_over _root_.Risch.AlgC.M1.dplace_over

-- resDiv_spec: text of ADR 0054 amendment C (signed off 2026-11-23)
theorem resDiv_spec (F : FactorDeliverable) {inp : AlgInput} (hS : S1 inp)
    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] :
    1 ≤ (resDivOf F inp).1 ∧ checkSuppP inp.C (resDivOf F inp).2.1 = true ∧
    checkMults (resDivOf F inp).2.1 (resDivOf F inp).2.2 = true ∧
    Risch.G5.degW (resDivOf F inp).2.1 (resDivOf F inp).2.2 = 0 ∧
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) (P : Place inp.C)
      (k : ℕ), DOver R p P k →
      ((resDivOf F inp).1 : Ck) * p.res (R.gVal - g0Val R) =
        (k : Ck) * (wdivFun inp.C (resDivOf F inp).2.1 (resDivOf F inp).2.2 P : Ck) := by
  first | (apply _root_.Risch.AlgC.M1.resDiv_spec <;> assumption) | exact _root_.Risch.AlgC.M1.resDiv_spec F hS hlen
example : type_of% @Adr54Check.T.resDiv_spec = type_of% @_root_.Risch.AlgC.M1.resDiv_spec := rfl
#same_binders Adr54Check.T.resDiv_spec _root_.Risch.AlgC.M1.resDiv_spec

-- ordRed_sound: text of ADR 0054 amendment E (signed off 2026-11-23)
theorem ordRed_sound (p : ℕ) [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (hsep : SepRed p s f)
    (fuel N : ℕ) (hN : ordRed p C s m fuel = some N)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    1 ≤ N ∧ LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0 := by
  first | (apply _root_.Risch.AlgC.M1.ordRed_sound <;> assumption) | exact _root_.Risch.AlgC.M1.ordRed_sound
example : type_of% @Adr54Check.T.ordRed_sound = type_of% @_root_.Risch.AlgC.M1.ordRed_sound := rfl
#same_binders Adr54Check.T.ordRed_sound _root_.Risch.AlgC.M1.ordRed_sound

-- ordRed_complete: text of ADR 0054 amendment E (signed off 2026-11-23)
theorem ordRed_complete (p : ℕ) [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)]
    (f : PQ) (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (hsep : SepRed p s f)
    (fuel : ℕ) (hfuel : ordFuel p C.n f.natDegree ≤ fuel) :
    ∃ N, ordRed p C s m fuel = some N := by
  first | (apply _root_.Risch.AlgC.M1.ordRed_complete <;> assumption) | exact _root_.Risch.AlgC.M1.ordRed_complete
example : type_of% @Adr54Check.T.ordRed_complete = type_of% @_root_.Risch.AlgC.M1.ordRed_complete := rfl
#same_binders Adr54Check.T.ordRed_complete _root_.Risch.AlgC.M1.ordRed_complete

-- ordFuel_bound: text of ADR 0054 amendment E (signed off 2026-11-23)
open Classical in
theorem ordFuel_bound {K : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] [ExpChar K p] (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0)
    (F : Polynomial (ZMod p)) (hF : (F.map (algebraMap (ZMod p) K)).Separable)
    (hgcd : Nat.gcd n F.natDegree = 1)
    (D : PtK K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap (ZMod p) K)) P)
    (hdeg : degK D = 0) (hfrob : ∀ P, D (frobPt p P) = D P)
    (halg : ∀ ξ η, D (some (ξ, η)) ≠ 0 → IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ ordFuel p n F.natDegree ∧
      LinEqK n (F.map (algebraMap (ZMod p) K)) (N • D) 0 := by
  first | (apply _root_.Risch.AlgC.M1.ordFuel_bound <;> assumption) | exact _root_.Risch.AlgC.M1.ordFuel_bound
universe uK in
example : type_of% @Adr54Check.T.ordFuel_bound.{uK} = type_of% @_root_.Risch.AlgC.M1.ordFuel_bound.{uK} := rfl
#same_binders Adr54Check.T.ordFuel_bound _root_.Risch.AlgC.M1.ordFuel_bound

-- integrateM1_integral: M1g-a's statement (ADR 0054 amendment F's split; for the trust-base sign-off)
theorem integrateM1_integral {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (inp : AlgInput) (a : AlgAntider) (h : integrateM1 inp = .integral a)
    (R : AlgReal inp Ck L) : (AlgResult.integral a : AlgResult inp).Holds R := by
  first | (apply _root_.Risch.AlgC.M1.integrateM1_integral <;> assumption) | exact _root_.Risch.AlgC.M1.integrateM1_integral
example : type_of% @Adr54Check.T.integrateM1_integral = type_of% @_root_.Risch.AlgC.M1.integrateM1_integral := rfl
#same_binders Adr54Check.T.integrateM1_integral _root_.Risch.AlgC.M1.integrateM1_integral

-- integrateM1_ne_refused: M1g-a's statement (ADR 0054 amendment F's split; for the trust-base sign-off)
theorem integrateM1_ne_refused (inp : AlgInput) (hS1b : S1b inp) :
    ∀ why, integrateM1 inp ≠ .refused why := by
  first | (apply _root_.Risch.AlgC.M1.integrateM1_ne_refused <;> assumption) | exact _root_.Risch.AlgC.M1.integrateM1_ne_refused
example : type_of% @Adr54Check.T.integrateM1_ne_refused = type_of% @_root_.Risch.AlgC.M1.integrateM1_ne_refused := rfl
#same_binders Adr54Check.T.integrateM1_ne_refused _root_.Risch.AlgC.M1.integrateM1_ne_refused

-- completeOn_M1_of: M1g-a's statement (ADR 0054 amendment F's split; for the trust-base sign-off)
theorem completeOn_M1_of
    (hne : ∀ (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
      [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L),
      integrateM1 inp = .notElementary → ¬ Risch.HasElementaryIntegralAnyConstants L R.gVal) :
    CompleteOn S1b integrateM1 :=
  _root_.Risch.AlgC.M1.completeOn_M1_of hne
example : type_of% @Adr54Check.T.completeOn_M1_of = type_of% @_root_.Risch.AlgC.M1.completeOn_M1_of := rfl
#same_binders Adr54Check.T.completeOn_M1_of _root_.Risch.AlgC.M1.completeOn_M1_of

-- completeOn_M1 (M1-S20): the milestone's headline (the lead's decision after the TD-S spike: S1b; M1g-b)
theorem completeOn_M1 : CompleteOn S1b integrateM1 :=
  _root_.Risch.AlgC.M1.completeOn_M1
example : type_of% @Adr54Check.T.completeOn_M1 = type_of% @_root_.Risch.AlgC.M1.completeOn_M1 := rfl
#same_binders Adr54Check.T.completeOn_M1 _root_.Risch.AlgC.M1.completeOn_M1

-- principal_descent (M1-S25): text of ADR 0054 amendment F v3 (signed off 2026-11-23)
open Risch.GCInt in
theorem principal_descent {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (D : Divisor inp.C)
    (f : PQ) (hf : superF inp.C = some f) (p : ℕ) [Fact p.Prime]
    (hdeg : degK (liftDiv (p := p) inp.C f D) = 0)
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e →
      (q.φ u).order = (e : ℤ) * D P)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →
      (q.φ u).order = 0) :
    ∃ a : FF inp.C, PrincipalRel inp.C D 0 a :=
  _root_.Risch.AlgC.M1.principal_descent hS Ck L R D f hf p hdeg u hu hord hunseen
example : type_of% @Adr54Check.T.principal_descent = type_of% @_root_.Risch.AlgC.M1.principal_descent := rfl
#same_binders Adr54Check.T.principal_descent _root_.Risch.AlgC.M1.principal_descent

-- res_unseen (M1-S25a): text of ADR 0054 amendment F v3 (signed off 2026-11-23)
open Risch.GCInt in
theorem res_unseen {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (q : DPlace Ck L)
    (hq : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) :
    q.res (R.gVal - g0Val R) = 0 :=
  _root_.Risch.AlgC.M1.res_unseen hS Ck L R q hq
example : type_of% @Adr54Check.T.res_unseen = type_of% @_root_.Risch.AlgC.M1.res_unseen := rfl
#same_binders Adr54Check.T.res_unseen _root_.Risch.AlgC.M1.res_unseen

-- dplace_surj (M1-S25b): text of ADR 0054 amendment F v3 (signed off 2026-11-23)
open Risch.GCInt in
theorem dplace_surj {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (P : Place inp.C) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOver R q P e :=
  _root_.Risch.AlgC.M1.dplace_surj hS Ck L R P
example : type_of% @Adr54Check.T.dplace_surj = type_of% @_root_.Risch.AlgC.M1.dplace_surj := rfl
#same_binders Adr54Check.T.dplace_surj _root_.Risch.AlgC.M1.dplace_surj

-- powB_integral_Ck (M1-S25c): text of ADR 0054 amendment F v3 (signed off 2026-11-23)
open Risch.GCInt in
theorem powB_integral_Ck {inp : AlgInput} (hS : superM1 inp.C = true)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (z : L)
    (hz : IsIntegral (Algebra.adjoin Ck {R.x}) z) :
    ∃ b : Fin inp.C.n → Polynomial Ck, z = ∑ k : Fin inp.C.n, Polynomial.aeval R.x (b k) * R.y ^ (k : ℕ) :=
  _root_.Risch.AlgC.M1.powB_integral_Ck hS Ck L R z hz
example : type_of% @Adr54Check.T.powB_integral_Ck = type_of% @_root_.Risch.AlgC.M1.powB_integral_Ck := rfl
#same_binders Adr54Check.T.powB_integral_Ck _root_.Risch.AlgC.M1.powB_integral_Ck

-- integral_of_orders (M1-S25d): text of ADR 0054 amendment F v3 (signed off 2026-11-23)
open Risch.GCInt in
theorem integral_of_orders {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (z : L)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :
    IsIntegral (Algebra.adjoin Ck {R.x}) z :=
  _root_.Risch.AlgC.M1.integral_of_orders hS Ck L R z hz
example : type_of% @Adr54Check.T.integral_of_orders = type_of% @_root_.Risch.AlgC.M1.integral_of_orders := rfl
#same_binders Adr54Check.T.integral_of_orders _root_.Risch.AlgC.M1.integral_of_orders

end Adr54Check.T

/-! ## Definitions -/

namespace Adr54Check.D
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain
open Risch.AlgC.M1
open scoped Differential

-- sqfreeQ: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def sqfreeQ_C (T : PQ) : Bool := (CPolynomial.normXgcd T (CPolynomial.derivative T)).1 == 1
example : @sqfreeQ_C = @_root_.Risch.AlgC.M1.sqfreeQ := rfl

-- superM1: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def superM1_C (C : Curve) : Bool :=
  inScope5 C && match superF C with
    | some T => sqfreeQ T
    | none => false
example : @superM1_C = @_root_.Risch.AlgC.M1.superM1 := rfl

-- RationalResidues: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def RationalResidues_C (inp : AlgInput) : Prop :=
  ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
    p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)
example : @RationalResidues_C = @_root_.Risch.AlgC.M1.RationalResidues := rfl

-- S1: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def S1_C (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp
example : @S1_C = @_root_.Risch.AlgC.M1.S1 := rfl

-- ResidueFree: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def ResidueFree_C (inp : AlgInput) : Prop :=
  ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L), p.res R.gVal = 0
example : @ResidueFree_C = @_root_.Risch.AlgC.M1.ResidueFree := rfl

-- S10: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def S10_C (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ ResidueFree inp
example : @S10_C = @_root_.Risch.AlgC.M1.S10 := rfl

-- eisOf: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def eisOf_C (C : Curve) : EisW :=
  match superF C with
  | some T =>
    let g := CPolynomial.normXgcd T (CPolynomial.derivative T)
    ⟨T, -1, List.replicate C.n 0, g.2.1, g.2.2, 0, -1⟩
  | none => default
example : @eisOf_C = @_root_.Risch.AlgC.M1.eisOf := rfl

-- curveService: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def curveService_C : Service Curve EisW (fun C => superM1 C = true)
    (fun C => ∀ (Ck : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck],
      Irreducible (C.toPoly.map ((algebraMap (Polynomial Ck) (RatFunc Ck)).comp
        (Polynomial.mapRingHom (algebraMap ℚ Ck))))) where
  produce := eisOf
  check := checkEis
  sound C w h Ck _ _ _ := irreducible_of_checkEis C w h Ck
  complete := checkEis_eisOf
example : @curveService_C = @_root_.Risch.AlgC.M1.curveService := rfl

-- checkC01: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def checkC01_C (C : Curve) (B : OrderBasis) (c : MaxCert) : Bool :=
  let n := C.n
  let num (j : ℕ) : List PQ := B.num.getD j []
  let dall := denExcept B n n
  -- (c0) shape, nonzero denominators, det ≠ 0, 1 in the span
  C.Valid && B.num.length == n && B.den.length == n &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  mdet ((List.range n).map fun i => (List.range n).map fun j => lget (num j) i) n != 0 &&
  leqN n ((List.range n).foldl (fun acc j =>
      ladd acc (lscale (lget c.one j * denExcept B n j) (num j))) []) [dall] &&
  -- (c1) closure under multiplication
  (List.range n).all (fun i => (List.range n).all fun j =>
    leqN n (lscale dall (yreduce n C.low (lmul (num i) (num j))))
      (lscale (lget B.den i * lget B.den j) ((List.range n).foldl (fun acc k =>
        ladd acc (lscale (m3 c i j k * denExcept B n k) (num k))) [])))
example : @checkC01_C = @_root_.Risch.AlgC.M1.checkC01 := rfl

-- pshift: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def pshift_C (U : PQ) (e : ℕ) : PQ :=
  ((List.range (U.natDegree + 1 - e)).map fun i => pC (U.coeff (i + e)) * pX ^ i).sum
example : @pshift_C = @_root_.Risch.AlgC.M1.pshift := rfl

-- uvec: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def uvec_C (n k : ℕ) (c : PQ) : List PQ := (List.range n).map fun i => if i = k then c else 0
example : @uvec_C = @_root_.Risch.AlgC.M1.uvec := rfl

-- mcDiag: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def mcDiag_C (n : ℕ) (U : PQ) (a : List ℕ) : MaxCert :=
  { (default : MaxCert) with
    one := [1]
    m := (List.range n).map fun i => (List.range n).map fun j =>
      if i + j < n then uvec n (i + j) (pX ^ (a.getD (i + j) 0 - a.getD i 0 - a.getD j 0))
      else uvec n (i + j - n) (pshift U (a.getD i 0 + a.getD j 0 - a.getD (i + j - n) 0)) }
example : @mcDiag_C = @_root_.Risch.AlgC.M1.mcDiag := rfl

-- infA: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def infA_C (C : Curve) : List ℕ :=
  match superF C with
  | some T => (List.range C.n).map fun i => i * (C.n * C.infExp - T.natDegree) / C.n
  | none => []
example : @infA_C = @_root_.Risch.AlgC.M1.infA := rfl

-- biInf: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def biInf_C (C : Curve) : OrderBasis := ⟨(powB C.n).num, (infA C).map fun a => pX ^ a⟩
example : @biInf_C = @_root_.Risch.AlgC.M1.biInf := rfl

-- mcPow: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def mcPow_C (C : Curve) : MaxCert :=
  match superF C with
  | some T => mcDiag C.n T (List.replicate C.n 0)
  | none => default
example : @mcPow_C = @_root_.Risch.AlgC.M1.mcPow := rfl

-- mcInf: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def mcInf_C (C : Curve) : MaxCert := mcDiag C.n (-(C.atInf.low.getD 0 0)) (infA C)
example : @mcInf_C = @_root_.Risch.AlgC.M1.mcInf := rfl

-- checkSuppP: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def checkSuppP_C (C : Curve) (s : WSupp) : Bool :=
  let ps := s.fins.map (·.π)
  superM1 C && checkC01 C (powB C.n) (mcPow C) && checkC01 C.atInf (biInf C) (mcInf C) &&
  s.fins.all (checkFibre C (powB C.n)) && checkFibre C.atInf (biInf C) s.inf && s.inf.π == pX &&
  (List.range ps.length).all fun i => (List.range ps.length).all fun j => i == j || lget ps i != lget ps j
example : @checkSuppP_C = @_root_.Risch.AlgC.M1.checkSuppP := rfl

-- checkLP: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def checkLP_C (C : Curve) (s : WSupp) (m : Mults) (lc : LCert) : Bool :=
  let n := C.n
  let B := powB C.n
  let ps := s.fins.map (·.π)
  let r := s.fins.length
  let δ := piPow ps lc.dexp
  let h := piPow ps lc.hexp
  checkSuppP C s && checkMults s m &&
  lc.N.length == n && lc.N.all (·.length == n) && lc.S.length == n && lc.S.all (·.length == n) &&
  lc.d.length == n && lc.dexp.length == r && lc.hexp.length == r && lc.gexp.length == r &&
  lc.L.length == r &&
  -- K4
  meq (mmul lc.N lc.S n n n) ((mid n).map (·.map (h * δ * ·))) n n &&
  -- K4g
  ((s.fins.zip m.fin).zip lc.gexp).all (fun fmg => (fmg.1.1.places.zip fmg.1.2).all
    fun wm => wm.2 ≤ (fmg.2 * wm.1.e : ℕ)) &&
  -- K2, K5 at each fibre
  ((s.fins.zip m.fin).zip lc.L).all (fun fmL =>
    let fw := fmL.1.1
    let ms := fmL.1.2
    (fw.places.zip ms).all (fun wm => (List.range n).all fun j => memFin C B δ wm.1 wm.2 (colN lc.N n j)) &&
    leftInv fmL.2 (psiFin C B lc.N δ fw ms)) &&
  -- K2∞, K6
  (let (S, As) := infCoords C B lc.N δ lc.d
   (s.inf.places.zip m.inf).all (fun wm => As.all fun a => memInf C S wm.1 wm.2 a) &&
   leftInv lc.Linf (psiInf C S As s.inf m.inf))
example : @checkLP_C = @_root_.Risch.AlgC.M1.checkLP := rfl

-- checkPrinP: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def checkPrinP_C (C : Curve) (s : WSupp) (mD mE : Mults) (pc : PCert) : Bool :=
  let n := C.n
  let B := powB C.n
  let mc := mcPow C
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSuppP C s && checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))
example : @checkPrinP_C = @_root_.Risch.AlgC.M1.checkPrinP := rfl

-- upper: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def upper_C (inp : AlgInput) : AlgInput := { inp with num := 0 :: inp.num.drop 1 }
example : @upper_C = @_root_.Risch.AlgC.M1.upper := rfl

-- g0Val: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
noncomputable def g0Val_C {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : L :=
  R.vx (inp.num.getD 0 0) / R.vx inp.den
example : @g0Val_C = @_root_.Risch.AlgC.M1.g0Val := rfl

-- isMonoZ: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main)
def isMonoZ_C (P : PQ) : Bool := P != 0 && (List.range P.natDegree).all fun i => P.coeff i == 0
example : @isMonoZ_C = @_root_.Risch.AlgC.M1.isMonoZ := rfl

-- red: body of ADR 0054 amendment A item 4 (signed off 2026-11-22)
def red_C (inp : AlgInput) : AlgInput := { inp with num := yreduce inp.C.n inp.C.low inp.num }
example : @red_C = @_root_.Risch.AlgC.M1.red := rfl

-- resRational: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main), amended by item 4
def resRational_C (inp : AlgInput) : Bool :=  -- amended (amendment A item 4): on `red inp`
  (factorQ (resPolyQ (red inp))).all (fun fe => fe.1.natDegree == 1) &&
  (factorQ (resPoly (upper (red inp)))).all fun fe => fe.1.natDegree == 1
example : @resRational_C = @_root_.Risch.AlgC.M1.resRational := rfl

-- resZero: body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3; as on main), amended by item 4
def resZero_C (inp : AlgInput) : Bool :=  -- amended (amendment A item 4): on `red inp`
  isMonoZ (resPolyQ (red inp)) && isMonoZ (resPoly (upper (red inp)))
example : @resZero_C = @_root_.Risch.AlgC.M1.resZero := rfl

-- integrateM10: body of the build (M1-D20⁰; a placeholder in the draft), for the trust-base sign-off
def integrateM10_C (inp : AlgInput) : AlgResult inp :=
  if superM1 inp.C = false then .refused .outOfScope
  else if inp.den = 0 then .refused .zeroDenominator
  else if resZero inp = false then .refused .outOfScope
  else match (gcertOf (red inp)).lin with
    | .sol cs => .integral ⟨pX, sumAnti inp cs, []⟩
    | .incons _ => .notElementary
example : @integrateM10_C = @_root_.Risch.AlgC.M1.integrateM10 := rfl

-- clearExp: body of ADR 0054 amendment D (signed off 2026-11-23)
def clearExp_C (fw : FibreW) (ds : List ℤ) : ℕ :=
  ((fw.places.zip ds).map fun wd => (((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0
example : @clearExp_C = @_root_.Risch.AlgC.M1.clearExp := rfl

-- precPFin: body of ADR 0054 amendment D (signed off 2026-11-23)
def precPFin_C (s : WSupp) (mD : Mults) : Bool :=
  (s.fins.zip mD.fin).all fun fd =>
    (fd.1.places.zip fd.2).all fun wd =>
      decide (((clearExp fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2 < (wd.1.ys.length : ℤ) ∧
        clearExp fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)
example : @precPFin_C = @_root_.Risch.AlgC.M1.precPFin := rfl

-- precPInf: body of ADR 0054 amendment D (signed off 2026-11-23)
def precPInf_C (C : Curve) (s : WSupp) : Bool :=
  s.inf.places.all fun w => decide (w.e * C.infExp * (C.n - 1) < w.ys.length)
example : @precPInf_C = @_root_.Risch.AlgC.M1.precPInf := rfl

-- precP: body of ADR 0054 amendment D (signed off 2026-11-23)
def precP_C (C : Curve) (s : WSupp) (mD : Mults) : Bool := precPFin s mD && precPInf C s
example : @precP_C = @_root_.Risch.AlgC.M1.precP := rfl

-- Mults.smul: body of ADR 0054 amendment D (signed off 2026-11-23)
def Mults_smul_C (k : ℤ) (m : Mults) : Mults := Risch.G5.scaleM k m
example : @Mults_smul_C = @_root_.Risch.AlgC.M1.Mults.smul := rfl

-- fibreOfN (M1-D8ᴺ): signature of ADR 0054 amendment D (signed off 2026-11-23; body unpinned, a producer)
example : type_of% @_root_.Risch.AlgC.M1.fibreOfN = (FactorDeliverable → Curve → PQ → ℕ → FibreW) := rfl

-- DOver (M1-D22's predicate): body of ADR 0054 Appendix A (signed off 2026-11-22, draft v3)
def DOver_C {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (P : Place inp.C) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C P a = WithZero.exp (-j) →
    (p.φ (embR R a)).order = (k : ℤ) * j
example : @DOver_C = @_root_.Risch.AlgC.M1.DOver := rfl

-- resDivOf (M1-D22): signature of ADR 0054 Appendix A (signed off 2026-11-22; body unpinned, a producer)
example : type_of% @_root_.Risch.AlgC.M1.resDivOf = (FactorDeliverable → AlgInput → ℕ × WSupp × Mults) := rfl

-- SepRed: body of ADR 0054 amendment E (signed off 2026-11-23; item 6 as corrected)
def SepRed_C (p : ℕ) [Fact p.Prime] (s : WSupp) (f : PQ) : Prop :=
  (∀ fw ∈ s.fins, polyInt p fw.π = true) ∧
  (redPoly (p := p) (CPolynomial.toPoly (piProd s))).Separable ∧
  ∀ fw ∈ s.fins, CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f ∨
    IsCoprime (redPoly (p := p) (CPolynomial.toPoly fw.π)) (redPoly (p := p) (CPolynomial.toPoly f))
example : @SepRed_C = @_root_.Risch.AlgC.M1.SepRed := rfl

-- ordFuel: body of ADR 0054 amendment E (signed off 2026-11-23; Appendix A's text)
def ordFuel_C (p n d : ℕ) : ℕ := (n * (p ^ supGenus n d + 1) + n) ^ supGenus n d
example : @ordFuel_C = @_root_.Risch.AlgC.M1.ordFuel := rfl

-- solveRest: M1g-a's run body (M1-D20; for the trust-base sign-off)
def solveRest_C (inp : AlgInput) (J : AlgInput) (extra : List (PQ × AElt)) : AlgResult inp :=
  match ratCert J with
  | none => .refused .outOfScope
  | some rc =>
    match (gcertOf J).lin with
    | .sol cs => .integral ⟨pX, addAnti (gcertOf J).B.num.length (antiNs (gcertOf J) cs)
        (antiDd (gcertOf J)) rc.v.num rc.v.den, ratLogs rc ++ extra⟩
    | .incons _ => .notElementary
example : @solveRest_C = @_root_.Risch.AlgC.M1.solveRest := rfl

-- resBranch: M1g-b's run body (M1-D20, the remainder subtracting the rational logs too; the lead's decision, for re-sign-off)
def resBranch_C (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult inp :=
  match hT : superF J.C, hA : basePt J.C with
  | some T, some (x₀, y₀) =>
    let rd := resDivOf Risch.AlgC.F2.factorSystemNF J
    let B := max (witBound rd.2.1) (sepBound rd.2.1 T)
    let p := primeRun J.C T x₀ y₀ B (primeOfB_exists h hT hA B)
    haveI : Fact p.Prime :=
      ⟨prime_of_goodRed5 (primeRun_spec h hT hA B (primeOfB_exists h hT hA B)).2.1⟩
    match ordRed p J.C rd.2.1 rd.2.2 (ordFuel p J.C.n T.natDegree) with
    | none => .refused .outOfScope
    | some N =>
      let mN := Mults.smul N rd.2.2
      let s' := supportN Risch.AlgC.F2.factorSystemNF J.C rd.2.1 (precN J.C.n mN)
      match prinOf J.C s' mN with
      | none => .notElementary
      | some pc =>
        match ratCert J with
        | none => .refused .outOfScope
        | some rc =>
          let a : ℚ := 1 / ((rd.1 : ℚ) * N)
          _root_.Risch.AlgC.M1.solveRest inp (remIn J (remB2 J s' pc a rc.logs))
            (ratLogs rc ++ [(pC a, bAElt J.C.n ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])
  | _, _ => .refused .outOfScope
example : @resBranch_C = @_root_.Risch.AlgC.M1.resBranch := rfl

-- integrateM1: M1g-a's run body (M1-D20; for the trust-base sign-off)
def integrateM1_C (inp : AlgInput) : AlgResult inp :=
  if h : superM1 inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else if resRational inp = false then .refused .outOfScope
    else if isMonoZ (resPoly (upper (red inp))) then _root_.Risch.AlgC.M1.solveRest inp (red inp) []
    else _root_.Risch.AlgC.M1.resBranch inp (red inp) h
  else .refused .outOfScope
example : @integrateM1_C = @_root_.Risch.AlgC.M1.integrateM1 := rfl

end Adr54Check.D

namespace Adr54Check.DStruct
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5
open Risch.AlgC.M1

-- Service (M1-D4): constructor's type of ADR 0054 Appendix A (signed off 2026-11-22, draft v3)
example : type_of% @Service.mk = (∀ {α W : Type} {Scope Claim : α → Prop} (produce : α → W)
    (check : α → W → Bool), (∀ a w, check a w = true → Claim a) →
    (∀ a, Scope a → check a (produce a) = true) → Service α W Scope Claim) := rfl

end Adr54Check.DStruct

namespace Adr54Check.R2
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5
open Risch.AlgC.M1

/-! ## Rule R2: the run and the services, `#guard`ed on valid in-scope inputs

`superM1 C3 && resZero inp` with M1-S3 and M1-S13⁰ (both pinned above) puts each input below in
`S₁⁰` and makes it valid. -/

/-- `y² = x³ + 1`. -/
def C3 : Curve := ⟨2, [ofList [-1, 0, 0, -1], 0]⟩
def q (cs : List ℚ) : PQ := ofList cs

-- the curve service (M1-D6), through the instance: passes on `C3`, fails on a non-squarefree `T`
#guard curveService.check C3 (curveService.produce C3)
#guard !curveService.check ⟨2, [q [-1, -2, -1], 0]⟩ (curveService.produce ⟨2, [q [-1, -2, -1], 0]⟩)
-- the closed forms pass (c0)–(c1) (M1-S4c), and the entry points accept the run's data
#guard checkC01 C3 (powB 2) (mcPow C3) && checkC01 C3.atInf (biInf C3) (mcInf C3)
#guard checkSuppP C3 ⟨[], fibreInfOf C3⟩
#guard checkLP C3 ⟨[], fibreInfOf C3⟩ ⟨[], [4]⟩ (lcOf C3 ⟨[], fibreInfOf C3⟩ ⟨[], [4]⟩)
#guard checkPrinP C3 ⟨[], fibreInfOf C3⟩ ⟨[], [0]⟩ ⟨[], [0]⟩ ⟨[1, 0], [], [1, 0], []⟩

-- the run (M1-D20⁰): an `integral` (`(y)′ = 3x²y/(2(x³ + 1))`) and a `notElementary` (`∫ dx/y`)
def inpI : AlgInput := ⟨C3, [0, q [0, 0, 3]], q [2, 0, 0, 2]⟩
def inpN : AlgInput := ⟨C3, [0, 1], q [1, 0, 0, 1]⟩
#guard superM1 C3 && inpI.den != 0 && resZero inpI && inpN.den != 0 && resZero inpN
#guard match integrateM10 inpI with | .integral _ => true | _ => false
#guard match integrateM10 inpN with | .notElementary => true | _ => false
-- the fibre producer (M1-D8, F2's factorSystemNF): a ramified fibre and a degree-2 unramified one
-- pass `checkFibre`, over the `π` asked for (M1-S5, amendment B)
#guard checkFibre C3 (powB 2) (Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF C3 (q [1, -1, 1]))
#guard checkFibre C3 (powB 2) (Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF C3 (q [1, 0, 1]))
#guard (Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF C3 (q [1, 0, 1])).π == q [1, 0, 1]

-- `ordRed` (M1-D10, the M20 debt): `y² = x³ + 1`, `(−1, 0) − ∞` has order 2 and `(0, ±1) − ∞` order 3
-- (`ordRed_sound`/`ordRed_complete` pinned above); fuel below the order answers `none`
def sB : WSupp := ⟨[Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF C3 (q [1, 1])], fibreInfOf C3⟩
def sU : WSupp := ⟨[Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF C3 (q [0, 1])], fibreInfOf C3⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
#guard ordRed 7 C3 sB ⟨[[1]], [-1]⟩ 20 == some 2
#guard ordRed 7 C3 sU ⟨[[0, 1]], [-1]⟩ 20 == some 3
#guard ordRed 7 C3 sB ⟨[[1]], [-1]⟩ 1 == none

-- `integrateM1` (M1-D20, M1g-a), R2: an `integral` with the rational part's log (`1/x`), an
-- `integral` through the residue branch (`(y − 1)′/(y − 1)`: the log term and the rational log),
-- the residue branch's `y`-part alone, and a `notElementary` (`∫ dx/y`)
def logs? {inp : AlgInput} : AlgResult inp → Option ℕ
  | .integral a => some a.logs.length
  | _ => none
#guard logs? (integrateM1 ⟨C3, [q [1]], q [0, 1]⟩) == some 1
#guard logs? (integrateM1 ⟨C3, [q [3, 0, 0, 3], q [3]], q [0, 2, 0, 0, 2]⟩) == some 2
#guard logs? (integrateM1 ⟨C3, [0, q [3]], q [0, 2, 0, 0, 2]⟩) == some 1
#guard match integrateM1 inpI with | .integral _ => true | _ => false
#guard match integrateM1 inpN with | .notElementary => true | _ => false
-- M1g-b case (c): `(y − 1)′/(y − 1) + 1/y`: the log term, then the remainder `1/y` answers `notElementary`
#guard match integrateM1 ⟨C3, [q [3, 0, 0, 3], q [3, 2]], q [0, 2, 0, 0, 2]⟩ with | .notElementary => true | _ => false

end Adr54Check.R2
