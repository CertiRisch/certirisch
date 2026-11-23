import Risch.AlgC.M1.Run
import Risch.AlgC.M1.FibreOf
import Risch.AlgC.F2.Deliver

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
(`checkFibre_fibreOf`) and amendment B's `fibreOf_π` and M1-S5c (`fibreOf_places`). Not built yet,
so not checked: M1-S4b (left M1⁰ by amendment A item 2), S9–S13, S18, S19, S20, S22, S23, and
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

end Adr54Check.R2
