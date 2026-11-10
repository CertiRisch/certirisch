import Risch

/-!
# ADRs 0011 and 0013: the signed-off statements, checked verbatim (H1–H12; G1–G10)

Each `example` is the statement text of ADR 0011's Appendix A (draft v2, signed off 2026-11-09),
copied verbatim (only `theorem NAME` replaced by `example` and the proof by the library
theorem). It fails to compile if a library theorem's statement drifts from the signed-off text.

-/

universe u

namespace Risch.Hyp.SignedOff

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- checkCurve_irreducible
set_option linter.unusedSectionVars false in
example {inp : HypInput} {c : HypCert} (h : checkCurve inp c = true)
    (K : Type) [Field K] [CharZero K] :
    let Pk : Polynomial K := (Frac.toRFEquiv inp.P).num.map (algebraMap ℚ K)
    Squarefree Pk ∧ 3 ≤ Pk.natDegree ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (algebraMap (Polynomial K) (RatFunc K) Pk)) :=
  checkCurve_irreducible h K

-- toH_sound
set_option linter.unusedSectionVars false in
example {inp : HypInput} (R : HypRealization inp C L) {e : XYExpr} {u : HElt}
    (h : toH inp.P e = some u) :
    e.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0) = R.ev u.a + R.ev u.b * R.y :=
  toH_sound R h

-- HypRealization.deriv
set_option linter.unusedSectionVars false in
example {inp : HypInput} (R : HypRealization inp C L)
    (hP : inp.P ≠ 0) (g : Lvl 0) :
    (R.ev g)′ = R.ev (D0 g) ∧ R.y′ = R.ev (D0 inp.P / (2 * inp.P)) * R.y :=
  HypRealization.deriv R hP g

-- checkLin_incons_sound
set_option linter.unusedSectionVars false in
example {inp : HypInput} {c : HypCert} {lam : List ℚ}
    (hc : checkCurve inp c = true)
    (hl : c.lin = .incons lam) (hlin : checkLin inp c = true) (b : Polynomial C)
    (hb : b = 0 ∨ (b.natDegree : ℤ) ≤ degBound inp c) :
    2 * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * Polynomial.derivative b
      + Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * b
      ≠ 2 * Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv (crOf inp c)).num :=
  checkLin_incons_sound hc hl hlin b hb

-- rischHyp_refused_iff
set_option linter.unusedSectionVars false in
example (prod : HypInput → Option HypCert) (inp : HypInput) :
    (rischHyp prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (∀ c, prod inp = some c →
      (rischHyp prod inp = .refused .notCurve ↔ checkCurve inp c = false) ∧
      (rischHyp prod inp = .refused .sourceMismatch ↔
        checkCurve inp c = true ∧ checkSrcH inp = false) ∧
      (rischHyp prod inp = .refused .hermiteRejected ↔
        checkCurve inp c = true ∧ checkSrcH inp = true ∧ isPoly (crOf inp c) = false) ∧
      (rischHyp prod inp = .refused .residueAtInfinity ↔
        checkCurve inp c = true ∧ checkSrcH inp = true ∧ isPoly (crOf inp c) = true ∧
        checkInf inp c = false) ∧
      (rischHyp prod inp = .refused .linRejected ↔
        checkCurve inp c = true ∧ checkSrcH inp = true ∧ isPoly (crOf inp c) = true ∧
        checkInf inp c = true ∧ checkLin inp c = false)) :=
  rischHyp_refused_iff prod inp

-- residueFree_algebraic (H5)
set_option linter.unusedSectionVars false in
example {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true)
    (hinf : pdeg inp.P % 2 = 1 ∨ resInfQ inp.P cp = 0)
    (he : HasElementaryIntegralAnyConstants L (R.ev cp / R.y)) :
    ∃ v : L, v′ = R.ev cp / R.y :=
  residueFree_algebraic hc R hp hinf he

-- antideriv_poly_bound (H6)
set_option linter.unusedSectionVars false in
example {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true) {v : L}
    (hv : v′ = R.ev cp / R.y) :
    ∃ (a : C) (b : Polynomial C),
      v = algebraMap C L a + (b.eval₂ (algebraMap C L) (R.ev (Lvl.x 0))) * R.y ∧
      (b = 0 ∨ (b.natDegree : ℤ) ≤ (pdeg cp : ℤ) + 1 - pdeg inp.P) ∧
      2 * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * Polynomial.derivative b
        + Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * b
        = 2 * Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv cp).num :=
  antideriv_poly_bound hc R hp hv

-- hasElementaryIntegral_odd_iff (H4)
set_option linter.unusedSectionVars false in
example {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) :
    (HasElementaryIntegral L (R.ev inp.A + R.ev inp.B * R.y) ↔
      HasElementaryIntegral L (R.ev inp.B * R.y)) ∧
    (HasElementaryIntegralAnyConstants L (R.ev inp.A + R.ev inp.B * R.y) ↔
      HasElementaryIntegralAnyConstants L (R.ev inp.B * R.y)) :=
  hasElementaryIntegral_odd_iff hc R

-- rischHyp_sound (H8)
set_option linter.unusedSectionVars false in
example (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) : (rischHyp prod inp).Holds R :=
  rischHyp_sound prod inp R

-- exists_hypRealization
set_option linter.unusedSectionVars false in
example {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealization inp C L) :=
  exists_hypRealization hc C

-- checkInf_indep
set_option linter.unusedSectionVars false in
example {inp : HypInput} {c₁ c₂ : HypCert} (h₁ : checkCurve inp c₁ = true)
    (hp₁ : isPoly (crOf inp c₁) = true) (hp₂ : isPoly (crOf inp c₂) = true) :
    checkInf inp c₁ = checkInf inp c₂ :=
  checkInf_indep h₁ hp₁ hp₂

-- checkLin_consistent
set_option linter.unusedSectionVars false in
example {inp : HypInput} {c₁ c₂ : HypCert}
    (h₁ : checkCurve inp c₁ && checkSrcH inp && isPoly (crOf inp c₁) && checkInf inp c₁ &&
      checkLin inp c₁ = true)
    (h₂ : checkCurve inp c₂ && checkSrcH inp && isPoly (crOf inp c₂) && checkInf inp c₂ &&
      checkLin inp c₂ = true)
    {b : Lvl 0} (hb : c₁.lin = .sol b) : ∀ lam, c₂.lin ≠ .incons lam :=
  checkLin_consistent h₁ h₂ hb

/-! ## ADR 0013 (signed off 2026-11-10): G1–G10, checked verbatim

Each `example` is the statement text of ADR 0013's Appendix A (draft v2 at `c2bbf73`), copied
verbatim (only `theorem NAME` replaced by `example` and the proof by the library theorem). -/

-- checkLog_liouville
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : HypInput} {c : HypLogCert}
    (hc : checkCurve inp c.toCert = true) (hl : checkLog inp c = true)
    (R : HypRealization inp C L) :
    R.ev inp.B * R.y = (R.ev c.w * R.y)′ + c.logVal R := by
  apply checkLog_liouville <;> assumption

-- checkLog_sound
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : HypInput} {c : HypLogCert}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
    (R : HypRealization inp C L) : HasElementaryIntegral L R.srcVal := by
  apply checkLog_sound <;> assumption

-- checkLog_srcVal
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : HypInput} {c : HypLogCert}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
    (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R := by
  apply checkLog_srcVal <;> assumption

-- rischHypB_sound
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L) :
    (rischHypB prodA prodL inp).Holds R := by
  apply rischHypB_sound <;> assumption

-- rischHypB_integralLog_elementary
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L)
    {c : HypLogCert} {h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true}
    (he : rischHypB prodA prodL inp = .integralLog c h) : HasElementaryIntegral L R.srcVal := by
  apply rischHypB_integralLog_elementary <;> assumption

-- rischHypB_stage2a
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    (h : ∀ why, rischHyp prodA inp ≠ .refused why) :
    rischHypB prodA prodL inp = .stage2a (rischHyp prodA inp) := by
  apply rischHypB_stage2a <;> assumption

-- rischHypB_refused_iff
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (why : HypRefuse) :
    (rischHypB prodA prodL inp = .refused why .noCertificate ↔
      rischHyp prodA inp = .refused why ∧ prodL inp = none) ∧
    (∀ c, prodL inp = some c →
      (rischHypB prodA prodL inp = .refused why .notCurve ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = false) ∧
      (rischHypB prodA prodL inp = .refused why .sourceMismatch ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = true ∧
          checkSrcH inp = false) ∧
      (rischHypB prodA prodL inp = .refused why .identityFails ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = true ∧
          checkSrcH inp = true ∧ checkLog inp c = false ∧
          ¬ ∃ c₂ lam, prodA (remInput inp c) = some c₂ ∧ checkRem inp c c₂ = true ∧
            c₂.lin = .incons lam)) := by
  apply rischHypB_refused_iff <;> assumption

-- checkLog_consistent
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : HypInput} {c₁ : HypLogCert} {c₂ : HypCert}
    (h₁ : checkCurve inp c₁.toCert && checkSrcH inp && checkLog inp c₁ = true)
    (h₂ : checkCurve inp c₂ && checkSrcH inp && isPoly (crOf inp c₂) && checkInf inp c₂ &&
      checkLin inp c₂ = true) : ∀ lam, c₂.lin ≠ .incons lam := by
  apply checkLog_consistent <;> assumption

-- checkRem_sound
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : HypInput} {c : HypLogCert} {c₂ : HypCert} {lam : List ℚ}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkRem inp c c₂ = true)
    (hl : c₂.lin = .incons lam) (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  apply checkRem_sound <;> assumption

-- checkRem_consistent
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : HypInput} {c : HypLogCert} {c₂ : HypCert} {lam : List ℚ}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkRem inp c c₂ = true)
    (hl : c₂.lin = .incons lam) :
    (∀ c₁ : HypLogCert, (checkCurve inp c₁.toCert && checkSrcH inp && checkLog inp c₁) = false) ∧
    (∀ c₃ : HypCert, checkCurve inp c₃ && checkSrcH inp && isPoly (crOf inp c₃) &&
      checkInf inp c₃ && checkLin inp c₃ = true → ∀ b, c₃.lin ≠ .sol b) := by
  apply checkRem_consistent <;> assumption

end Risch.Hyp.SignedOff
