import Risch

/-!
# ADR 0011: the signed-off statements, checked verbatim (H1–H9 so far)

Each `example` is the statement text of ADR 0011's Appendix A (draft v2, signed off 2026-11-09),
copied verbatim (only `theorem NAME` replaced by `example` and the proof by the library
theorem). It fails to compile if a library theorem's statement drifts from the signed-off text.
Later stages add the rest.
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

end Risch.Hyp.SignedOff
