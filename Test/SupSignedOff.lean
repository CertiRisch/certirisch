import Risch

/-!
# ADR 0019: the signed-off statements, checked verbatim (all thirteen: H1′a–H12′)

Each `example` is the statement text of ADR 0019's Appendix A (draft v2, signed off 2026-11-11),
copied verbatim (only `theorem NAME` replaced by `example` and the proof by the library theorem).
It fails to compile if a library theorem's statement drifts from the signed-off text.
-/

universe u

namespace Risch.Super.SignedOff

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.Super
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- irreducible_X_pow_sub_of_squarefree
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {T : Polynomial K} (hT : Squarefree T) (hd : 1 ≤ T.natDegree) :
    Irreducible (Polynomial.X ^ n - Polynomial.C (algebraMap (Polynomial K) (RatFunc K) T)) :=
  irreducible_X_pow_sub_of_squarefree hn hT hd

-- checkCurve_irreducible
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : SupInput} {c : SupCert} (h : checkCurve inp c = true)
    (K : Type) [Field K] [CharZero K] :
    let Tk : Polynomial K := (Frac.toRFEquiv inp.T).num.map (algebraMap ℚ K)
    3 ≤ inp.n ∧ Squarefree Tk ∧ 2 ≤ Tk.natDegree ∧
      Irreducible (Polynomial.X ^ inp.n - Polynomial.C (algebraMap (Polynomial K) (RatFunc K) Tk)) :=
  checkCurve_irreducible h K

-- toS_sound
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {e : XYExpr} {u : SElt} (h : toS inp.n inp.T e = some u) :
    e.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0) =
      ((List.range inp.n).map fun k => R.ev (u.get k) * R.y ^ k).sum :=
  toS_sound hc R h

-- SupRealization.deriv
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) (g : Lvl 0) :
    (R.ev g)′ = R.ev (D0 g) ∧ R.y′ = R.ev (D0 inp.T / (((inp.n : ℚ) : Lvl 0) * inp.T)) * R.y :=
  SupRealization.deriv hc R g

-- checkLinK_incons_sound
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : SupInput} {c : SupCert} {k : ℕ} {lam : List ℚ}
    (hc : checkCurve inp c = true) (hk : k ∈ ks inp)
    (hl : (c.comp k).lin = .incons lam) (hlin : checkLinK inp c k = true) (b : Polynomial C)
    (hb : b = 0 ∨ (b.natDegree : ℤ) ≤ degBoundK inp c k) :
    (inp.n : Polynomial C) * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) *
        Polynomial.derivative b
      + (k : Polynomial C) *
        Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) * b
      ≠ (inp.n : Polynomial C) *
        Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv (crK inp c k)).num :=
  checkLinK_incons_sound hc hk hl hlin b hb

-- rischSup_refused_iff
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example (prod : SupInput → Option SupCert) (inp : SupInput) :
    (rischSup prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (∀ c, prod inp = some c →
      (rischSup prod inp = .refused .notCurve ↔ checkCurve inp c = false) ∧
      (rischSup prod inp = .refused .sourceMismatch ↔
        checkCurve inp c = true ∧ checkSrcS inp = false) ∧
      (∀ r, r ≠ .noCertificate → r ≠ .notCurve → r ≠ .sourceMismatch →
        (rischSup prod inp = .refused r ↔
          checkCurve inp c = true ∧ checkSrcS inp = true ∧
          (∀ k ∈ ks inp, compV inp c k ≠ .refuted) ∧ firstRefusal inp c = some r))) :=
  rischSup_refused_iff prod inp

-- hasElementaryIntegral_comp_iff
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : SupInput} {c : SupCert}
    (hc : checkCurve inp c = true) (R : SupRealization inp C L) (a : List (Lvl 0)) :
    (HasElementaryIntegral L ((List.range inp.n).map fun k => R.ev (a.getD k 0) * R.y ^ k).sum ↔
      ∀ k ∈ ks inp, HasElementaryIntegral L (R.ev (a.getD k 0) * R.y ^ k)) ∧
    (HasElementaryIntegralAnyConstants L
        ((List.range inp.n).map fun k => R.ev (a.getD k 0) * R.y ^ k).sum ↔
      ∀ k ∈ ks inp, HasElementaryIntegralAnyConstants L (R.ev (a.getD k 0) * R.y ^ k)) :=
  hasElementaryIntegral_comp_iff hc R a

-- residueFree_algebraic
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true) {k : ℕ} (hk : k ∈ ks inp)
    (hinf : infFree inp k = true)
    (he : HasElementaryIntegralAnyConstants L (R.ev cp / R.ev inp.T * R.y ^ k)) :
    ∃ v : L, v′ = R.ev cp / R.ev inp.T * R.y ^ k :=
  residueFree_algebraic hc R hp hk hinf he

-- antideriv_poly_bound
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true) {k : ℕ} (hk : k ∈ ks inp)
    {v : L} (hv : v′ = R.ev cp / R.ev inp.T * R.y ^ k) :
    ∃ (a : C) (b : Polynomial C),
      v = algebraMap C L a + (b.eval₂ (algebraMap C L) (R.ev (Lvl.x 0))) * R.y ^ k ∧
      (b = 0 ∨ (b.natDegree : ℤ) ≤ (pdeg cp : ℤ) + 1 - pdeg inp.T) ∧
      (inp.n : Polynomial C) * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) *
          Polynomial.derivative b
        + (k : Polynomial C) *
          Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) * b
        = (inp.n : Polynomial C) * Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv cp).num :=
  antideriv_poly_bound hc R hp hk hv

-- rischSup_sound
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example (prod : SupInput → Option SupCert) (inp : SupInput)
    (R : SupRealization inp C L) : (rischSup prod inp).Holds R :=
  rischSup_sound prod inp R

-- rischSup_hasElementaryIntegral
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example (prod : SupInput → Option SupCert) (inp : SupInput)
    (R : SupRealization inp C L) {c : SupCert}
    {h : checkCurve inp c && checkSrcS inp && (ks inp).all (fun k => compV inp c k == .integral)
      = true}
    (he : rischSup prod inp = .integral c h) : HasElementaryIntegral L R.srcVal :=
  rischSup_hasElementaryIntegral prod inp R he

-- exists_supRealization
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SupRealization inp C L) :=
  exists_supRealization hc C

-- rischSup_consistent
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
example (prod₁ prod₂ : SupInput → Option SupCert) (inp : SupInput)
    {c₁ : SupCert} {h₁ : _} (he₁ : rischSup prod₁ inp = .integral c₁ h₁)
    {c₂ : SupCert} {k : ℕ} {h₂ : _} : rischSup prod₂ inp ≠ .notElementary c₂ k h₂ :=
  rischSup_consistent prod₁ prod₂ inp he₁

end Risch.Super.SignedOff
