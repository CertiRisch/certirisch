import Risch

/-!
# ADR 0016: the signed-off statements, checked verbatim (Q1–Q9, Q4′, and Q1 in any universe)

Each `example` is the statement text of ADR 0016's Appendix A (draft v2, signed off 2026-11-10),
copied verbatim (only `theorem NAME` replaced by `example` and the proof by the library theorem).
Q4–Q7 and Q9 joined with S3; `checkIndep_sound_univ` (Q1 for a field in any universe) is the
library's statement, signed off retroactively by the lead (2026-11-10).
-/

universe u

namespace Risch.Sqrt.SignedOff

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.Sqrt
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- checkIndep_sound
set_option linter.unusedSectionVars false in
example {P : List (Lvl 0)} {c : IndepCert} (h : checkIndep P c = true)
    {n : ℕ} (hn0 : n ≠ 0) (hn : n < 2 ^ P.length) (K : Type) [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (f : RatFunc K) :
    f ^ 2 ≠ RatFunc.C a * iota (C := K) (radProd P n) :=
  checkIndep_sound h hn0 hn K ha f

-- checkIndep_sound_univ (signed off retroactively, lead, 2026-11-10)
set_option linter.unusedSectionVars false in
example {P : List (Lvl 0)} {c : IndepCert} (h : checkIndep P c = true)
    {n : ℕ} (hn0 : n ≠ 0) (hn : n < 2 ^ P.length) (K : Type*) [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (f : RatFunc K) :
    f ^ 2 ≠ RatFunc.C a * iota (C := K) (radProd P n) :=
  checkIndep_sound_univ h hn0 hn K ha f

-- SqRealization.srcVal_eq
set_option linter.unusedSectionVars false in
example {inp : SqInput} (R : SqRealization inp C L)
    (hs : checkSrcQ inp = true) :
    R.srcVal = ((List.range (2 ^ inp.P.length)).map fun n => R.ev (mqGet inp.comps n) * R.yS n).sum :=
  SqRealization.srcVal_eq R hs

-- checkComp_identity
set_option linter.unusedSectionVars false in
example {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    {n : ℕ} (hn : n < 2 ^ inp.P.length) {cc : CompCert} (hc : checkComp inp n cc = true)
    (R : SqRealization inp C L) :
    R.ev (mqGet inp.comps n) * R.yS n = R.compVal n cc :=
  checkComp_identity hi hn hc R

-- rischSq_hasElementaryIntegral
set_option linter.unusedSectionVars false in
example (prod : SqInput → Option SqCert) (inp : SqInput)
    (R : SqRealization inp C L) {c : SqCert}
    {h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true}
    (he : rischSq prod inp = .integral c h) : HasElementaryIntegral L R.srcVal :=
  rischSq_hasElementaryIntegral prod inp R he

-- rischSq_refused_iff
set_option linter.unusedSectionVars false in
example (prod : SqInput → Option SqCert) (inp : SqInput) :
    (rischSq prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischSq prod inp = .refused .notIndependent ↔
      ∃ c, prod inp = some c ∧ checkIndep inp.P c.indep = false) ∧
    (rischSq prod inp = .refused .sourceMismatch ↔
      ∃ c, prod inp = some c ∧ checkIndep inp.P c.indep = true ∧ checkSrcQ inp = false) ∧
    (rischSq prod inp = .refused .componentRejected ↔
      ∃ c, prod inp = some c ∧ checkIndep inp.P c.indep = true ∧ checkSrcQ inp = true ∧
        checkAllComps inp c = false ∧ ∀ r, c.refute = some r → checkRefute inp r = false) :=
  rischSq_refused_iff prod inp

-- rischSq_sound
set_option linter.unusedSectionVars false in
example (prod : SqInput → Option SqCert) (inp : SqInput)
    (R : SqRealization inp C L) : (rischSq prod inp).Holds R :=
  rischSq_sound prod inp R

-- split_iff
set_option linter.unusedSectionVars false in
example {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    (R : SqRealization inp C L) :
    HasElementaryIntegralAnyConstants L
        (((List.range (2 ^ inp.P.length)).map fun n => R.ev (mqGet inp.comps n) * R.yS n).sum) ↔
      ∀ n < 2 ^ inp.P.length,
        HasElementaryIntegralAnyConstants L (R.ev (mqGet inp.comps n) * R.yS n) :=
  split_iff hi R

-- descend
set_option linter.unusedSectionVars false in
example {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true) {n : ℕ}
    (hn0 : n ≠ 0) (hn : n < 2 ^ inp.P.length) (R : SqRealization inp C L)
    (h : HasElementaryIntegralAnyConstants L (R.ev (mqGet inp.comps n) * R.yS n))
    {L' : Type u} [Field L'] [Differential L'] [Algebra C L'] (R' : HypRealization (compHyp inp n) C L') :
    HasElementaryIntegralAnyConstants L' (R'.ev (mqGet inp.comps n) * R'.y) :=
  descend hi hn0 hn R h R'

-- exists_sqRealization
set_option linter.unusedSectionVars false in
example {inp : SqInput} {ci : IndepCert} (hi : checkIndep inp.P ci = true)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SqRealization inp C L) :=
  exists_sqRealization hi C

-- sq_consistent
set_option linter.unusedSectionVars false in
example {inp : SqInput} {c₁ c₂ : SqCert} {r : ℕ × HypCert}
    (h₁ : checkIndep inp.P c₁.indep && checkSrcQ inp && checkAllComps inp c₁ = true)
    (h₂ : checkIndep inp.P c₂.indep && checkSrcQ inp && checkRefute inp r = true) : False :=
  sq_consistent h₁ h₂

end Risch.Sqrt.SignedOff
