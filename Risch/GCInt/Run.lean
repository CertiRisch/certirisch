import Risch.GCInt.GIS4

/-!
# ADR 0032 stage GI4: the run's refusals (GI-S8)
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly

namespace Risch.GCInt

open Risch.GC

/-- **GI-S8.** Each refusal occurs exactly when the checks fail in the run's order. -/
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
  simp only [rischGC]
  cases h1 : checkCurveG inp (prod inp) <;>
  cases h2 : checkSrcG inp (prod inp) <;>
  cases h3 : checkHerm inp.C (prod inp).B (prod inp).dw (prod inp).g (prod inp).hw <;>
  cases h4 : checkNil inp.C (prod inp).mc (prod inp).hw.r (prod inp).k (prod inp).Q <;>
  cases h5 : checkResInf inp.C (prod inp) <;>
  cases h6 : dInf inp.C (prod inp) <;>
  simp_all <;>
  try exact eq_comm
  all_goals
    rename_i mD
    cases h7 : checkL inp.C (prod inp).B (prod inp).mc (prod inp).Bi (prod inp).mci (prod inp).s mD (prod inp).lc <;>
    cases h8 : checkLinG inp.C.n (prod inp) <;>
    cases h9 : (prod inp).lin <;>
    simp_all <;>
    try exact eq_comm

end Risch.GCInt
