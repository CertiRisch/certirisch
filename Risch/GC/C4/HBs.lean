import Risch.GC.C4.ResDiv

/-!
# ADR 0065 §28.27 (A): the run discharges `hBs`

`hBs : checkMaxAt C.atInf Bs mcs = true` (the support pair's good reduction over `K`, which C6c-4b's amended S5–S7
take beside `SuppFacts … Bs mcs s`) holds for the run's support pair at infinity: `resDivC_spec_hermC` gives
`checkSuppK S C B mc Bi' mci' s = true` with `R2.finite C.atInf = some (Bi', mci')`, and `checkSuppK`'s second
conjunct is that `checkMaxAt` (`checkMaxAt_of_checkSuppK`). Added with the signed-off amendment (lead,
2026-12-19).
-/

open CompPoly Risch.GC Risch.GCInt Risch.GC.C2 Risch.GC.C3

namespace Risch.GC.C4
variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- `checkSuppK` carries `checkMaxAt` of its pair at infinity. -/
theorem checkMaxAt_of_checkSuppK {K W : Type} [Field K] [DecidableEq K] [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
    {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}
    (h : Risch.GC.K.checkSuppK S C B mc Bi mci s = true) : checkMaxAt C.atInf Bi mci = true := by
  unfold Risch.GC.K.checkSuppK at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- **`hBs` is discharged by the run**: on every input reaching the residue-divisor step (the hypotheses
of `resDivC_spec_hermC`), the run's support pair `R2.finite C.atInf = some (Bs, mcs)` satisfies `checkMaxAt`. -/
theorem hBs_of_run (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (g : BElt)
    (hg : g.d ≠ 0) (hrat : resRatC C B mc (hermC C B g).r = true) :
    ∃ Bs mcs, Risch.GC.R2.finite C.atInf = some (Bs, mcs) ∧ checkMaxAt C.atInf Bs mcs = true := by
  obtain ⟨m, s, mD, Bi, mci, -, hfin, -, -, -, hS, -⟩ := resDivC_spec_hermC hB hn hl g hg hrat
  exact ⟨Bi, mci, hfin, checkMaxAt_of_checkSuppK hS⟩

end Risch.GC.C4
