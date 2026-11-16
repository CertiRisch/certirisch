import Risch.GCInt.Lin

/-!
# ADR 0032 stage GI4: GI-S5, the bound — orders of an antiderivative

* `NN_of_ld`: a Laurent series whose derivative has no pole has no pole.
* `GReal.NN_v_finite`: an antiderivative `v` of `r` (`v′ = r`) has no pole at any place where `x`
  has none (`r dx` has none there: `GReal.NN_r_finite`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

lemma NN_of_ld {Ck : Type*} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] {f : LaurentSeries Ck}
    (h : NN (ld f)) : NN f := by
  by_cases hf : f = 0
  · exact Or.inl hf
  by_cases ho : 0 ≤ f.order
  · exact Or.inr ho
  push Not at ho
  obtain ⟨hne, hord⟩ := order_ld hf (by omega)
  rcases h with h | h
  · exact absurd h hne
  · omega

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- **An antiderivative of `r` has no finite poles** (at every place where `x` has none). -/
theorem GReal.NN_v_finite (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    {v : L} (hv : v′ = R.eVal c.B c.hw.r) (p : DPlace Ck L) (hx : NN (p.φ R.x)) : NN (p.φ v) := by
  refine NN_of_ld ?_
  rw [p.deriv, hv]
  exact R.NN_r_finite c hc hh hn p hx

end Risch.GCInt
