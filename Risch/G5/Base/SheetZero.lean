import Risch.G5.Base.DistCombine
import Risch.G5.Base.NormWdiv

/-! Moved verbatim from `Risch.G5.SheetZero` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

/-- Coprimality survives composition. -/
lemma IsCoprime.comp' {R : Type*} [CommRing R] {a b : R[X]} (h : IsCoprime a b) (g : R[X]) :
    IsCoprime (a.comp g) (b.comp g) := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u.comp g, v.comp g, ?_⟩
  rw [← mul_comp, ← mul_comp, ← add_comp, huv, one_comp]

end Risch.G5
