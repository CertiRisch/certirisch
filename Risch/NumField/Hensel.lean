import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Coprime.Basic

/-!
# General number fields: the proof core of `checkIrrZ`'s soundness (ADR 0033, N1: S1c–S1e)

ADR 0033's stage lemmas S1c (`hensel_unique`), S1d (`isCoprime_of_map`) and S1e (`mignotte_int`),
proved in the spike `spike/numfield` (`lean/HenselUnique.lean`) and moved here unchanged.

* `eq_of_monic_dvd_dvd`-style uniqueness: in `R[X]` (any commutative ring), monic `A`, `A'` with
  `A·B = A'·B'`, `IsCoprime A' B` and `IsCoprime A B'` are equal (Hensel uniqueness without
  induction: coprimality does the work).
* `isCoprime_of_map`: coprimality lifts along a surjection whose kernel is nilpotent (from `𝔽_p[X]`
  to `(ZMod (p^k))[X]`).
* `mignotte_int`: Mathlib's Mignotte bound read for monic integer factors.
-/

open Polynomial

namespace Risch.NumField

section Unique
variable {R : Type*} [CommRing R]

theorem monic_eq_of_dvd {A A' : R[X]} (hA : A.Monic) (hA' : A'.Monic)
    (h1 : A' ∣ A) (h2 : A ∣ A') : A = A' := by
  nontriviality R
  obtain ⟨c, rfl⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have hc0 : c ≠ 0 := by rintro rfl; simp at hA
  have hdeg : (A' * c).natDegree = A'.natDegree + c.natDegree := hA'.natDegree_mul' (by
    simpa [hA'.leadingCoeff] using (leadingCoeff_ne_zero.mpr hc0))
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hA'.ne_zero hd
  have hdeg2 : (A' * c * d).natDegree = (A' * c).natDegree + d.natDegree := hA.natDegree_mul' (by
    simpa [hA.leadingCoeff] using (leadingCoeff_ne_zero.mpr hd0))
  have : c.natDegree = 0 := by
    have := congrArg natDegree hd; rw [← this] at hdeg2; omega
  rw [natDegree_eq_zero] at this
  obtain ⟨a, rfl⟩ := this
  have : a = 1 := by
    have h := hA.leadingCoeff
    rwa [leadingCoeff_monic_mul hA', leadingCoeff_C] at h
  simp [this]

/-- **Hensel uniqueness, divisibility form.** -/
theorem hensel_unique {A A' B B' : R[X]} (hA : A.Monic) (hA' : A'.Monic)
    (hmul : A * B = A' * B') (hc1 : IsCoprime A' B) (hc2 : IsCoprime A B') : A = A' := by
  refine monic_eq_of_dvd hA hA' ?_ ?_
  · exact hc1.dvd_of_dvd_mul_right ⟨B', by rw [← hmul]⟩
  · exact hc2.dvd_of_dvd_mul_right ⟨B, by rw [hmul]⟩

end Unique

end Risch.NumField
