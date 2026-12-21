import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Coprime.Basic
import Risch.Lint.DroppedHyp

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

section Lift
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coprimality lifts along a surjective ring map whose kernel consists of nilpotents. -/
theorem isCoprime_of_map (φ : R →+* S) (hsurj : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 → IsNilpotent x) {a b : R} (h : IsCoprime (φ a) (φ b)) :
    IsCoprime a b := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨s, rfl⟩ := hsurj u
  obtain ⟨t, rfl⟩ := hsurj v
  have hn : IsNilpotent (s * a + t * b - 1) := hker _ (by simp [huv])
  have hu : IsUnit (s * a + t * b) := by
    have := hn.isUnit_add_one; simpa using this
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  exact ⟨w * s, w * t, by rw [← hw]; ring⟩

/-- The kernel of `(ZMod (p^k))[X] → (ZMod p)[X]` is nilpotent. -/
theorem ker_nilpotent (p k : ℕ) [NeZero p] (hk : 1 ≤ k) (x : (ZMod (p ^ k))[X])
    (hx : x.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) = 0) : IsNilpotent x := by
  rw [Polynomial.isNilpotent_iff]
  intro i
  have hc : ((x.coeff i).cast : ZMod p) = 0 := by
    have := congrArg (·.coeff i) hx; simpa using this
  refine ⟨k, ?_⟩
  have : (p : ZMod (p ^ k)) ∣ x.coeff i := by
    have h' : p ∣ (x.coeff i).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [ZMod.cast_eq_val] at hc; exact hc
    obtain ⟨d, hd⟩ := h'
    exact ⟨(d : ZMod (p ^ k)), by rw [← Nat.cast_mul, ← hd, ZMod.natCast_zmod_val]⟩
  obtain ⟨d, hd⟩ := this
  rw [hd, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

end Lift

section Bound

/-- **Mignotte for monic integer factors** (Mathlib's bound, read over `ℤ`):
if `g * h = f` in `ℤ[X]` with `h` monic, then `|gᵢ|² · 1 ≤ C(deg g, i)² · Σ fⱼ²`. -/
theorem mignotte_int {f g h : ℤ[X]} (hh : h.Monic) (hgh : g * h = f) (i : ℕ) :
    ((g.coeff i : ℝ)) ^ 2 ≤ (g.natDegree.choose i : ℝ) ^ 2 * ∑ j ∈ f.support, ((f.coeff j : ℝ)) ^ 2 := by
  set gC := g.map (Int.castRingHom ℂ)
  set hC := h.map (Int.castRingHom ℂ)
  set fC := f.map (Int.castRingHom ℂ)
  have h1 : 1 ≤ hC.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by simp [hC, (hh.map _).leadingCoeff])
  have hb := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i gC hC h1
  have hL := mahlerMeasure_le_sqrt_sum_sq_norm_coeff fC
  have hfC : gC * hC = fC := by simp [gC, hC, fC, ← Polynomial.map_mul, hgh]
  have hdeg : gC.natDegree = g.natDegree := natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have hsupp : fC.support = f.support := support_map_of_injective _ (RingHom.injective_int _)
  rw [hfC, hdeg] at hb
  have hcoeff : ‖gC.coeff i‖ = |(g.coeff i : ℝ)| := by simp [gC]
  rw [hcoeff] at hb
  have hsum : (∑ j ∈ fC.support, ‖fC.coeff j‖ ^ 2) = ∑ j ∈ f.support, ((f.coeff j : ℝ)) ^ 2 := by
    rw [hsupp]; refine Finset.sum_congr rfl fun j _ => ?_
    simp [fC, sq_abs]
  rw [hsum] at hL
  have h0 : 0 ≤ |(g.coeff i : ℝ)| := abs_nonneg _
  calc ((g.coeff i : ℝ)) ^ 2 = |(g.coeff i : ℝ)| ^ 2 := (sq_abs _).symm
    _ ≤ ((g.natDegree.choose i : ℝ) * √(∑ j ∈ f.support, ((f.coeff j : ℝ)) ^ 2)) ^ 2 := by
        gcongr; exact hb.trans (by gcongr)
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

end Bound

end Risch.NumField
