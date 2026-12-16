import Risch.GC.C5c.RedCompat

/-!
# ADR 0065 C5c-3, S4: the sandwich (§19.24, review M-2)

On an accepted curve over any perfect field: if `D₀ ≤ D ≤ D₂` and `ℓ` is tight on `D₀ ≤ D₂`
(`ℓ(D₂) − ℓ(D₀) = deg D₂ − deg D₀`), it is tight on `D ≤ D₂` (`sandwich`): `ell_cost` bounds each step by its degree.
Tight pairs: `ℓ(D − div a) = ℓ(D)` (`ell_sub_div_eq`), and `ℓ(m·x_∞) − ℓ(m'·x_∞) = n·(m − m')` once `m' + 1 ≥ δⱼ` for
every `j` (`ell_xInf_sub`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K Polynomial

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)] {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

/-- **The sandwich.** -/
theorem sandwich (hA : AC.checkAccept C B mc Bi mci δ = true) {D₀ D D₂ : K.Divisor C} (h0 : D₀ ≤ D) (h2 : D ≤ D₂)
    (ht : (Module.finrank F (K.LSub C D₂) : ℤ) - Module.finrank F (K.LSub C D₀) =
      Divisor.deg C D₂ - Divisor.deg C D₀) :
    (Module.finrank F (K.LSub C D₂) : ℤ) - Module.finrank F (K.LSub C D) = Divisor.deg C D₂ - Divisor.deg C D := by
  have a := (ell_le_of_le h2 (finiteDimensional_LSub hA D)).2
  have b := (ell_le_of_le h0 (finiteDimensional_LSub hA D₀)).2
  rw [deg_sub] at a b
  omega

/-- `ℓ(D − div a) = ℓ(D)`. -/
theorem ell_sub_div_eq (hA : AC.checkAccept C B mc Bi mci δ = true) (D : K.Divisor C) {a : FF C} (ha : a ≠ 0) :
    Module.finrank F (K.LSub C (D - divOf C a ha)) = Module.finrank F (K.LSub C D) := by
  refine le_antisymm (ell_sub_div_le hA D ha) ?_
  have := ell_sub_div_le hA (D - divOf C a ha) (inv_ne_zero ha)
  rwa [divOf_inv ha, sub_neg_eq_add, sub_add_cancel] at this

/-- `ℓ(m·x_∞) = n·(m + 1) − Σ δⱼ` once `m + 1 ≥ δⱼ` for every `j`. -/
lemma ell_xInf_eq (hA : AC.checkAccept C B mc Bi mci δ = true) (m : ℕ) (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ m + 1) :
    (Module.finrank F (K.LSub C (m • xInf C)) : ℤ) = C.n * (m + 1) - ∑ j : Fin C.n, δ.getD j 0 := by
  rw [finrank_LSub_xInf hA m]
  push_cast
  have : ∀ j : Fin C.n, ((lenN C δ m j : ℕ) : ℤ) = m - δ.getD j 0 + 1 := fun j => by
    simp only [lenN]; rw [Int.toNat_of_nonneg (by linarith [hm j])]
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- `ℓ(m·x_∞) − ℓ(m'·x_∞) = n·(m − m')` for `m ≥ m'` large. -/
theorem ell_xInf_sub (hA : AC.checkAccept C B mc Bi mci δ = true) {m m' : ℕ} (hmm : m' ≤ m)
    (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ m' + 1) :
    (Module.finrank F (K.LSub C (m • xInf C)) : ℤ) - Module.finrank F (K.LSub C (m' • xInf C)) = C.n * (m - m') := by
  rw [ell_xInf_eq hA m fun j => (hm j).trans (by omega), ell_xInf_eq hA m' hm]
  push_cast
  ring

end Risch.GC.C5c
