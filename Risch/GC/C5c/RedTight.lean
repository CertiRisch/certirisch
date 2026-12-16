import Risch.GC.C5c.RedS5d

/-!
# ADR 0065 C5c-3, S5 part (e): tightness below `div g + d·x_∞`

On an accepted curve over any perfect field, for a nonzero polynomial `g` in `x` with `deg g ≤ d ≤ m`:
`Z = div g + d·x_∞` is effective of degree `n·d`, and `ℓ(m·x_∞) − ℓ(m·x_∞ − E) = deg E` for every `0 ≤ E ≤ Z`
(`tight_le`; by the sandwich, since `m·x_∞ − Z = (m − d)·x_∞ − div g`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K Polynomial

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)] {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

lemma xInf_nonneg : 0 ≤ xInf C := by
  rintro (v | w)
  · rw [xInf_inl]; exact le_rfl
  · rw [xInf_inr]; exact Nat.cast_nonneg _

/-- `Z = div g + d·x_∞ ≥ 0` for `deg g ≤ d`. -/
lemma polyZ_nonneg {g : Polynomial F} (hg : g ≠ 0) {d : ℕ} (hd : g.natDegree ≤ d) :
    0 ≤ divOf C (algebraMap (Polynomial F) (FF C) g) (algebraMap_poly_ne_zero hg) + (d : ℤ) • xInf C := by
  classical
  rw [divOf_poly hg]
  intro P
  have h1 : 0 ≤ ofFin (C := C) (zerosq C g) P := by
    rcases P with v | w
    · rw [ofFin_inl]; exact Nat.cast_nonneg _
    · rw [ofFin_inr]
  have h2 := xInf_nonneg (C := C) P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    smul_eq_mul] at h1 h2 ⊢
  have : (g.natDegree : ℤ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- **Tightness.** -/
theorem tight_le (hA : AC.checkAccept C B mc Bi mci δ = true) {g : Polynomial F} (hg : g ≠ 0) {d m : ℕ}
    (hdm : d ≤ m) (hm : ∀ j : Fin C.n, δ.getD j 0 ≤ (m - d : ℕ) + 1) {E : K.Divisor C} (hE : 0 ≤ E)
    (hEZ : E ≤ divOf C (algebraMap (Polynomial F) (FF C) g) (algebraMap_poly_ne_zero hg) + (d : ℤ) • xInf C) :
    (Module.finrank F (K.LSub C (m • xInf C)) : ℤ) - Module.finrank F (K.LSub C (m • xInf C - E)) =
      Divisor.deg C E := by
  set Z := divOf C (algebraMap (Polynomial F) (FF C) g) (algebraMap_poly_ne_zero hg) + (d : ℤ) • xInf C
  have hZ : m • xInf C - Z = (m - d : ℕ) • xInf C - divOf C _ (algebraMap_poly_ne_zero hg) := by
    simp only [Z]
    rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_sub hdm, sub_smul]; abel
  have h0 : m • xInf C - Z ≤ m • xInf C - E := sub_le_sub_left hEZ _
  have h2 : m • xInf C - E ≤ m • xInf C := sub_le_self _ hE
  have ht : (Module.finrank F (K.LSub C (m • xInf C)) : ℤ) - Module.finrank F (K.LSub C (m • xInf C - Z)) =
      Divisor.deg C (m • xInf C) - Divisor.deg C (m • xInf C - Z) := by
    rw [hZ, ell_sub_div_eq hA, ell_xInf_sub hA (Nat.sub_le m d) hm, deg_sub, deg_divOf hA, deg_nsmul, deg_nsmul,
      deg_xInf, Nat.cast_sub hdm]
    ring
  have := sandwich hA h0 h2 ht
  rw [this, deg_sub, sub_sub_cancel]

end Risch.GC.C5c
