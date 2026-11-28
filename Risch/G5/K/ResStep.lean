import Risch.G5.K.SheetHom
import Risch.G5.Base.ResStep

/-!
# K0-3 step 5: ADR 0038 P5 over `K`: the residue step

`main`'s `res_step` and its lemmas with `algebraMap ℚ ℚ_[p]` replaced by `σ₀ : K →+* ℚ_[p]` (class σ
(kind 1), for every `σ₀`; through `shHomσ`, `sheetHomσ`). `dvd_char_iff` (generic) is reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable {p : ℕ} [Fact p.Prime]

lemma shHomσ_X_sub_C (σ₀ : K →+* ℚ_[p]) (xA : K) : shHomσ σ₀ xA (X - Polynomial.C xA) = PowerSeries.X := by
  rw [shHomσ_apply, Polynomial.map_sub, map_X, map_C, sub_comp, X_comp, C_comp,
    add_sub_cancel_right, Polynomial.coe_X]

lemma coeff_shHomσ_eq_zero (σ₀ : K →+* ℚ_[p]) (xA : K) (q : K[X]) (m : ℕ) (hm : q.natDegree < m) :
    PowerSeries.coeff m (shHomσ σ₀ xA q) = 0 := by
  rw [shHomσ_apply, Polynomial.coeff_coe]
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_comp_le ?_)
  rw [natDegree_X_add_C, mul_one]
  exact lt_of_le_of_lt (natDegree_map_le) hm

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

omit [Fact (Irreducible C.toPolyK)] in
lemma branch_powσ (σ₀ : K →+* ℚ_[p]) (f : Poly K) (xA : K) (Y₀ : PowerSeries ℚ_[p])
    (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA)
    (u : ℚ_[p]) (hu : u ^ C.n = 1) : (PowerSeries.C u * Y₀) ^ C.n = shiftQpσ σ₀ f xA := by
  rw [mul_pow, ← map_pow, hu, map_one, one_mul, hY]

omit [Fact (Irreducible C.toPolyK)] in
lemma sheetHomσ_C (σ₀ : K →+* ℚ_[p]) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (xA : K)
    (Y : PowerSeries ℚ_[p]) (hY : Y ^ C.n = shiftQpσ σ₀ f xA) (a : K[X]) :
    sheetHomσ C σ₀ f hf xA Y hY (AdjoinRoot.mk C.toPoly (Polynomial.C a)) = shHomσ σ₀ xA a := by
  rw [sheetHomσ, AdjoinRoot.lift_mk, eval₂_C]

omit [Fact (Irreducible C.toPolyK)] in
lemma sheetHomσ_congr (σ₀ : K →+* ℚ_[p]) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (xA : K)
    {Y Y' : PowerSeries ℚ_[p]}
    (hY : Y ^ C.n = shiftQpσ σ₀ f xA) (hY' : Y' ^ C.n = shiftQpσ σ₀ f xA) (h : Y = Y') :
    sheetHomσ C σ₀ f hf xA Y hY = sheetHomσ C σ₀ f hf xA Y' hY' := by
  subst h; rfl

omit [Fact (Irreducible C.toPolyK)] in
/-- **The residue step.** -/
theorem res_stepσ (σ₀ : K →+* ℚ_[p]) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (ζ : ℚ_[p]) (hζ : IsPrimitiveRoot ζ C.n)
    (xA : K) (Y₀ Yinv : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA) (hYi : Y₀ * Yinv = 1)
    (Q : K[X][X]) (K' : ℕ) (hK : 1 ≤ K')
    (hsheet : ∀ r, 0 < r → r < C.n → ∀ i < K', PowerSeries.coeff i
      (sheetHomσ C σ₀ f hf xA (PowerSeries.C (ζ ^ r) * Y₀)
        (branch_powσ C σ₀ f xA Y₀ hY _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]))
        (AdjoinRoot.mk C.toPoly Q)) = 0)
    (i j : ℕ) (hj : j < C.n) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : Polynomial.natDegree ((X : K[X]) ^ i *
      coordsK C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ K')) ^ k) ⟨j, hj⟩) < k * K' - 1 ∨
      (X : K[X]) ^ i * coordsK C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ K')) ^ k) ⟨j, hj⟩ = 0) :
    PowerSeries.coeff (k * K' - 1) (shHomσ σ₀ xA ((X : K[X]) ^ i) * Yinv ^ j *
      (sheetHomσ C σ₀ f hf xA Y₀ hY (AdjoinRoot.mk C.toPoly Q) - PowerSeries.X ^ K') ^ k) = 0 := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  set n := C.n with hndef
  set Qk := (Q - Polynomial.C ((X - Polynomial.C xA) ^ K')) ^ k with hQk
  have hζr : ∀ r : ℕ, (ζ ^ r) ^ n = 1 := fun r => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  let Yr : ℕ → PowerSeries ℚ_[p] := fun r => PowerSeries.C (ζ ^ r) * Y₀
  have hYr : ∀ r, Yr r ^ n = shiftQpσ σ₀ f xA := fun r => branch_powσ C σ₀ f xA Y₀ hY _ (hζr r)
  let G : ℕ → PowerSeries ℚ_[p] := fun r => sheetHomσ C σ₀ f hf xA (Yr r) (hYr r) (AdjoinRoot.mk C.toPoly Qk)
  -- `G r` both ways
  have hG1 : ∀ r, G r = (sheetHomσ C σ₀ f hf xA (Yr r) (hYr r) (AdjoinRoot.mk C.toPoly Q) -
      PowerSeries.X ^ K') ^ k := by
    intro r
    simp only [G, hQk, map_pow, map_sub, sheetHomσ_C]
    rw [← map_sub (shHomσ σ₀ xA), shHomσ_X_sub_C]
  have hG2 : ∀ r, G r = ∑ m : Fin n, shHomσ σ₀ xA (coordsK C Qk m) * Yr r ^ (m : ℕ) := by
    intro r
    simp only [G]
    rw [← sheetExp_coordsσ C σ₀ f hf xA (Yr r) (hYr r) Qk, sheetExpσ]
    rfl
  let Yi : ℕ → PowerSeries ℚ_[p] := fun r => PowerSeries.C (ζ ^ (r * (n - 1))) * Yinv
  let T : ℕ → PowerSeries ℚ_[p] := fun r => shHomσ σ₀ xA ((X : K[X]) ^ i) * Yi r ^ j * G r
  -- the sum over the sheets keeps the `yʲ`-coordinate
  have hsum : ∑ r ∈ Finset.range n, T r =
      PowerSeries.C (n : ℚ_[p]) * shHomσ σ₀ xA ((X : K[X]) ^ i * coordsK C Qk ⟨j, hj⟩) := by
    have hterm : ∀ r m, shHomσ σ₀ xA ((X : K[X]) ^ i) * Yi r ^ j *
        (shHomσ σ₀ xA (coordsK C Qk m) * Yr r ^ (m : ℕ)) =
        PowerSeries.C ((ζ ^ ((m : ℕ) + (n - 1) * j)) ^ r) *
          (shHomσ σ₀ xA ((X : K[X]) ^ i * coordsK C Qk m) * (Y₀ ^ (m : ℕ) * Yinv ^ j)) := by
      intro r m
      simp only [Yi, Yr, mul_pow, ← map_pow, map_mul]
      rw [show (ζ ^ ((m : ℕ) + (n - 1) * j)) ^ r = (ζ ^ (r * (n - 1))) ^ j * (ζ ^ r) ^ (m : ℕ) by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf]
      rw [map_mul]; ring
    simp only [T, hG2, Finset.mul_sum, hterm]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, G5.geom_prim hζ, G5.dvd_char_iff (Fin.isLt _) hj]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp only [ite_true]
      rw [← mul_pow, hYi, one_pow, mul_one]
    · intro m _ hm
      simp only [show ¬ ((m : ℕ) = j) from fun h => hm (Fin.ext h), ite_false, map_zero, zero_mul]
    · simp
  have hsum0 : PowerSeries.coeff (k * K' - 1) (∑ r ∈ Finset.range n, T r) = 0 := by
    rw [hsum, PowerSeries.coeff_C_mul]
    rcases hdeg with hdeg | hdeg
    · rw [coeff_shHomσ_eq_zero σ₀ xA _ _ hdeg, mul_zero]
    · rw [hdeg, map_zero, map_zero, mul_zero]
  -- the sheets `r ≠ 0` vanish to order `kK`
  have hother : ∀ r ∈ Finset.range n, r ≠ 0 → PowerSeries.coeff (k * K' - 1) (T r) = 0 := by
    intro r hr hr0
    have hdvd : PowerSeries.X ^ K' ∣
        sheetHomσ C σ₀ f hf xA (Yr r) (hYr r) (AdjoinRoot.mk C.toPoly Q) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro i hi
      exact hsheet r (Nat.pos_of_ne_zero hr0) (Finset.mem_range.1 hr) i hi
    obtain ⟨A, hA⟩ := hdvd
    have hT : T r = PowerSeries.X ^ (k * K') *
        (shHomσ σ₀ xA ((X : K[X]) ^ i) * Yi r ^ j * (A - 1) ^ k) := by
      have hG1r := hG1 r
      rw [hA, show (PowerSeries.X : PowerSeries ℚ_[p]) ^ K' * A - PowerSeries.X ^ K' =
        PowerSeries.X ^ K' * (A - 1) by ring, mul_pow, ← pow_mul] at hG1r
      show shHomσ σ₀ xA ((X : K[X]) ^ i) * Yi r ^ j * G r = _
      rw [hG1r, mul_comm K' k]
      ring
    have hkK : 1 ≤ k * K' := Nat.mul_le_mul hk hK
    rw [hT, PowerSeries.coeff_X_pow_mul']
    simp only [show ¬ (k * K' ≤ k * K' - 1) by omega, ite_false]
  -- so does sheet `0`
  rw [map_sum, Finset.sum_eq_single 0 hother (by simp; omega)] at hsum0
  have hT0 : T 0 = shHomσ σ₀ xA ((X : K[X]) ^ i) * Yinv ^ j *
      (sheetHomσ C σ₀ f hf xA Y₀ hY (AdjoinRoot.mk C.toPoly Q) - PowerSeries.X ^ K') ^ k := by
    simp only [T, Yi, hG1, zero_mul, pow_zero, map_one, one_mul]
    rw [sheetHomσ_congr C σ₀ f hf xA (hYr 0) hY (by simp [Yr])]
  rw [← hT0]; exact hsum0

end Risch.G5.K
