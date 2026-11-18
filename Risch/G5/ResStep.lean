import Risch.G5.SheetHom

/-!
# ADR 0038 P5: the residue step

`res_step`: for `Q ∈ ℚ[x][Y]` whose sheets `r ≠ 0` vanish to order `K` at `t = 0`, and
`Q_k = (Q − (x − x_A)ᴷ)ᵏ` whose `yʲ`-coordinate times `xⁱ` has degree `< kK − 1`, the coefficient
`kK − 1` of `(x_A + t)ⁱ·Y₀^{−j}·(Q(x_A + t, Y₀) − tᴷ)ᵏ` is `0`.

Summing `(x_A + t)ⁱ·Y_r^{−j}·Q_k(x_A + t, Y_r)` over the sheets `Y_r = ζʳY₀` leaves
`n·(x_A + t)ⁱ·b_j(x_A + t)` (the character sum keeps the `yʲ`-coordinate), a polynomial of degree
`< kK − 1`; on the sheets `r ≠ 0` each term vanishes to order `kK`. So does the sheet-`0` term.
No residue theorem on `C`.
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

lemma shHom_X_sub_C (xA : ℚ) : shHom (p := p) xA (X - Polynomial.C xA) = PowerSeries.X := by
  rw [shHom_apply, Polynomial.map_sub, map_X, map_C, sub_comp, X_comp, C_comp, eq_ratCast,
    add_sub_cancel_right, Polynomial.coe_X]

lemma coeff_shHom_eq_zero (xA : ℚ) (q : ℚ[X]) (m : ℕ) (hm : q.natDegree < m) :
    PowerSeries.coeff m (shHom (p := p) xA q) = 0 := by
  rw [shHom_apply, Polynomial.coeff_coe]
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_comp_le ?_)
  rw [natDegree_X_add_C, mul_one]
  exact lt_of_le_of_lt (natDegree_map_le) hm

/-- `n ∣ m + (n − 1)·j` for `m, j < n` iff `m = j`. -/
lemma dvd_char_iff {n m j : ℕ} (hm : m < n) (hj : j < n) : n ∣ m + (n - 1) * j ↔ m = j := by
  have hn : 0 < n := by omega
  have e : m + (n - 1) * j + j = m + n * j := by
    rw [Nat.sub_one_mul]; have := Nat.le_mul_of_pos_left j hn; omega
  constructor
  · intro hd
    have h4 : (m + (n - 1) * j + j) % n = j % n := by
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.1 hd, zero_add, Nat.mod_mod]
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hj] at h4
    exact h4
  · rintro rfl
    refine ⟨m, ?_⟩
    rw [Nat.sub_one_mul]; have := Nat.le_mul_of_pos_left m hn; omega

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

omit [Fact (Irreducible C.toPolyK)] in
lemma branch_pow (f : PQ) (xA : ℚ) (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (u : ℚ_[p]) (hu : u ^ C.n = 1) : (PowerSeries.C u * Y₀) ^ C.n = shiftQp p f xA := by
  rw [mul_pow, ← map_pow, hu, map_one, one_mul, hY]

omit [Fact (Irreducible C.toPolyK)] in
lemma sheetHom_C (f : PQ) (hf : superF C = some f) (xA : ℚ) (Y : PowerSeries ℚ_[p])
    (hY : Y ^ C.n = shiftQp p f xA) (a : ℚ[X]) :
    sheetHom C f hf xA Y hY (AdjoinRoot.mk C.toPoly (Polynomial.C a)) = shHom xA a := by
  rw [sheetHom, AdjoinRoot.lift_mk, eval₂_C]

omit [Fact (Irreducible C.toPolyK)] in
lemma sheetHom_congr (f : PQ) (hf : superF C = some f) (xA : ℚ) {Y Y' : PowerSeries ℚ_[p]}
    (hY : Y ^ C.n = shiftQp p f xA) (hY' : Y' ^ C.n = shiftQp p f xA) (h : Y = Y') :
    sheetHom C f hf xA Y hY = sheetHom C f hf xA Y' hY' := by
  subst h; rfl

omit [Fact (Irreducible C.toPolyK)] in
/-- **The residue step.** -/
theorem res_step (f : PQ) (hf : superF C = some f) (ζ : ℚ_[p]) (hζ : IsPrimitiveRoot ζ C.n)
    (xA : ℚ) (Y₀ Yinv : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA) (hYi : Y₀ * Yinv = 1)
    (Q : ℚ[X][X]) (K : ℕ) (hK : 1 ≤ K)
    (hsheet : ∀ r, 0 < r → r < C.n → ∀ i < K, PowerSeries.coeff i
      (sheetHom C f hf xA (PowerSeries.C (ζ ^ r) * Y₀)
        (branch_pow C f xA Y₀ hY _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]))
        (AdjoinRoot.mk C.toPoly Q)) = 0)
    (i j : ℕ) (hj : j < C.n) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : Polynomial.natDegree ((X : ℚ[X]) ^ i *
      coords C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ K)) ^ k) ⟨j, hj⟩) < k * K - 1 ∨
      (X : ℚ[X]) ^ i * coords C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ K)) ^ k) ⟨j, hj⟩ = 0) :
    PowerSeries.coeff (k * K - 1) (shHom xA ((X : ℚ[X]) ^ i) * Yinv ^ j *
      (sheetHom C f hf xA Y₀ hY (AdjoinRoot.mk C.toPoly Q) - PowerSeries.X ^ K) ^ k) = 0 := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  set n := C.n with hndef
  set Qk := (Q - Polynomial.C ((X - Polynomial.C xA) ^ K)) ^ k with hQk
  have hζr : ∀ r : ℕ, (ζ ^ r) ^ n = 1 := fun r => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  let Yr : ℕ → PowerSeries ℚ_[p] := fun r => PowerSeries.C (ζ ^ r) * Y₀
  have hYr : ∀ r, Yr r ^ n = shiftQp p f xA := fun r => branch_pow C f xA Y₀ hY _ (hζr r)
  let G : ℕ → PowerSeries ℚ_[p] := fun r => sheetHom C f hf xA (Yr r) (hYr r) (AdjoinRoot.mk C.toPoly Qk)
  -- `G r` both ways
  have hG1 : ∀ r, G r = (sheetHom C f hf xA (Yr r) (hYr r) (AdjoinRoot.mk C.toPoly Q) -
      PowerSeries.X ^ K) ^ k := by
    intro r
    simp only [G, hQk, map_pow, map_sub, sheetHom_C]
    rw [← map_sub (shHom xA), shHom_X_sub_C]
  have hG2 : ∀ r, G r = ∑ m : Fin n, shHom xA (coords C Qk m) * Yr r ^ (m : ℕ) := by
    intro r
    simp only [G]
    rw [← sheetExp_coords C f hf xA (Yr r) (hYr r) Qk, sheetExp]
    rfl
  let Yi : ℕ → PowerSeries ℚ_[p] := fun r => PowerSeries.C (ζ ^ (r * (n - 1))) * Yinv
  let T : ℕ → PowerSeries ℚ_[p] := fun r => shHom xA ((X : ℚ[X]) ^ i) * Yi r ^ j * G r
  -- the sum over the sheets keeps the `yʲ`-coordinate
  have hsum : ∑ r ∈ Finset.range n, T r =
      PowerSeries.C (n : ℚ_[p]) * shHom xA ((X : ℚ[X]) ^ i * coords C Qk ⟨j, hj⟩) := by
    have hterm : ∀ r m, shHom xA ((X : ℚ[X]) ^ i) * Yi r ^ j *
        (shHom xA (coords C Qk m) * Yr r ^ (m : ℕ)) =
        PowerSeries.C ((ζ ^ ((m : ℕ) + (n - 1) * j)) ^ r) *
          (shHom xA ((X : ℚ[X]) ^ i * coords C Qk m) * (Y₀ ^ (m : ℕ) * Yinv ^ j)) := by
      intro r m
      simp only [Yi, Yr, mul_pow, ← map_pow, map_mul]
      rw [show (ζ ^ ((m : ℕ) + (n - 1) * j)) ^ r = (ζ ^ (r * (n - 1))) ^ j * (ζ ^ r) ^ (m : ℕ) by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf]
      rw [map_mul]; ring
    simp only [T, hG2, Finset.mul_sum, hterm]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, geom_prim hζ, dvd_char_iff (Fin.isLt _) hj]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp only [ite_true]
      rw [← mul_pow, hYi, one_pow, mul_one]
    · intro m _ hm
      simp only [show ¬ ((m : ℕ) = j) from fun h => hm (Fin.ext h), ite_false, map_zero, zero_mul]
    · simp
  have hsum0 : PowerSeries.coeff (k * K - 1) (∑ r ∈ Finset.range n, T r) = 0 := by
    rw [hsum, PowerSeries.coeff_C_mul]
    rcases hdeg with hdeg | hdeg
    · rw [coeff_shHom_eq_zero xA _ _ hdeg, mul_zero]
    · rw [hdeg, map_zero, map_zero, mul_zero]
  -- the sheets `r ≠ 0` vanish to order `kK`
  have hother : ∀ r ∈ Finset.range n, r ≠ 0 → PowerSeries.coeff (k * K - 1) (T r) = 0 := by
    intro r hr hr0
    have hdvd : PowerSeries.X ^ K ∣
        sheetHom C f hf xA (Yr r) (hYr r) (AdjoinRoot.mk C.toPoly Q) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro i hi
      exact hsheet r (Nat.pos_of_ne_zero hr0) (Finset.mem_range.1 hr) i hi
    obtain ⟨A, hA⟩ := hdvd
    have hT : T r = PowerSeries.X ^ (k * K) *
        (shHom xA ((X : ℚ[X]) ^ i) * Yi r ^ j * (A - 1) ^ k) := by
      have hG1r := hG1 r
      rw [hA, show (PowerSeries.X : PowerSeries ℚ_[p]) ^ K * A - PowerSeries.X ^ K =
        PowerSeries.X ^ K * (A - 1) by ring, mul_pow, ← pow_mul] at hG1r
      show shHom xA ((X : ℚ[X]) ^ i) * Yi r ^ j * G r = _
      rw [hG1r, mul_comm K k]
      ring
    have hkK : 1 ≤ k * K := Nat.mul_le_mul hk hK
    rw [hT, PowerSeries.coeff_X_pow_mul']
    simp only [show ¬ (k * K ≤ k * K - 1) by omega, ite_false]
  -- so does sheet `0`
  rw [map_sum, Finset.sum_eq_single 0 hother (by simp; omega)] at hsum0
  have hT0 : T 0 = shHom xA ((X : ℚ[X]) ^ i) * Yinv ^ j *
      (sheetHom C f hf xA Y₀ hY (AdjoinRoot.mk C.toPoly Q) - PowerSeries.X ^ K) ^ k := by
    simp only [T, Yi, hG1, zero_mul, pow_zero, map_one, one_mul]
    rw [sheetHom_congr C f hf xA (hYr 0) hY (by simp [Yr])]
  rw [← hT0]; exact hsum0

end Risch.G5
