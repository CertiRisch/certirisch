import Risch.G5.RedBasic
import Risch.G5.Sheets

/-!
# G5c milestone 2 (C2a): the norm is the product over the sheets

* `mulMatG`: `mulMatK`'s body over any commutative ring (`mulMatK_eq`); it commutes with ring maps
  (`map_mulMatG`).
* `row_mulMatG`: for `yⁿ = F`, the row `(1, y, …, y^{n−1})` is a left eigenvector of the
  multiplication matrix, with eigenvalue `Σ bₖ yᵏ`.
* `det_mulMatG_eq_prod`: over a domain, with `n` distinct roots `y_j` of `Yⁿ = F`, the determinant
  (the norm) is `∏_j Σ_k bₖ y_jᵏ` (Vandermonde).
* `pow_eq_pow_unique'`: branch uniqueness when `n ≠ 0` in the field (any characteristic).
* `ordK_fibre`: over a field with a primitive `n`-th root of unity `ζ` and `n ≠ 0`, at a fibre
  `{(ξ, ζʲη)}` with `η ≠ 0`, the orders on the `n` sheets add up to the order of the norm at `ξ`.
-/

namespace Risch.G5

open Polynomial

section Generic

variable {R : Type*} [CommRing R]

/-- `mulMatK`'s body over any commutative ring. -/
def mulMatG (n : ℕ) (F : R) (b : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if h : j.1 ≤ i.1 then b ⟨i.1 - j.1, by omega⟩ else F * b ⟨i.1 + n - j.1, by omega⟩

lemma mulMatK_eq {K : Type*} [Field K] (n : ℕ) (F : K[X]) (b : Fin n → K[X]) :
    mulMatK n F b = mulMatG n F b := rfl

lemma map_mulMatG {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (F : R) (b : Fin n → R) :
    φ.mapMatrix (mulMatG n F b) = mulMatG n (φ F) (fun k => φ (b k)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mulMatG]
  split_ifs <;> simp

/-- `b` extended by `0` to `ℕ`. -/
def extN {n : ℕ} (b : Fin n → R) (k : ℕ) : R := if h : k < n then b ⟨k, h⟩ else 0

lemma extN_fin {n : ℕ} (b : Fin n → R) (k : Fin n) : extN b k = b k := by
  simp [extN, k.2]

/-- **The row `(yⁱ)` is a left eigenvector** of the multiplication matrix when `yⁿ = F`. -/
lemma row_mulMatG (n : ℕ) (F y : R) (hy : y ^ n = F) (b : Fin n → R) (j : Fin n) :
    ∑ i : Fin n, y ^ (i : ℕ) * mulMatG n F b i j = y ^ (j : ℕ) * ∑ k : Fin n, b k * y ^ (k : ℕ) := by
  have hL : ∀ i : Fin n, y ^ (i : ℕ) * mulMatG n F b i j =
      (fun i : ℕ => y ^ i * (if j.1 ≤ i then extN b (i - j) else F * extN b (i + n - j))) i := by
    intro i
    simp only [mulMatG]
    split_ifs with h
    · rw [extN, dite_eq_left_of_eq_true (eq_true (by omega))]
    · rw [extN, dite_eq_left_of_eq_true (eq_true (by omega))]
  have hR : ∀ k : Fin n, b k * y ^ (k : ℕ) = (fun k : ℕ => extN b k * y ^ k) k := fun k => by
    simp only [extN_fin]
  rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_congr rfl fun k _ => hR k,
    Fin.sum_univ_eq_sum_range (fun i => y ^ i * (if j.1 ≤ i then extN b (i - j) else
      F * extN b (i + n - j))) n,
    Fin.sum_univ_eq_sum_range (fun k => extN b k * y ^ k) n]
  have hj := j.2
  rw [← Finset.sum_range_add_sum_Ico _ (show (j : ℕ) ≤ n by omega),
    ← Finset.sum_range_add_sum_Ico _ (show n - j ≤ n by omega),
    Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, mul_add, add_comm]
  rw [show n - (n - (j : ℕ)) = j by omega]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [show (j : ℕ) ≤ j + m by omega, ite_true, show (j : ℕ) + m - j = m by omega, pow_add]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    simp only [show ¬ (j : ℕ) ≤ m by omega, ite_false, show m + n - j = n - j + m by omega]
    rw [show y ^ (j : ℕ) * (extN b (n - j + m) * y ^ (n - j + m)) =
      extN b (n - j + m) * (y ^ ((j : ℕ) + (n - j + m))) by ring]
    rw [show (j : ℕ) + (n - j + m) = n + m by omega, pow_add, hy]; ring

/-- **The norm is the product over the sheets**: over a domain, with `n` distinct roots `y_j` of
`Yⁿ = F`, `det (mulMatG n F b) = ∏_j Σ_k bₖ y_jᵏ`. -/
theorem det_mulMatG_eq_prod [IsDomain R] (n : ℕ) (F : R) (b : Fin n → R) (y : Fin n → R)
    (hy : ∀ j, y j ^ n = F) (hinj : Function.Injective y) :
    (mulMatG n F b).det = ∏ j, ∑ k : Fin n, b k * y j ^ (k : ℕ) := by
  set V := Matrix.vandermonde y
  have hVM : V * mulMatG n F b = Matrix.diagonal (fun j => ∑ k : Fin n, b k * y j ^ (k : ℕ)) * V := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, Matrix.vandermonde_apply]
    rw [row_mulMatG n F (y j) (hy j) b j', mul_comm]
  have hV : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
    exact sub_ne_zero.2 fun h => (ne_of_gt (Finset.mem_Ioi.1 hj)) (hinj h)
  have := congrArg Matrix.det hVM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (∏ j, _)] at this
  exact mul_left_cancel₀ hV this

end Generic

section Field

variable {K : Type*} [Field K]

/-- **Branch uniqueness** when `n ≠ 0` in `K`: `Uⁿ = Vⁿ`, `U(0) = V(0) ≠ 0` ⟹ `U = V`. -/
lemma pow_eq_pow_unique' (n : ℕ) (hn : (n : K) ≠ 0) (U V : PowerSeries K) (h : U ^ n = V ^ n)
    (h0 : PowerSeries.constantCoeff U = PowerSeries.constantCoeff V)
    (hne : PowerSeries.constantCoeff U ≠ 0) : U = V := by
  have hg := Commute.geom_sum₂_mul (Commute.all U V) n
  rw [h, sub_self] at hg
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero] at hn; exact absurd rfl hn
    · exact h
  have hc : PowerSeries.constantCoeff (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)) ≠ 0 := by
    rw [map_sum]
    simp only [map_mul, map_pow, ← h0]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [← pow_add, show i + (n - 1 - i) = n - 1 by have := Finset.mem_range.1 hi; omega]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero hn (pow_ne_zero _ hne)
  have hu : IsUnit (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit hc)
  exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 hg)

/-- The branch exists at an affine point with `η ≠ 0` (`n ≠ 0` in `K`). -/
lemma exists_brK (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (ξ η : K) (hη : η ≠ 0)
    (hP : η ^ n = F.eval ξ) :
    ∃ Y : PowerSeries K, Y ^ n = shiftK F ξ ∧ PowerSeries.constantCoeff Y = η := by
  refine exists_branch_n n _ η ?_ (Ne.isUnit (mul_ne_zero hn (pow_ne_zero _ hη)))
  rw [shiftK, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add, hP]

/-- `brK` is the branch at an affine point with `η ≠ 0`. -/
lemma brK_spec' (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (ξ η : K) (hη : η ≠ 0)
    (hP : η ^ n = F.eval ξ) :
    brK n F ξ η ^ n = shiftK F ξ ∧ PowerSeries.constantCoeff (brK n F ξ η) = η :=
  brK_spec n F ξ η (exists_brK n hn F ξ η hη hP)

/-- Any branch is `brK`. -/
lemma brK_eq (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (ξ η : K) (hη : η ≠ 0) (Y : PowerSeries K)
    (hY : Y ^ n = shiftK F ξ) (hY0 : PowerSeries.constantCoeff Y = η) : brK n F ξ η = Y := by
  have hP : η ^ n = F.eval ξ := by
    have := congrArg PowerSeries.constantCoeff hY
    rw [map_pow, hY0, shiftK, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C,
      zero_add] at this
    exact this
  obtain ⟨h1, h2⟩ := brK_spec' n hn F ξ η hη hP
  exact pow_eq_pow_unique' n hn _ _ (h1.trans hY.symm) (h2.trans hY0.symm) (by rw [h2]; exact hη)

/-- `shiftK` as a ring hom. -/
noncomputable def shiftRH (ξ : K) : K[X] →+* PowerSeries K :=
  (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.compRingHom (X + C ξ))

lemma shiftRH_apply (ξ : K) (P : K[X]) : shiftRH ξ P = shiftK P ξ := rfl

/-- **The shifted norm is the product over the sheets** (`Yⁿ = F(ξ + t)`, `Y(0) ≠ 0`, `ζ` a
primitive `n`-th root of unity). -/
lemma shiftK_nrmK (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (ξ : K) (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (Y : PowerSeries K) (hY : Y ^ n = shiftK F ξ) (hY0 : PowerSeries.constantCoeff Y ≠ 0) :
    shiftK (nrmK n F b) ξ =
      ∏ j : Fin n, ∑ k : Fin n, shiftK (b k) ξ * (PowerSeries.C ζ ^ (j : ℕ) * Y) ^ (k : ℕ) := by
  rw [← shiftRH_apply, nrmK, mulMatK_eq, RingHom.map_det, map_mulMatG]
  refine det_mulMatG_eq_prod n _ _ _ (fun j => ?_) (fun i j h => ?_)
  · rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) n, pow_mul, ← map_pow, hζ.pow_eq_one, map_one,
      one_pow, one_mul, hY]; rfl
  · have h' := congrArg PowerSeries.constantCoeff h
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_C] at h'
    exact Fin.ext (hζ.pow_inj i.2 j.2 (mul_right_cancel₀ hY0 h'))

/-- `ofENat` is additive. -/
lemma ofENat_add (a b : ℕ∞) : ofENat (a + b) = ofENat a + ofENat b := by
  cases a <;> cases b <;> simp [ofENat] <;> rfl

lemma ofENat_sum {ι : Type*} (s : Finset ι) (o : ι → ℕ∞) :
    ofENat (∑ i ∈ s, o i) = ∑ i ∈ s, ofENat (o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ofENat_add, ih]

lemma order_prod {ι : Type*} (s : Finset ι) (φ : ι → PowerSeries K) :
    (∏ i ∈ s, φ i).order = ∑ i ∈ s, (φ i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.order_mul, ih]

/-- **The orders on a fibre add up to the norm's order** (`n ≠ 0` in `K`, `ζ` a primitive `n`-th
root of unity, `η ≠ 0` on the curve). -/
theorem ordK_fibre (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X]) (ξ η : K) (hη : η ≠ 0)
    (hP : η ^ n = F.eval ξ) (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    ∑ j : Fin n, ordK n F b (some (ξ, ζ ^ (j : ℕ) * η)) = ofENat (shiftK (nrmK n F b) ξ).order := by
  obtain ⟨hY, hY0⟩ := brK_spec' n hn F ξ η hη hP
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by rintro rfl; exact hn (by simp))
  have hbr : ∀ j : Fin n, brK n F ξ (ζ ^ (j : ℕ) * η) = PowerSeries.C ζ ^ (j : ℕ) * brK n F ξ η :=
    fun j => brK_eq n hn F ξ _ (mul_ne_zero (pow_ne_zero _ hζ0) hη) _
      (by rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) n, pow_mul, ← map_pow, hζ.pow_eq_one, map_one,
        one_pow, one_mul, hY])
      (by rw [map_mul, map_pow, PowerSeries.constantCoeff_C, hY0])
  rw [shiftK_nrmK n F b ξ ζ hζ _ hY (by rw [hY0]; exact hη), order_prod, ofENat_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ordK, if_pos (mul_ne_zero (pow_ne_zero _ hζ0) hη), hbr j]

end Field

end Risch.G5
