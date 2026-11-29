import Risch.TB.Pure
import Risch.Tower.ModelOver

/-!
# ADR 0055 stage 2b-ii-a′: L5's purity step in the model

In the model `MO ℂ n` (iterated `RatFunc` over `ℂ(x)`), an `N`-th power equal to a level-0 element
times powers of the level variables forces every exponent to be a multiple of `N`, and the level-0
element to be a constant times an `N`-th power in `ℂ(x)` (`mo_pure`). So at every root `α`, the
level-0 element's order is a multiple of `N` (`ord_dvd_of_pow`): purity per root, which (Sat) turns
into integrality of the fractional coordinates.
-/

namespace Risch.TB.PM

open Polynomial Risch.TB.Pure

universe u

variable {F : Type u} [Field F] [CharZero F]

/-- The level-0 elements inside model level `n`. -/
noncomputable def ιM : (n : ℕ) → RatFunc F →+* MO F n
  | 0 => RingHom.id _
  | n + 1 => (RatFunc.C : MO F n →+* RatFunc (MO F n)).comp (ιM n)

/-- The level variables of model level `n` (`j`'s variable, lifted). -/
noncomputable def genM : (n : ℕ) → Fin n → MO F n
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (fun j => (RatFunc.C : MO F n →+* RatFunc (MO F n)) (genM n j))
      (RatFunc.X : RatFunc (MO F n))

theorem genM_ne_zero : ∀ (n : ℕ) (j : Fin n), genM (F := F) n j ≠ 0
  | 0, j => Fin.elim0 j
  | n + 1, j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · show (Fin.snoc (fun j => (RatFunc.C : MO F n →+* RatFunc (MO F n)) (genM n j))
        (RatFunc.X : RatFunc (MO F n)) : Fin (n + 1) → RatFunc (MO F n)) (Fin.last n) ≠ 0
      rw [Fin.snoc_last]; exact RatFunc.X_ne_zero
    · show (Fin.snoc (fun j => (RatFunc.C : MO F n →+* RatFunc (MO F n)) (genM n j))
        (RatFunc.X : RatFunc (MO F n)) : Fin (n + 1) → RatFunc (MO F n)) i.castSucc ≠ 0
      rw [Fin.snoc_castSucc]
      exact (_root_.map_ne_zero _).mpr (genM_ne_zero n i)

theorem genM_last (n : ℕ) : genM (F := F) (n + 1) (Fin.last n) = (RatFunc.X : RatFunc (MO F n)) := by
  show (Fin.snoc (fun j => (RatFunc.C : MO F n →+* RatFunc (MO F n)) (genM n j))
    (RatFunc.X : RatFunc (MO F n)) : Fin (n + 1) → RatFunc (MO F n)) (Fin.last n) = _
  rw [Fin.snoc_last]

theorem genM_castSucc (n : ℕ) (i : Fin n) :
    genM (F := F) (n + 1) i.castSucc = (RatFunc.C : MO F n →+* RatFunc (MO F n)) (genM n i) := by
  show (Fin.snoc (fun j => (RatFunc.C : MO F n →+* RatFunc (MO F n)) (genM n j))
    (RatFunc.X : RatFunc (MO F n)) : Fin (n + 1) → RatFunc (MO F n)) i.castSucc = _
  rw [Fin.snoc_castSucc]

/-- **Purity in the model**: `Y^N = ι(W) · Π genⱼ^{aⱼ}` with `W ≠ 0` forces `N ∣ aⱼ` and
`W = c · Z^N` in `F(x)`. -/
theorem mo_pure {N : ℕ} (hN : N ≠ 0) : ∀ (n : ℕ) (Y : MO F n) (W : RatFunc F) (a : Fin n → ℤ),
    W ≠ 0 → Y ^ N = ιM n W * ∏ j, genM n j ^ a j →
    (∀ j, (N : ℤ) ∣ a j) ∧ ∃ Z : RatFunc F, W = Z ^ N
  | 0, Y, W, a, _, h => by
    refine ⟨fun j => Fin.elim0 j, Y, ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
    exact h.symm
  | n + 1, Y, W, a, hW, h => by
    set A : MO F n := ιM n W * ∏ j : Fin n, genM n j ^ a j.castSucc with hA
    have hA0 : A ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr hW)
      (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (genM_ne_zero n j))
    have h' : (Y : RatFunc (MO F n)) ^ N = RatFunc.C A * RatFunc.X ^ a (Fin.last n) := by
      rw [h, Fin.prod_univ_castSucc, genM_last]
      simp only [genM_castSucc]
      rw [hA, map_mul, map_prod]
      simp only [map_zpow₀]
      rw [← mul_assoc]; rfl
    obtain ⟨k, hk, a', hy⟩ := pow_eq_C_mul_X_zpow hN hA0 h'
    have hX : (RatFunc.X : RatFunc (MO F n)) ≠ 0 := RatFunc.X_ne_zero
    have ha' : a' ^ N = A := by
      have e0 : ((RatFunc.C a' * RatFunc.X ^ k : RatFunc (MO F n))) ^ N =
          RatFunc.C A * RatFunc.X ^ a (Fin.last n) := by rw [← hy]; exact h'
      rw [mul_pow, ← map_pow, ← zpow_natCast (RatFunc.X ^ k), ← zpow_mul, hk, mul_comm (k : ℤ)] at e0
      exact RatFunc.C_injective (mul_right_cancel₀ (zpow_ne_zero _ hX) e0)
    obtain ⟨hdv, Z, hZ⟩ := mo_pure hN n a' W (fun j => a j.castSucc) hW (by rw [ha', hA])
    refine ⟨fun j => ?_, Z, hZ⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact ⟨k, hk⟩
    · exact hdv i

theorem rm_pow {p : F[X]} (hp : p ≠ 0) (α : F) :
    ∀ n : ℕ, rootMultiplicity α (p ^ n) = n * rootMultiplicity α p
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), rm_pow hp α n]; ring

/-- **Purity per root**: if `C c · Π Pⱼ^{bⱼ}` is an `N`-th power in `F(x)` (`c ≠ 0`, the `Pⱼ`
nonzero), then at every `α` the order `Σ bⱼ · ord_α Pⱼ` is a multiple of `N`. -/
theorem ord_dvd_of_pow {m N : ℕ} (hN : N ≠ 0) (P : Fin m → F[X]) (hP : ∀ j, P j ≠ 0) (b : Fin m → ℤ) {c : F}
    (hc : c ≠ 0) {Z : RatFunc F}
    (h : RatFunc.C c * ∏ j, algebraMap F[X] (RatFunc F) (P j) ^ b j = Z ^ N) (α : F) :
    (N : ℤ) ∣ ∑ j, b j * (rootMultiplicity α (P j) : ℤ) := by
  set bp : Fin m → ℕ := fun j => (b j).toNat
  set bn : Fin m → ℕ := fun j => (-b j).toNat
  have hb : ∀ j, b j = bp j - bn j := fun j => by simp only [bp, bn]; omega
  obtain ⟨hPp, rPp⟩ := rootMultiplicity_prod_pow P hP bp α Finset.univ
  obtain ⟨hPn, rPn⟩ := rootMultiplicity_prod_pow P hP bn α Finset.univ
  set Pp := ∏ j, P j ^ bp j
  set Pn := ∏ j, P j ^ bn j
  have hinj := IsFractionRing.injective F[X] (RatFunc F)
  have hden : Z.denom ≠ 0 := Z.denom_ne_zero
  have hZ0 : Z ≠ 0 := by
    rintro rfl
    rw [zero_pow hN] at h
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (Finset.prod_ne_zero_iff.mpr
      fun j _ => zpow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr (hP j))) h
  have hnum : Z.num ≠ 0 := RatFunc.num_ne_zero hZ0
  have hprod : ∏ j, algebraMap F[X] (RatFunc F) (P j) ^ b j =
      algebraMap F[X] (RatFunc F) Pp / algebraMap F[X] (RatFunc F) Pn := by
    simp only [Pp, Pn, map_prod, map_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hq : algebraMap F[X] (RatFunc F) (P j) ≠ 0 := (map_ne_zero_iff _ hinj).mpr (hP j)
    rw [hb j, zpow_sub₀ hq, zpow_natCast, zpow_natCast]
  have hpoly : Polynomial.C c * Pp * Z.denom ^ N = Z.num ^ N * Pn := by
    apply hinj
    have hZ : Z = algebraMap F[X] (RatFunc F) Z.num / algebraMap F[X] (RatFunc F) Z.denom :=
      (RatFunc.num_div_denom Z).symm
    rw [hprod, hZ, div_pow] at h
    have hPn0 : algebraMap F[X] (RatFunc F) Pn ≠ 0 := (map_ne_zero_iff _ hinj).mpr hPn
    have hd0 : algebraMap F[X] (RatFunc F) Z.denom ^ N ≠ 0 :=
      pow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr hden)
    simp only [map_mul, map_pow, ← RatFunc.algebraMap_C]
    rw [← RatFunc.algebraMap_C] at h
    field_simp at h
    linear_combination h
  have hL : Polynomial.C c * Pp * Z.denom ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) hPp) (pow_ne_zero _ hden)
  have hR : Z.num ^ N * Pn ≠ 0 := mul_ne_zero (pow_ne_zero _ hnum) hPn
  have hm := congrArg (rootMultiplicity α) hpoly
  rw [rootMultiplicity_mul hL, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hPp),
    rootMultiplicity_C, rootMultiplicity_mul hR, rPp, rPn, rm_pow hden, rm_pow hnum] at hm
  refine ⟨(rootMultiplicity α Z.num : ℤ) - rootMultiplicity α Z.denom, ?_⟩
  have hm' : ((∑ j, bp j * rootMultiplicity α (P j) : ℕ) : ℤ) + N * rootMultiplicity α Z.denom =
      N * rootMultiplicity α Z.num + ((∑ j, bn j * rootMultiplicity α (P j) : ℕ) : ℤ) := by
    exact_mod_cast (by simpa using hm)
  push_cast at hm'
  have hs : ∑ j, b j * (rootMultiplicity α (P j) : ℤ) =
      ∑ j, (bp j : ℤ) * rootMultiplicity α (P j) - ∑ j, (bn j : ℤ) * rootMultiplicity α (P j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb j]; ring
  rw [hs]; linarith

end Risch.TB.PM
