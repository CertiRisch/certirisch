import Risch.TB.SatK
import Risch.TB.PureM
import Risch.Const.UniqK

/-!
# ADR 0055 stage 2b-ii-a′: L5 in the model

The model images of the descended tower's radicals (`embK`): an exp radical is its level variable
(`embK_rad_exp`); a monomial is a level-0 element times powers of exp variables (`embK_monL`); a
constant is `ιM` of a constant (`algebraMap_eq_ιM`). With `mo_pure` and `ord_dvd_of_pow` this gives
L5's two conclusions in the model (`l5_model`): every exp coordinate is integral, and at every root
the split radicals' coordinates sum to an integer, the unsplit radicals' and the constant's
contributions written out (review P3).
-/

namespace Risch.TB.L5

open Polynomial Risch Risch.S2 Risch.TB.AI Risch.TB.R3 Risch.TB.PM

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] (κ : K₀ →+* ℂ)

theorem algebraMap_eq_ιM : ∀ (n : ℕ) (c : ℂ), algebraMap ℂ (MO ℂ n) c = ιM n (RatFunc.C c)
  | 0, _ => rfl
  | n + 1, c => by
    rw [algebraMap_MO]
    show RatFunc.C (algC ℂ n c) = RatFunc.C (ιM n (RatFunc.C c))
    rw [← algebraMap_MO, algebraMap_eq_ιM n c]

theorem embK_upZ : ∀ (n : ℕ) (R : LvlK K₀ 0), embK ℂ κ n (upZ n R) = ιM n (embK ℂ κ 0 R)
  | 0, _ => rfl
  | n + 1, R => by rw [upZ_succ, embK_up, embK_upZ n]; rfl

theorem embK_rad_exp : ∀ {n : ℕ} (T : TowerK K₀ n) (j : Fin n), IsExpAt T j →
    embK ℂ κ n (T.rad j) = genM n j
  | _, .base, j, _ => Fin.elim0 j
  | m + 1, .snoc T st, j, hj => by
    refine Fin.lastCases (motive := fun j => IsExpAt (T.snoc st) j → embK ℂ κ (m + 1)
      ((T.snoc st).rad j) = genM (m + 1) j) (fun h => ?_) (fun i h => ?_) j hj
    · cases st with
      | log u hu => exact absurd h (not_isExpAt_log T u hu)
      | exp b =>
        rw [genM_last]
        simp only [TowerK.rad, Fin.lastCases_last]
        exact embK_t ℂ κ m
    · rw [rad_snoc_cs, embK_up, embK_rad_exp T i (isExpAt_of_snoc i.2 h), genM_castSucc]

/-- A monomial's model image: a level-0 element times powers of the exp variables. -/
theorem embK_monL {n : ℕ} {T : TowerK K₀ n} {v : LvlK K₀ n} (h : MonL T v) :
    ∃ R : RatFunc ℂ, R ≠ 0 ∧ ∃ k : Fin n → ℤ, embK ℂ κ n v = ιM n R * ∏ i, genM n i ^ k i := by
  obtain ⟨R₀, hR₀, k, hk, rfl, -⟩ := monL_decomp h
  refine ⟨embK ℂ κ 0 R₀, (_root_.map_ne_zero _).mpr hR₀, k, ?_⟩
  rw [map_mul, embK_upZ]
  congr 1
  unfold radProdK
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀]
  by_cases hi : k i = 0
  · rw [hi, zpow_zero, zpow_zero]
  · rw [embK_rad_exp κ T i (hk i hi)]

theorem prod_zpow_sum {M : Type*} [Field M] {g : M} (hg : g ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ j ∈ s, g ^ f j = g ^ ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hg]

theorem rm_sep {P : ℂ[X]} (hP : P ≠ 0) (hs : P.Separable) (α : ℂ) :
    (rootMultiplicity α P : ℤ) = if P.IsRoot α then 1 else 0 := by
  split_ifs with h
  · have h1 := rootMultiplicity_le_one_of_separable hs α
    have h2 := (rootMultiplicity_pos hP).mpr h
    omega
  · rw [rootMultiplicity_eq_zero h]; rfl

/-- **L5 in the model.** From `Yᴺ = γ · Π embK(radⱼ)^{aⱼ}`, with the split radicals `d·Pⱼ` (`Pⱼ`
separable), every other radical an exp variable or with `N ∣ aⱼ`: every exp coordinate is a multiple
of `N`, and at every root `α` the split radicals' coordinates sum to a multiple of `N`. -/
theorem l5_model {n : ℕ} {T₀ : TowerK K₀ n} (hT : TMon T₀) {N : ℕ} (hN : N ≠ 0) (Y : MO ℂ n) {γ : ℂ}
    (hγ : γ ≠ 0) (a : Fin n → ℤ)
    (hY : Y ^ N = algebraMap ℂ (MO ℂ n) γ * ∏ j, embK ℂ κ n (T₀.rad j) ^ a j)
    (P : Fin n → ℂ[X]) (spl : Fin n → Prop) [DecidablePred spl]
    (hspl : ∀ j, spl j → ∃ d : ℂ, d ≠ 0 ∧
      embK ℂ κ n (T₀.rad j) = ιM n (RatFunc.C d * algebraMap ℂ[X] (RatFunc ℂ) (P j)) ∧
      (P j).Separable ∧ P j ≠ 0)
    (hns : ∀ j, ¬ spl j → IsExpAt T₀ j ∨ (N : ℤ) ∣ a j) :
    (∀ j : Fin n, IsExpAt T₀ j → ¬ spl j → (N : ℤ) ∣ a j) ∧
      ∀ α : ℂ, (N : ℤ) ∣ ∑ j, if spl j then a j * (if (P j).IsRoot α then 1 else 0) else 0 := by
  classical
  -- each radical's model image: a level-0 part times exp variables
  have hrep : ∀ j, ∃ R : RatFunc ℂ, R ≠ 0 ∧ ∃ k : Fin n → ℤ,
      embK ℂ κ n (T₀.rad j) = ιM n R * ∏ i, genM n i ^ k i ∧
      (spl j → k = 0 ∧ ∃ d : ℂ, d ≠ 0 ∧ R = RatFunc.C d * algebraMap ℂ[X] (RatFunc ℂ) (P j)) ∧
      (¬ spl j → IsExpAt T₀ j → R = 1 ∧ k = Pi.single j 1) := by
    intro j
    by_cases hs : spl j
    · obtain ⟨d, hd, he, -, hP0⟩ := hspl j hs
      refine ⟨_, mul_ne_zero ((_root_.map_ne_zero _).mpr hd)
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hP0), 0,
        by simpa using he, fun _ => ⟨rfl, d, hd, rfl⟩, fun h => absurd hs h⟩
    · by_cases he : IsExpAt T₀ j
      · refine ⟨1, one_ne_zero, Pi.single j 1, ?_, fun h => absurd h hs, fun _ _ => ⟨rfl, rfl⟩⟩
        rw [embK_rad_exp κ T₀ j he, map_one, one_mul, Fintype.prod_eq_single j fun i hi => by
          rw [Pi.single_eq_of_ne hi, zpow_zero], Pi.single_eq_same, zpow_one]
      · obtain ⟨R, hR, k, hk⟩ := embK_monL κ (hT j)
        exact ⟨R, hR, k, hk, fun h => absurd h hs, fun _ h => absurd h he⟩
  choose R hR k hk hks hke using hrep
  -- the product
  set e : Fin n → ℤ := fun i => ∑ j, k j i * a j with he
  set W : RatFunc ℂ := RatFunc.C γ * ∏ j, R j ^ a j with hW
  have hW0 : W ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr hγ)
    (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hR j))
  have hY' : Y ^ N = ιM n W * ∏ i, genM n i ^ e i := by
    rw [hY, algebraMap_eq_ιM]
    simp only [hk, mul_zpow, Finset.prod_mul_distrib, ← map_zpow₀, ← map_prod, hW, map_mul]
    rw [mul_assoc]
    congr 2
    simp only [← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact prod_zpow_sum (genM_ne_zero n i) _ _
  obtain ⟨hdv, Z, hZ⟩ := mo_pure hN n Y W e hW0 hY'
  refine ⟨fun i hi hsi => ?_, fun α => ?_⟩
  · -- an exp coordinate
    have h1 := hdv i
    have h2 : (N : ℤ) ∣ e i - a i := by
      rw [he]
      have : a i = ∑ j : Fin n, (if j = i then a j else 0) := by simp
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j _ => ?_
      by_cases hs : spl j
      · rw [(hks j hs).1]
        have : j ≠ i := fun h => hsi (h ▸ hs)
        simp [this]
      · by_cases hej : IsExpAt T₀ j
        · rw [(hke j hs hej).2]
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne' hji, hji]
        · have hji : j ≠ i := fun h => hej (h ▸ hi)
          rw [if_neg hji, sub_zero]
          exact Dvd.dvd.mul_left ((hns j hs).resolve_left hej) _
    have := dvd_sub h1 h2
    simpa using this
  · -- the per-root statement
    set nm : Fin n → ℂ[X] := fun j => (R j).num
    set dn : Fin n → ℂ[X] := fun j => (R j).denom
    have hfam : RatFunc.C γ * ∏ i : Fin (n + n),
        algebraMap ℂ[X] (RatFunc ℂ) (Fin.append nm dn i) ^ (Fin.append a (fun j => -a j) i) = Z ^ N := by
      rw [← hZ, hW, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, zpow_neg]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      conv_rhs => rw [← RatFunc.num_div_denom (R j)]
      rw [div_zpow, div_eq_mul_inv]
    have hP0 : ∀ i, Fin.append nm dn i ≠ 0 := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact RatFunc.num_ne_zero (hR j)
      · rw [Fin.append_right]; exact (R j).denom_ne_zero
    have hord := ord_dvd_of_pow hN (Fin.append nm dn) hP0 _ hγ hfam α
    rw [Fin.sum_univ_add] at hord
    simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib] at hord
    have h3 : (N : ℤ) ∣ (∑ j, (a j * (rootMultiplicity α (nm j) : ℤ) - a j * rootMultiplicity α (dn j))) -
        ∑ j, (if spl j then a j * (if (P j).IsRoot α then 1 else 0) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j _ => ?_
      by_cases hs : spl j
      · obtain ⟨-, d, hd, hRj⟩ := hks j hs
        obtain ⟨-, -, -, hsep, hPj⟩ := hspl j hs
        have hRj' : R j = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C d * P j) := by
          rw [hRj, map_mul, RatFunc.algebraMap_C]
        have h1 : rootMultiplicity α (1 : ℂ[X]) = 0 := rootMultiplicity_eq_zero (by simp)
        simp only [nm, dn, hRj', RatFunc.num_algebraMap, RatFunc.denom_algebraMap, h1, if_pos hs]
        rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hd) hPj), rootMultiplicity_C, zero_add,
          rm_sep hPj hsep α]
        simp
      · rw [if_neg hs]
        by_cases hej : IsExpAt T₀ j
        · simp [nm, dn, (hke j hs hej).1]
        · rw [sub_zero, ← mul_sub]
          exact Dvd.dvd.mul_right ((hns j hs).resolve_left hej) _
    have := dvd_sub hord h3
    simpa using this

end Risch.TB.L5
