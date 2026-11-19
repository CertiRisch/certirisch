import Risch.G5.RiemWeight
import Risch.G5.RedFibre
import Risch.G5.RiemMap

/-!
# G5c milestone 3 (C1b): the conditions `ordK b P ≥ c` as linear conditions

For a point `P` of `yⁿ = F` over a field `L` and `c ∈ ℕ`, a `k`-linear map
`Φ : (Fin n → k[X]) → (Fin c → L)` whose kernel lies in `{b : ordK b P ≥ c}` (`exists_cond`):
* at `η ≠ 0`: the first `c` Taylor coefficients of the branch sum `Σ bⱼ(ξ + t)·Yʲ`;
* at a branch point `(ξ, 0)` (`F(ξ) = 0`): the first `e_j = ⌈(c − j)/n⌉` Taylor coefficients of each
  `bⱼ` at `ξ`, `Σ e_j = c` (`sum_range_add_div`). The kernel's `bⱼ` are divisible by `(x − ξ)^{e_j}`,
  and then `(x − ξ)^c` divides the norm (`nrmK_dvd`: each term of the determinant has
  `n·ord ≥ Σᵢ (c − σ(i) + i) = n·c`).
-/

namespace Risch.G5

open Polynomial

section NrmDvd

variable {K : Type*} [Field K]

/-- **The norm at a branch point.** If `(x − ξ) ∣ F` and `(x − ξ)^{e_j} ∣ bⱼ` with
`c ≤ n·e_j + j`, then `(x − ξ)^c` divides the norm. -/
lemma nrmK_dvd (n : ℕ) (hn : 0 < n) (F : K[X]) (b : Fin n → K[X]) (ξ : K) (c : ℕ)
    (hF : (X - C ξ) ∣ F) (e : Fin n → ℕ) (hb : ∀ j, (X - C ξ) ^ e j ∣ b j)
    (he : ∀ j : Fin n, c ≤ n * e j + j) : (X - C ξ) ^ c ∣ nrmK n F b := by
  classical
  set t : K[X] := X - C ξ
  -- the guaranteed exponent of the entry `(r, s)`
  let a : Fin n → Fin n → ℕ := fun r s =>
    if h : s.1 ≤ r.1 then e ⟨r.1 - s.1, by omega⟩ else 1 + e ⟨r.1 + n - s.1, by omega⟩
  have hentry : ∀ r s, t ^ a r s ∣ mulMatK n F b r s := by
    intro r s
    simp only [a, mulMatK]
    split_ifs with h
    · exact hb _
    · rw [pow_add, pow_one]; exact mul_dvd_mul hF (hb _)
  have hbound : ∀ r s : Fin n, (c : ℤ) + s - r ≤ n * (a r s : ℤ) := by
    intro r s
    simp only [a]
    split_ifs with h
    · have := he ⟨r.1 - s.1, by omega⟩
      simp only at this
      have h' : ((r.1 - s.1 : ℕ) : ℤ) = r.1 - s.1 := by push_cast [Nat.cast_sub h]; ring
      have := (Nat.cast_le (α := ℤ)).2 this
      push_cast at this
      rw [h'] at this
      linarith
    · have := he ⟨r.1 + n - s.1, by omega⟩
      simp only at this
      have hlt : s.1 ≤ r.1 + n := by omega
      have h' : ((r.1 + n - s.1 : ℕ) : ℤ) = r.1 + n - s.1 := by push_cast [Nat.cast_sub hlt]; ring
      have := (Nat.cast_le (α := ℤ)).2 this
      push_cast at this
      rw [h'] at this
      push_cast
      linarith
  rw [nrmK, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  have hprod : t ^ (∑ i, a (σ i) i) ∣ ∏ i, mulMatK n F b (σ i) i := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hentry _ _
  refine (pow_dvd_pow t ?_).trans hprod
  -- `n·Σ a ≥ Σ (c + i − σ i) = n·c`
  have hsum : ((n : ℤ) * c) ≤ n * ((∑ i, a (σ i) i : ℕ) : ℤ) := by
    have h1 : ∑ i : Fin n, ((c : ℤ) + i - σ i) = n * c := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ (fun i : Fin n => ((i : ℕ) : ℤ))]
      simp
    rw [← h1]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hbound (σ i) i
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  exact_mod_cast le_of_mul_le_mul_left hsum hn'

end NrmDvd

/-- `e_j = ⌈(c − j)/n⌉`: `c ≤ n·e_j + j`. -/
lemma le_mul_ceil (n c j : ℕ) (hn : 0 < n) (_hj : j < n) : c ≤ n * ((c + n - 1 - j) / n) + j := by
  have := Nat.lt_div_mul_add (a := c + n - 1 - j) hn
  rw [mul_comm]
  omega

/-- `Σ_j ⌈(c − j)/n⌉ = c`. -/
lemma sum_ceil (n c : ℕ) (hn : 0 < n) : ∑ j ∈ Finset.range n, (c + n - 1 - j) / n = c := by
  have h1 : ∑ j ∈ Finset.range n, (c + n - 1 - j) / n =
      ∑ j ∈ Finset.range n, (fun j => (c + j) / n) (n - 1 - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only
    congr 1
    omega
  rw [h1]
  exact (Finset.sum_range_reflect (fun j => (c + j) / n) n).trans (sum_range_add_div n hn c)

section Order

variable {K : Type*} [Field K]

lemma ofENat_top : ofENat ⊤ = ⊤ := rfl

lemma ofENat_ge (c : ℕ) (o : ℕ∞) (h : (c : ℕ∞) ≤ o) : ((c : ℤ) : WithTop ℤ) ≤ ofENat o := by
  induction o using ENat.recTopCoe with
  | top => exact ofENat_top ▸ le_top
  | coe m =>
    change ((c : ℤ) : WithTop ℤ) ≤ ((m : ℤ) : WithTop ℤ)
    exact WithTop.coe_le_coe.2 (Nat.cast_le.2 (ENat.coe_le_coe.1 h))

/-- At `η ≠ 0`: vanishing of the first `c` coefficients of the branch sum gives order `≥ c`. -/
lemma ordK_nonbranch_ge (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (ξ η : K) (hη : η ≠ 0) (c : ℕ)
    (hb : ∀ i < c, PowerSeries.coeff i (∑ j : Fin n, shiftK (b j) ξ * brK n F ξ η ^ (j : ℕ)) = 0) :
    ((c : ℤ) : WithTop ℤ) ≤ ordK n F b (some (ξ, η)) := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  exact ofENat_ge c _ (PowerSeries.nat_le_order _ c hb)

/-- At a branch point `(ξ, 0)`, `F(ξ) = 0`: vanishing of the first `⌈(c − j)/n⌉` Taylor
coefficients of each `bⱼ` gives order `≥ c`. -/
lemma ordK_branch_ge (n : ℕ) (hn : 0 < n) (F : K[X]) (b : Fin n → K[X]) (ξ : K) (hF : F.eval ξ = 0)
    (c : ℕ) (hb : ∀ j : Fin n, ∀ i < (c + n - 1 - j) / n, PowerSeries.coeff i (shiftK (b j) ξ) = 0) :
    ((c : ℤ) : WithTop ℤ) ≤ ordK n F b (some (ξ, 0)) := by
  simp only [ordK, ne_eq, not_true_eq_false, ite_false]
  have hdvd : ∀ j : Fin n, (X - C ξ) ^ ((c + n - 1 - j) / n) ∣ b j := by
    intro j
    by_cases hbj : b j = 0
    · rw [hbj]; exact dvd_zero _
    · have hord := PowerSeries.nat_le_order _ _ (hb j)
      rw [order_shiftK _ hbj] at hord
      exact (pow_dvd_pow _ (by exact_mod_cast hord)).trans (pow_rootMultiplicity_dvd _ _)
  have hN := nrmK_dvd n hn F b ξ c (dvd_iff_isRoot.2 hF) _ hdvd
    (fun j => le_mul_ceil n c j hn j.2)
  by_cases h0 : nrmK n F b = 0
  · rw [h0]
    have : shiftK (0 : K[X]) ξ = 0 := by simp [shiftK]
    rw [this, PowerSeries.order_zero, ofENat_top]
    exact le_top
  · rw [order_shiftK _ h0]
    exact ofENat_ge c _ (by exact_mod_cast (le_rootMultiplicity_iff h0).2 hN)

end Order

section Linear

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- The `i`-th Taylor coefficient at `ξ` of `P` over `k`, as a `k`-linear map. -/
noncomputable def tayK (ξ : L) (i : ℕ) : k[X] →ₗ[k] L where
  toFun P := PowerSeries.coeff i (shiftK (P.map (algebraMap k L)) ξ)
  map_add' P Q := by simp [shiftK, Polynomial.map_add, add_comp]
  map_smul' a P := by
    simp only [Polynomial.map_smul, shiftK, smul_comp, Polynomial.coe_smul, RingHom.id_apply]
    rw [map_smul, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    exact (Algebra.smul_def a _).symm

lemma tayK_apply (ξ : L) (i : ℕ) (P : k[X]) :
    tayK (k := k) ξ i P = PowerSeries.coeff i (shiftK (P.map (algebraMap k L)) ξ) := rfl

/-- **C1b.** A `k`-linear map with values in `L^c` whose kernel has `ordK ≥ c` at `(ξ, η)`. -/
theorem exists_cond (n : ℕ) (hn : 0 < n) (F : k[X]) (ξ η : L)
    (hbr : η = 0 → (F.map (algebraMap k L)).eval ξ = 0) (c : ℕ) :
    ∃ Φ : (Fin n → k[X]) →ₗ[k] (Fin c → L), ∀ b, Φ b = 0 →
      ((c : ℤ) : WithTop ℤ) ≤
        ordK n (F.map (algebraMap k L)) (fun j => (b j).map (algebraMap k L)) (some (ξ, η)) := by
  classical
  by_cases hη : η = 0
  · -- branch point: `Σ_j e_j = c` conditions on the coordinates
    set e : Fin n → ℕ := fun j => (c + n - 1 - j) / n
    have hcard : Fintype.card ((j : Fin n) × Fin (e j)) = c := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, e]
      rw [Fin.sum_univ_eq_sum_range (fun j => (c + n - 1 - j) / n), sum_ceil n c hn]
    let ι : Fin c ≃ (j : Fin n) × Fin (e j) := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨{ toFun := fun b m => tayK ξ (ι m).2 (b (ι m).1)
              map_add' := fun b₁ b₂ => by funext m; simp
              map_smul' := fun a b => by funext m; simp }, fun b hb => ?_⟩
    subst hη
    refine ordK_branch_ge n hn _ _ ξ (hbr rfl) c fun j i hi => ?_
    obtain ⟨m, hm⟩ : ∃ m, ι m = ⟨j, ⟨i, hi⟩⟩ := ⟨ι.symm _, ι.apply_symm_apply _⟩
    have := congrFun hb m
    change tayK ξ (ι m).2 (b (ι m).1) = 0 at this
    rw [hm] at this
    simpa [tayK_apply] using this
  · -- `η ≠ 0`: the first `c` coefficients of the branch sum
    set Y := brK n (F.map (algebraMap k L)) ξ η
    refine ⟨{ toFun := fun b i => ∑ j : Fin n, ∑ l ∈ Finset.range ((i : ℕ) + 1),
                tayK ξ l (b j) * PowerSeries.coeff ((i : ℕ) - l) (Y ^ (j : ℕ))
              map_add' := fun b₁ b₂ => by
                funext i; simp [add_mul, Finset.sum_add_distrib]
              map_smul' := fun a b => by
                funext i
                simp only [Pi.smul_apply, LinearMap.map_smul, RingHom.id_apply,
                  Finset.smul_sum, smul_mul_assoc] }, fun b hb => ?_⟩
    refine ordK_nonbranch_ge n _ _ ξ η hη c fun i hi => ?_
    have := congrFun hb ⟨i, hi⟩
    simp only [Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [map_sum]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl

end Linear

end Risch.G5
