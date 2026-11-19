import Risch.G5.RiemCond
import Risch.G5.RedBridge
import Risch.G5.RedInfDeg

/-!
# G5c milestone 3 (C1c, auxiliaries): the denominator's orders, weights at `∞`, a kernel count

* `ordK_cstK_aff`, `ordK_cstK_inf`: the orders of `q(x)` (`cstK`): `rootMult_ξ q` at an ordinary point,
  `n·rootMult_ξ q` at a branch point, `−n·deg q` at `∞`.
* `sum_oqZ_fibre`: over the fibre of `ξ` they add up to `n·rootMult_ξ q` (milestone 2's `sum_fibre`).
* `ordK_aff_nonneg`: orders at affine points are `≥ 0`.
* `ordK_inf_ge_of_weight`: if every monomial of `b` has weight `≤ M`, then `ordK b ∞ ≥ −M`
  (`natDegree_nrmK_eq`, `gcd(n, d) = 1`).
* `exists_indep_ker`: a linearly independent family `u` (indexed by `ι`) and a linear map `Φ` to a
  finite-dimensional space give `r ≥ |ι| − dim` independent elements of `span u ∩ ker Φ`.

`oqZ` is proof-internal (no signed-off statement depends on it).
-/

namespace Risch.G5

open Polynomial

section Den

variable {K : Type*} [Field K]

open Classical in
/-- Proof-internal: the order of `q(x)` at an affine point `(ξ, η)`. -/
noncomputable def oqZ (n : ℕ) (q : K[X]) (ξ η : K) : ℤ :=
  if η = 0 then (n * q.rootMultiplicity ξ : ℕ) else (q.rootMultiplicity ξ : ℕ)

lemma cstK_eq_polyB (n : ℕ) (q : K[X]) : cstK n q = polyB n q := rfl

lemma ordK_cstK_aff (n : ℕ) (hn : 0 < n) (F q : K[X]) (hq : q ≠ 0) (ξ η : K) :
    ordK n F (cstK n q) (some (ξ, η)) = ((oqZ n q ξ η : ℤ) : WithTop ℤ) := by
  unfold oqZ
  by_cases hη : η = 0
  · subst hη
    simp only [ordK, ne_eq, not_true_eq_false, ite_false]
    rw [cstK_eq_polyB, nrmK_polyB, order_shiftK _ (pow_ne_zero _ hq)]
    have : (q ^ n).rootMultiplicity ξ = n * q.rootMultiplicity ξ := by
      classical
      rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
    rw [this, if_pos trivial, ← ofENat_natCast]
  · simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
    have hsum : (∑ j : Fin n, shiftK (cstK n q j) ξ * brK n F ξ η ^ (j : ℕ)) = shiftK q ξ := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [cstK]
      · intro j _ hj
        have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        simp [cstK, this, shiftK]
      · simp
    rw [hsum, order_shiftK _ hq, if_neg not_false, ← ofENat_natCast]

lemma ordK_cstK_inf (n : ℕ) (F q : K[X]) (hq : q ≠ 0) :
    ordK n F (cstK n q) none = ((-((n * q.natDegree : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  simp only [ordK, cstK_eq_polyB, nrmK_polyB, pow_ne_zero n hq, ite_false, natDegree_pow]

variable [IsAlgClosed K] [DecidableEq K]

/-- **Over the fibre of `ξ`, the orders of `q(x)` add up to `n·rootMult_ξ q`.** -/
lemma sum_oqZ_fibre (n : ℕ) (hn : (n : K) ≠ 0) (F q : K[X]) (hq : q ≠ 0) (ξ : K) :
    ∑ η ∈ (nthRoots n (F.eval ξ)).toFinset, oqZ n q ξ η = (n * q.rootMultiplicity ξ : ℕ) := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  have hN : nrmK n F (cstK n q) ≠ 0 := by rw [cstK_eq_polyB, nrmK_polyB]; exact pow_ne_zero _ hq
  have h := sum_fibre n hn F (cstK n q) hN ξ
  simp only [ordK_cstK_aff n hn0 F q hq] at h
  rw [← WithTop.coe_sum] at h
  have h' := WithTop.coe_injective h
  rw [h', cstK_eq_polyB, nrmK_polyB]
  have : (q ^ n).rootMultiplicity ξ = n * q.rootMultiplicity ξ := by
    rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
  rw [this]

end Den

section Nonneg

variable {K : Type*} [Field K]

lemma ordK_aff_nonneg (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (ξ η : K) :
    0 ≤ ordK n F b (some (ξ, η)) := by
  simp only [ordK]
  split_ifs <;> exact ofENat_nonneg _

end Nonneg

section Weight

variable {K : Type*} [Field K]

lemma nrmK_zero (n : ℕ) (hn : 0 < n) (F : K[X]) : nrmK n F 0 = 0 := by
  have hM : mulMatK n F 0 = 0 := by ext i j; simp [mulMatK]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [nrmK, hM, Matrix.det_zero]

variable [IsAlgClosed K]

/-- **The order at `∞` from the weights.** -/
lemma ordK_inf_ge_of_weight (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF0 : F ≠ 0)
    (hgcd : Nat.gcd n F.natDegree = 1) (b : Fin n → K[X]) (M : ℕ)
    (hw : ∀ j, b j ≠ 0 → n * (b j).natDegree + (j : ℕ) * F.natDegree ≤ M) :
    ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤ ordK n F b none := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  by_cases hall : ∀ j, b j = 0
  · have : b = 0 := funext hall
    subst this
    simp only [ordK, nrmK_zero n hn0, ite_true]
    exact le_top
  · push Not at hall
    have hne : (Finset.univ.filter fun j => b j ≠ 0).Nonempty := by
      obtain ⟨j, hj⟩ := hall
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => b j ≠ 0)
      (fun j : Fin n => n * (b j).natDegree + (j : ℕ) * F.natDegree) hne
    have hk₀' : b k₀ ≠ 0 := (Finset.mem_filter.1 hk₀).2
    have hmax' : ∀ j, b j ≠ 0 → n * (b j).natDegree + (j : ℕ) * F.natDegree ≤
        n * (b k₀).natDegree + (k₀ : ℕ) * F.natDegree := fun j hj =>
      hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
    obtain ⟨hN, hdeg⟩ := natDegree_nrmK_eq n hn F hF0 hgcd b k₀ hk₀' hmax'
    have hwk := hw k₀ hk₀'
    simp only [ordK]
    rw [if_neg hN, hdeg]
    exact WithTop.coe_le_coe.2 (by push_cast; omega)

end Weight

section Kernel

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **A kernel count.** `r ≥ |ι| − dim M` independent elements of `span u` killed by `Φ`. -/
theorem exists_indep_ker {ι : Type*} [Fintype ι] (u : ι → V) (hu : LinearIndependent k u)
    {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M] (Φ : V →ₗ[k] M) :
    ∃ (r : ℕ) (v : Fin r → V), LinearIndependent k v ∧
      (∀ j, v j ∈ Submodule.span k (Set.range u)) ∧ (∀ j, Φ (v j) = 0) ∧
      Fintype.card ι ≤ r + Module.finrank k M := by
  classical
  set comb : (ι → k) →ₗ[k] V := Fintype.linearCombination k u
  have hcomb : LinearMap.ker comb = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    funext i
    exact (Fintype.linearIndependent_iff.1 hu) a
      (by simpa [comb, Fintype.linearCombination_apply] using ha) i
  have hrn := LinearMap.finrank_range_add_finrank_ker (Φ.comp comb)
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrange : Module.finrank k (LinearMap.range (Φ.comp comb)) ≤ Module.finrank k M :=
    Submodule.finrank_le _
  refine ⟨Module.finrank k (LinearMap.ker (Φ.comp comb)),
    fun j => comb (Module.finBasis k (LinearMap.ker (Φ.comp comb)) j), ?_, fun j => ?_, fun j => ?_,
    by omega⟩
  · have h1 : LinearIndependent k
        (fun j => (Module.finBasis k (LinearMap.ker (Φ.comp comb)) j : ι → k)) :=
      (Module.finBasis k _).linearIndependent.map' (LinearMap.ker (Φ.comp comb)).subtype
        (Submodule.ker_subtype _)
    exact h1.map' comb hcomb
  · show comb _ ∈ _
    simp only [comb, Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have := (Module.finBasis k (LinearMap.ker (Φ.comp comb)) j).2
    rw [LinearMap.mem_ker] at this
    exact this

end Kernel

end Risch.G5
