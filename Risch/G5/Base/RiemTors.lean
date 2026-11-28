import Risch.G5.Base.RiemTorsAux
import Risch.G5.Base.RedSpec

/-! Moved verbatim from `Risch.G5.RiemTors` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial IntermediateField

section Deg

variable {K : Type*}

lemma degK_add (A B : PtK K →₀ ℤ) : degK (A + B) = degK A + degK B :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

end Deg

section Gen

variable {K : Type*} [Field K]

/-- Proof-internal: `ordK` as an integer (`0` for `⊤`). -/
noncomputable def ordZ (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (P : PtK K) : ℤ :=
  (ordK n F b P).untopD 0

variable [IsAlgClosed K]

lemma ordK_ne_top (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X]) (hN : nrmK n F b ≠ 0)
    (P : PtK K) (hP : onCurveK n F P) : ordK n F b P ≠ ⊤ := by
  classical
  rcases P with _ | ⟨ξ, η⟩
  · simp [ordK, hN]
  · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
    have hs := sum_fibre n hn F b hN ξ
    intro htop
    have hmem : η ∈ (nthRoots n (F.eval ξ)).toFinset :=
      Multiset.mem_toFinset.2 ((mem_nthRoots hn0).2 hP)
    have : ∑ η' ∈ (nthRoots n (F.eval ξ)).toFinset, ordK n F b (some (ξ, η')) = ⊤ :=
      WithTop.sum_eq_top.2 ⟨η, hmem, htop⟩
    rw [hs] at this
    exact WithTop.coe_ne_top this

lemma ordK_eq_ordZ (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X]) (hN : nrmK n F b ≠ 0)
    (P : PtK K) (hP : onCurveK n F P) : ordK n F b P = ((ordZ n F b P : ℤ) : WithTop ℤ) := by
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (ordK_ne_top n hn F b hN P hP)
  rw [ordZ, ← hz, WithTop.untopD_coe]

omit [IsAlgClosed K] in
/-- **A denominator over `k` clearing the affine poles** of a divisor with algebraic support. -/
lemma exists_clear_poles {k : Type*} [Field k] [Algebra k K] (n : ℕ) (hn : 0 < n) (F : k[X])
    (D : PtK K →₀ ℤ) (halg : ∀ ξ η, D (some (ξ, η)) ≠ 0 → IsIntegral k ξ) :
    ∃ q : k[X], q ≠ 0 ∧ ∀ ξ η, ((D (some (ξ, η)) : ℤ) : WithTop ℤ) ≤
      ordK n (F.map (algebraMap k K)) (cstK n (q.map (algebraMap k K))) (some (ξ, η)) := by
  classical
  set Sa := D.support.filter fun P => P ≠ none
  let m : PtK K → k[X] := fun P => minpoly k (P.getD (0, 0)).1
  have hm0 : ∀ P ∈ Sa, m P ≠ 0 := by
    intro P hP
    obtain ⟨hs, hne⟩ := Finset.mem_filter.1 hP
    rcases P with _ | ⟨ξ, η⟩
    · exact absurd rfl hne
    · exact minpoly.ne_zero (halg ξ η (Finsupp.mem_support_iff.1 hs))
  set Q := ∏ P ∈ Sa, m P
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 hm0
  set E := ∑ P ∈ Sa, (D P).toNat
  have hQK0 : Q.map (algebraMap k K) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hQ0
  refine ⟨Q ^ E, pow_ne_zero _ hQ0, fun ξ η => ?_⟩
  have hqK0 : (Q ^ E).map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 (pow_ne_zero _ hQ0)
  rw [ordK_cstK_aff n hn _ _ hqK0]
  have hrm : (((Q ^ E).map (algebraMap k K)).rootMultiplicity ξ : ℤ) ≤ oqZ n ((Q ^ E).map (algebraMap k K)) ξ η := by
    unfold oqZ
    split_ifs
    · push_cast
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hn)
    · exact le_refl _
  refine WithTop.coe_le_coe.2 (le_trans ?_ hrm)
  by_cases hD : D (some (ξ, η)) ≤ 0
  · exact hD.trans (Nat.cast_nonneg _)
  · push Not at hD
    have hP : some (ξ, η) ∈ Sa := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hD.ne', by simp⟩
    have h1 : 1 ≤ (Q.map (algebraMap k K)).rootMultiplicity ξ := by
      rw [le_rootMultiplicity_iff hQK0, pow_one]
      have hdv : (m (some (ξ, η))).map (algebraMap k K) ∣ Q.map (algebraMap k K) :=
        Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ hP)
      refine dvd_trans ?_ hdv
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
      exact minpoly.aeval k ξ
    have h2 : ((Q ^ E).map (algebraMap k K)).rootMultiplicity ξ =
        E * (Q.map (algebraMap k K)).rootMultiplicity ξ := by
      rw [Polynomial.map_pow, ← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
    have h3 : (D (some (ξ, η))).toNat ≤ E :=
      Finset.single_le_sum (f := fun P => (D P).toNat) (fun _ _ => Nat.zero_le _) hP
    rw [h2]
    have h4 : D (some (ξ, η)) = ((D (some (ξ, η))).toNat : ℤ) := (Int.toNat_of_nonneg hD.le).symm
    rw [h4]
    exact_mod_cast le_trans h3 (Nat.le_mul_of_pos_right E h1)

/-- A nonzero element has a nonzero norm (`gcd(n, deg F) = 1`). -/
lemma nrmK_ne_zero_of_ne (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF0 : F ≠ 0)
    (hgcd : Nat.gcd n F.natDegree = 1) (b : Fin n → K[X]) (hb : b ≠ 0) : nrmK n F b ≠ 0 := by
  classical
  have hne : (Finset.univ.filter fun j => b j ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hb (funext fun j => by simpa using h (Finset.mem_univ j))
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => b j ≠ 0)
    (fun j : Fin n => n * (b j).natDegree + (j : ℕ) * F.natDegree) hne
  exact (natDegree_nrmK_eq n hn F hF0 hgcd b k₀ (Finset.mem_filter.1 hk₀).2 fun j hj =>
    hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).1

end Gen

section Main

variable {K : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  [ExpChar K p]

end Main

end Risch.G5
