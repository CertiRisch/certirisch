import Risch.G5.Base.RedCompare
import Risch.G5.Base.SheetZero

/-! Moved verbatim from `Risch.G5.RedBridge` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section Generic

variable {K : Type*} [Field K]

/-- The coordinates of a polynomial in `x`: `(a, 0, …, 0)`. -/
noncomputable def polyB (n : ℕ) (a : K[X]) : Fin n → K[X] := fun k => if (k : ℕ) = 0 then a else 0

lemma nrmK_polyB (n : ℕ) (F a : K[X]) : nrmK n F (polyB n a) = a ^ n := by
  rw [nrmK, mulMatK_eq, Matrix.det_of_isLowerTriangular]
  · have hd : ∀ i : Fin n, mulMatG n F (polyB n a) i i = a := fun i => by
      simp only [mulMatG, le_refl, dite_true, Nat.sub_self, polyB, if_true]
    rw [Finset.prod_congr rfl fun i _ => hd i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    simp only [mulMatG, polyB]
    rw [dif_neg (by omega), if_neg (by have := j.2; omega), mul_zero]

open Classical in
lemma ordK_polyB (n : ℕ) (hn : (n : K) ≠ 0) (F a : K[X]) (ha : a ≠ 0) (ξ η : K) :
    ordK n F (polyB n a) (some (ξ, η)) =
      (((if η = 0 then n * a.rootMultiplicity ξ else a.rootMultiplicity ξ : ℕ) : ℤ) : WithTop ℤ) := by
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  by_cases hη : η = 0
  · rw [if_pos hη, hη, ordK_branch_eq n F _ ξ (by rw [nrmK_polyB]; exact pow_ne_zero _ ha),
      nrmK_polyB]
    congr 2
    classical
    rw [← count_roots, ← count_roots, roots_pow, Multiset.count_nsmul]
  · rw [if_neg hη]
    simp only [ordK, if_pos hη]
    have : (∑ k : Fin n, shiftK (polyB n a k) ξ * brK n F ξ η ^ (k : ℕ)) = shiftK a ξ := by
      rw [Finset.sum_eq_single ⟨0, hn1⟩]
      · simp [polyB]
      · intro k _ hk
        have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
        simp [polyB, this, shiftK]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, order_shiftK _ ha]; rfl

variable [IsAlgClosed K]

lemma ordK_ne_top_aff (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X])
    (hN : nrmK n F b ≠ 0) (ξ η : K) (hP : η ^ n = F.eval ξ) : ordK n F b (some (ξ, η)) ≠ ⊤ := by
  classical
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  intro htop
  have hs := sum_fibre n hn F b hN ξ
  have hmem : η ∈ (nthRoots n (F.eval ξ)).toFinset := Multiset.mem_toFinset.2 ((mem_nthRoots hn1).2 hP)
  have : ∑ η ∈ (nthRoots n (F.eval ξ)).toFinset, ordK n F b (some (ξ, η)) = ⊤ :=
    WithTop.sum_eq_top.2 ⟨η, hmem, htop⟩
  rw [this] at hs
  exact WithTop.top_ne_coe hs

end Generic

section Bridge

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

end Bridge

end Risch.G5
