import Risch.JacK.O2Disc

/-!
# ADR 0027 K1b: the field `K₂ = ℚ_p(√a)` inside `𝕂`

`‖u + v s‖ = max(|u|, |v|)` for `u, v ∈ ℚ_p` (`norm_elt_q`, by scaling `norm_elt`); `K₂` as a
subfield of `𝕂` (`QP2.K2`), whose elements of norm `≤ 1` lie in `𝒪₂` (`mem_R_of_mem_K2`). With
`descend_pow` (over the field `K₂`) this gives `N`-th roots of conjugate-pair zero polynomials over `𝒪₂`.
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "φq" => algebraMap ℚ_[p] (PadicAlgCl p)

namespace QP2

variable (Q : QP2 p)

lemma norm_p_pow_le_one (k : ℕ) : ‖(p : ℚ_[p]) ^ k‖ ≤ 1 := by
  rw [norm_pow, Padic.norm_p]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))

lemma norm_p_pow_pos (k : ℕ) : 0 < ‖(p : ℚ_[p]) ^ k‖ := by
  rw [norm_pow, Padic.norm_p]
  exact pow_pos (inv_pos.2 (by exact_mod_cast hp.out.pos)) _

lemma exists_pow_mul_int (x : ℚ_[p]) : ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_le_iff₀ (pow_pos (by exact_mod_cast hp.out.pos) _), mul_one]
  exact hk.le

lemma norm_mul_le_one_of {k j : ℕ} {x : ℚ_[p]} (h : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1) :
    ‖(p : ℚ_[p]) ^ (j + k) * x‖ ≤ 1 := by
  rw [pow_add, mul_assoc, norm_mul]
  calc ‖(p : ℚ_[p]) ^ j‖ * ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 * 1 :=
        mul_le_mul (norm_p_pow_le_one j) h (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `‖u + v s‖ = max(|u|, |v|)` for `u, v ∈ ℚ_p`. -/
lemma norm_elt_q (u v : ℚ_[p]) : ‖φq u + φq v * Q.s‖ = max ‖u‖ ‖v‖ := by
  obtain ⟨k₁, h₁⟩ := exists_pow_mul_int u
  obtain ⟨k₂, h₂⟩ := exists_pow_mul_int v
  have hu : ‖(p : ℚ_[p]) ^ (k₂ + k₁) * u‖ ≤ 1 := norm_mul_le_one_of h₁
  have hv : ‖(p : ℚ_[p]) ^ (k₂ + k₁) * v‖ ≤ 1 := by
    rw [add_comm]; exact norm_mul_le_one_of h₂
  set k := k₂ + k₁
  set u' : ℤ_[p] := ⟨_, hu⟩
  set v' : ℤ_[p] := ⟨_, hv⟩
  have he := Q.norm_elt u' v'
  have hψ : ∀ z : ℤ_[p], ψ z = φq (z : ℚ_[p]) := fun z =>
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂 z
  rw [hψ, hψ] at he
  have e1 : φq ((u' : ℚ_[p])) + φq ((v' : ℚ_[p])) * Q.s =
      φq ((p : ℚ_[p]) ^ k) * (φq u + φq v * Q.s) := by
    show φq ((p : ℚ_[p]) ^ k * u) + φq ((p : ℚ_[p]) ^ k * v) * Q.s = _
    rw [map_mul, map_mul]; ring
  rw [e1, norm_mul, norm_algebraMap', PadicInt.norm_def, PadicInt.norm_def] at he
  have e2 : max ‖(p : ℚ_[p]) ^ k * u‖ ‖(p : ℚ_[p]) ^ k * v‖ = ‖(p : ℚ_[p]) ^ k‖ * max ‖u‖ ‖v‖ := by
    rw [norm_mul, norm_mul, mul_max_of_nonneg _ _ (norm_nonneg _)]
  rw [show ((u' : ℚ_[p])) = (p : ℚ_[p]) ^ k * u from rfl,
    show ((v' : ℚ_[p])) = (p : ℚ_[p]) ^ k * v from rfl, e2] at he
  exact mul_left_cancel₀ (norm_p_pow_pos k).ne' he

/-- `K₂ = ℚ_p(√a) ⊂ 𝕂`. -/
def K2 : Subfield 𝕂 where
  carrier := {x | ∃ u v : ℚ_[p], x = φq u + φq v * Q.s}
  mul_mem' := by
    rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
    refine ⟨u * u' + (Q.a : ℚ_[p]) * v * v', u * v' + v * u', ?_⟩
    have ha : φq (Q.a : ℚ_[p]) = Q.s ^ 2 := by
      rw [Q.hs]; exact (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂 Q.a).symm
    simp only [map_add, map_mul, ha]; ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
    exact ⟨u + u', v + v', by simp only [map_add]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨u, v, rfl⟩
    exact ⟨-u, -v, by simp only [map_neg]; ring⟩
  inv_mem' := by
    rintro _ ⟨u, v, rfl⟩
    have ha : φq (Q.a : ℚ_[p]) = Q.s ^ 2 := by
      rw [Q.hs]; exact (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂 Q.a).symm
    set N := u ^ 2 - (Q.a : ℚ_[p]) * v ^ 2
    have hprod : (φq u + φq v * Q.s) * (φq u + φq (-v) * Q.s) = φq N := by
      simp only [N, map_sub, map_mul, map_pow, map_neg, ha]; ring
    by_cases h0 : φq u + φq v * Q.s = 0
    · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
    have hbar : φq u + φq (-v) * Q.s ≠ 0 := by
      intro h1
      have n1 := congrArg norm h1
      rw [Q.norm_elt_q, norm_neg, ← Q.norm_elt_q, norm_zero] at n1
      exact h0 (norm_eq_zero.1 n1)
    have hN : φq N ≠ 0 := by rw [← hprod]; exact mul_ne_zero h0 hbar
    refine ⟨u / N, -v / N, ?_⟩
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [map_div₀, map_div₀, map_neg]
    rw [map_neg] at hprod
    field_simp
    linear_combination hprod

/-- An element of `K₂` of norm `≤ 1` is in `𝒪₂`. -/
lemma mem_R_of_mem_K2 {x : 𝕂} (hx : x ∈ Q.K2) (h1 : ‖x‖ ≤ 1) : x ∈ Q.R := by
  obtain ⟨u, v, rfl⟩ : ∃ u v : ℚ_[p], x = φq u + φq v * Q.s := hx
  rw [Q.norm_elt_q] at h1
  set u' : ℤ_[p] := ⟨u, (le_max_left _ _).trans h1⟩
  set v' : ℤ_[p] := ⟨v, (le_max_right _ _).trans h1⟩
  have eu : ψ u' = φq u := IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂 u'
  have ev : ψ v' = φq v := IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂 v'
  exact ⟨u', v', by rw [eu, ev]⟩

lemma R_le_K2 : Q.R.toSubsemiring ≤ Q.K2.toSubsemiring := by
  rintro _ ⟨u, v, rfl⟩
  show ∃ u' v' : ℚ_[p], _ = φq u' + φq v' * Q.s
  refine ⟨u, v, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂]
  rfl

end QP2

end Risch.JacK.O2
