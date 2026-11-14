import Risch.JacK.Hensel
import Risch.JacK.NewtonPoly

/-!
# ADR 0027 K5 (T8): partition of the roots into discs

`multiset_eq_sum_filter`: a multiset is the sum of its filters by predicates of which exactly one
holds at each element; `existsUnique_disc`: with `hcen`, every integral root of `u` lies in the disc of
exactly one centre `ζ ∈ F_p` (lifted by `cz`).
-/

open Polynomial

namespace Risch.JacK

/-- **Partition of a multiset** by predicates of which exactly one holds at each element. -/
lemma multiset_eq_sum_filter {α ι : Type*} [DecidableEq α] [DecidableEq ι] (Z : Finset ι) (P : ι → α → Prop)
    [∀ i, DecidablePred (P i)] (M : Multiset α) (h : ∀ a ∈ M, ∃! i, i ∈ Z ∧ P i a) :
    M = ∑ i ∈ Z, M.filter (P i) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have hM : ∀ b ∈ M, ∃! i, i ∈ Z ∧ P i b := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨i₀, ⟨hi₀, hPi₀⟩, huniq⟩ := h a (Multiset.mem_cons_self a M)
    have hsplit : ∀ i ∈ Z, (a ::ₘ M).filter (P i) =
        (if i = i₀ then ({a} : Multiset α) else 0) + M.filter (P i) := by
      intro i hi
      by_cases hia : i = i₀
      · subst hia; rw [Multiset.filter_cons_of_pos _ hPi₀, if_pos rfl, Multiset.singleton_add]
      · rw [Multiset.filter_cons_of_neg _ (fun hP => hia (huniq i ⟨hi, hP⟩)), if_neg hia, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← ih hM, Finset.sum_ite_eq' Z i₀,
      if_pos hi₀, Multiset.singleton_add]

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma norm_ψ_sub_lt_iff {c c' : ℤ_[p]} : ‖ψ c - ψ c'‖ < 1 ↔ red c = red c' := by
  rw [← map_sub, norm_algebraMap_zp, norm_lt_one_iff_red, map_sub, sub_eq_zero]

/-- **The disc of an integral point is unique**: centres `cz ζ` lifting `ζ ∈ Z`, every integral root
lies in the disc of exactly one `ζ ∈ Z` (given that it lies near some `c` with `red c ∈ Z`). -/
lemma existsUnique_disc {Z : Finset (ZMod p)} {cz : ZMod p → ℤ_[p]} (hcz : ∀ ζ, red (cz ζ) = ζ)
    {α : 𝕂} {c : ℤ_[p]} (hc : ‖α - ψ c‖ < 1) (hcZ : red c ∈ Z) :
    ∃! ζ, ζ ∈ Z ∧ ‖α - ψ (cz ζ)‖ < 1 := by
  have key : ∀ ζ, ‖α - ψ (cz ζ)‖ < 1 → red c = ζ := fun ζ hζ => by
    rw [← hcz ζ, ← norm_ψ_sub_lt_iff]
    have : ψ c - ψ (cz ζ) = (α - ψ (cz ζ)) + -(α - ψ c) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hζ (by rw [norm_neg]; exact hc))
  refine ⟨red c, ⟨hcZ, ?_⟩, fun ζ ⟨_, hζ⟩ => (key ζ hζ).symm⟩
  have : α - ψ (cz (red c)) = (α - ψ c) + (ψ c - ψ (cz (red c))) := by ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hc ?_)
  rw [norm_ψ_sub_lt_iff, hcz]

/-- **The reduced norm's degree** (Lemma S's `hinf`): `deg (Q mod p) ≤ N·#(integral roots of U)` when
`Q = κ U^N` over `𝕂`. -/
theorem natDegree_red_le {Q : ℤ_[p][X]} {U : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} {N : ℕ}
    (hQ : Q.map ψ = C κ * U ^ N) : (Q.map red).natDegree ≤ N * (finRoots U).card := by
  have hint : ∀ j, ‖(C κ * U ^ N).coeff j‖ ≤ 1 := fun j => by
    rw [← hQ, coeff_map, norm_algebraMap_zp]; exact PadicInt.norm_le_one _
  have h := norm_coeff_lt_of_pow hU N hint
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have hj' : N * (finRoots U).card < j := by exact_mod_cast hj
  have := h j hj'
  rw [← hQ, coeff_map, norm_algebraMap_zp] at this
  rw [coeff_map]; exact norm_lt_one_iff_red.1 this

end Risch.JacK
