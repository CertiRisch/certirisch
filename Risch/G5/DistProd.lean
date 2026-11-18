import Risch.G5.PSInt

/-!
# ADR 0038 P3c, part 7: products of `X − β` over the open disc

Over `ℚ̄_p`, `∏_{β} (X − β)` with every `‖β‖ < 1` is monic of degree the number of factors, with
coefficients of norm `≤ 1` and every coefficient below the top of norm `< 1` (`prod_X_sub_C_disc`).
A `ℚ_p`-polynomial whose image is such a product lifts to a distinguished polynomial over `ℤ_p`
(`isDistinguishedAt_liftZP`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma norm_sub_le_max' {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] (a b : E) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

/-- The coefficient bounds of a "disc" polynomial. -/
def DiscPoly (P : 𝕂[X]) : Prop :=
  P.Monic ∧ (∀ i, ‖P.coeff i‖ ≤ 1) ∧ ∀ i < P.natDegree, ‖P.coeff i‖ < 1

lemma discPoly_one : DiscPoly (1 : 𝕂[X]) :=
  ⟨monic_one, fun i => by rw [coeff_one]; split_ifs <;> simp, fun i hi => by simp at hi⟩

lemma DiscPoly.mul_X_sub_C {P : 𝕂[X]} (hP : DiscPoly P) {β : 𝕂} (hβ : ‖β‖ < 1) :
    DiscPoly ((X - Polynomial.C β) * P) := by
  obtain ⟨hm, h1, h2⟩ := hP
  have hm' : ((X - Polynomial.C β) * P).Monic := (monic_X_sub_C β).mul hm
  have hdeg : ((X - Polynomial.C β) * P).natDegree = P.natDegree + 1 := by
    rw [(monic_X_sub_C β).natDegree_mul hm, natDegree_X_sub_C, add_comm]
  have hc : ∀ i, ((X - Polynomial.C β) * P).coeff i =
      (if i = 0 then 0 else P.coeff (i - 1)) - β * P.coeff i := by
    intro i
    rw [sub_mul, coeff_sub, coeff_C_mul]
    rcases i with _ | i
    · simp
    · simp [coeff_X_mul]
  have hβ1 : ‖β‖ ≤ 1 := hβ.le
  refine ⟨hm', fun i => ?_, fun i hi => ?_⟩
  · rw [hc]
    refine (norm_sub_le_max' _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp [h1]
    · rw [norm_mul]
      calc ‖β‖ * ‖P.coeff i‖ ≤ 1 * 1 := mul_le_mul hβ1 (h1 i) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  · rw [hdeg] at hi
    rw [hc]
    refine lt_of_le_of_lt (norm_sub_le_max' _ _) (max_lt ?_ ?_)
    · split_ifs with h0
      · simp
      · exact h2 _ (by omega)
    · rw [norm_mul]
      calc ‖β‖ * ‖P.coeff i‖ ≤ ‖β‖ * 1 := mul_le_mul_of_nonneg_left (h1 i) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hβ

lemma prod_X_sub_C_disc {ι' : Type*} (s : Finset ι') (β : ι' → 𝕂) (hβ : ∀ i ∈ s, ‖β i‖ < 1) :
    DiscPoly (∏ i ∈ s, (X - Polynomial.C (β i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact discPoly_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (ih fun i hi => hβ i (Finset.mem_insert_of_mem hi)).mul_X_sub_C
      (hβ a (Finset.mem_insert_self _ _))

lemma norm_algebraMap_Qp (x : ℚ_[p]) : ‖algebraMap ℚ_[p] 𝕂 x‖ = ‖x‖ := norm_algebraMap' 𝕂 x

/-- A `ℚ_p`-polynomial whose image over `ℚ̄_p` is a disc polynomial is integral. -/
lemma int_of_disc (P : ℚ_[p][X]) (hP : DiscPoly (P.map (algebraMap ℚ_[p] 𝕂))) (i : ℕ) :
    ‖P.coeff i‖ ≤ 1 := by
  have := hP.2.1 i
  rwa [coeff_map, norm_algebraMap_Qp] at this

/-- …and lifts to a distinguished polynomial over `ℤ_p`. -/
lemma isDistinguishedAt_liftZP (P : ℚ_[p][X]) (hP : DiscPoly (P.map (algebraMap ℚ_[p] 𝕂))) :
    (liftZP P (int_of_disc P hP)).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := FaithfulSMul.algebraMap_injective _ _
  have hdeg : (liftZP P (int_of_disc P hP)).natDegree = P.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, map_liftZP]
  have hdeg' : (P.map (algebraMap ℚ_[p] 𝕂)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ_[p] 𝕂) _
  refine ⟨⟨fun {n} hn => ?_⟩, ?_⟩
  · rw [hdeg] at hn
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
    have h := hP.2.2 n (by rw [hdeg']; exact hn)
    rw [coeff_map, norm_algebraMap_Qp] at h
    intro h1
    rw [show ‖(liftZP P (int_of_disc P hP)).coeff n‖ = ‖P.coeff n‖ from by
      rw [← coeff_liftZP P (int_of_disc P hP) n]; rfl] at h1
    rw [h1] at h; exact lt_irrefl _ h
  · apply hinj.eq_iff.1
    have hm := hP.1
    rw [Monic, leadingCoeff, hdeg', coeff_map] at hm
    rw [leadingCoeff, hdeg, coeff_liftZP, map_one]
    exact (FaithfulSMul.algebraMap_injective ℚ_[p] 𝕂) (by rw [hm, map_one])

lemma isDistinguishedAt_pow {f : ℤ_[p][X]} (hf : f.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    ∀ k : ℕ, (f ^ k).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])
  | 0 => by rw [pow_zero]; exact ⟨⟨fun {n} hn => by simp at hn⟩, monic_one⟩
  | k + 1 => by rw [pow_succ]; exact (isDistinguishedAt_pow hf k).mul hf

end Risch.G5
