import Risch.JacK.SpecGlobal
import Risch.JacK.ResidueAll
import Risch.JacK.DistRoots
import Risch.Jac.Disc.Branch

/-!
# ADR 0027 K5 (Step 2): Lemma S, lifted to `ℤ_p`, and the per-disc specialization

`spec_lift`: from the per-centre divisibility mod `p` and the degree bound (`spec_from_dvd`),
`A = a·Den + p·A₁`, `B = p·B₁` with `a` a unit (`Den̄ = ∏ (x − z̄ᵢ)^{eᵢ}`). Each disc's tiny-Abel
datum then satisfies `u·Z = D + p·B′` (the library's `kernel_multi` pattern).
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Mathlib's distinguished polynomials (at the maximal ideal) are the library's `Dist`. -/
lemma dist_of_isDistinguishedAt {W : ℤ_[p][X]}
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) : Dist W := by
  refine ⟨hW.monic, ?_⟩
  rw [Ideal.mem_map_C_iff]
  intro n
  rw [Ip, ← PadicInt.maximalIdeal_eq_span_p, coeff_sub, coeff_X_pow]
  rcases lt_trichotomy n W.natDegree with h | h | h
  · rw [if_neg (by omega), sub_zero]; exact hW.mem h
  · rw [if_pos h, h, hW.monic.coeff_natDegree, sub_self]; exact Ideal.zero_mem _
  · rw [if_neg (by omega), sub_zero, coeff_eq_zero_of_natDegree_lt h]; exact Ideal.zero_mem _

/-- **Lemma S, lifted.** -/
theorem spec_lift {ι : Type*} (s : Finset ι) (z : ι → ℤ_[p]) (hz : Set.InjOn (fun i => red (z i)) s)
    (e : ι → ℕ) {A B f Den : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hDen : Den.map red = ∏ i ∈ s, (X - C (red (z i))) ^ e i)
    (hdv : ∀ i ∈ s, (X - C (red (z i))) ^ e i ∣ A.map red ∧ (X - C (red (z i))) ^ e i ∣ B.map red)
    (hinf : ((A.map red) ^ 2 - (B.map red) ^ 2 * f.map red).natDegree ≤ 2 * ∑ i ∈ s, e i)
    (hprim : A.map red ≠ 0 ∨ B.map red ≠ 0) :
    ∃ (a : ℤ_[p]) (A₁ B₁ : ℤ_[p][X]), IsUnit a ∧ A = C a * Den + C (p : ℤ_[p]) * A₁ ∧
      B = C (p : ℤ_[p]) * B₁ := by
  obtain ⟨hB0, c, hc⟩ := spec_from_dvd s (fun i => red (z i)) hz e hf hdv hinf
  have hc0 : c ≠ 0 := by
    rintro rfl
    rcases hprim with h | h
    · exact h (by rw [hc, C_0, zero_mul])
    · exact h hB0
  set a : ℤ_[p] := ((c.val : ℕ) : ℤ_[p])
  have ha : red a = c := by simp only [a, map_natCast, ZMod.natCast_zmod_val]
  have hau : IsUnit a := isUnit_of_red_ne_zero (by rw [ha]; exact hc0)
  obtain ⟨A₁, hA₁⟩ := eq_p_mul_of_map_red_eq_zero (Q := A - C a * Den) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, ha, hc, hDen, sub_self])
  obtain ⟨B₁, hB₁⟩ := eq_p_mul_of_map_red_eq_zero (Q := B) hB0
  exact ⟨a, A₁, B₁, hau, by rw [← hA₁]; ring, hB₁⟩

end Risch.JacK
