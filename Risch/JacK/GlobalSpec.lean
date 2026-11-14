import Risch.JacK.Phase1C
import Risch.JacK.Partition

/-!
# ADR 0027 K5 (T8): Lemma S, globally

`global_spec`: the per-centre data (centres, factors `≡ (x − ζ)^e`, divisibility, counts) and the
partition of the integral roots into discs give the inputs of `spec_lift`
(`hinf` from `natDegree_red_le`), hence `A = a·∏G + pA₁`, `B = pB₁`.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- **Lemma S, globally** (T8's step 4): from the per-centre data (centres `z ζ` lifting `ζ ∈ Z`,
monic factors `G ζ ≡ (x − ζ)^{e ζ}`, the divisibility and the counts) and the partition of the
integral roots into the discs, `A = a·∏ G + p A₁`, `B = p B₁`. -/
theorem global_spec {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} {N : ℕ}
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (Z : Finset (ZMod p)) (z : ZMod p → ℤ_[p]) (e : ZMod p → ℕ) (G : ZMod p → ℤ_[p][X])
    (hz : ∀ ζ, red (z ζ) = ζ) (hGr : ∀ ζ ∈ Z, (G ζ).map red = (X - C ζ) ^ e ζ)
    (hdv : ∀ ζ ∈ Z, (X - C ζ) ^ e ζ ∣ A.map red ∧ (X - C ζ) ^ e ζ ∣ B.map red)
    (hcount : ∀ ζ ∈ Z, N * (U.roots.filter fun α => ‖α - ψ (z ζ)‖ < 1).card = 2 * e ζ)
    (hpart : ∀ α ∈ finRoots U, ∃ c : ℤ_[p], ‖α - ψ c‖ < 1 ∧ red c ∈ Z) :
    ∃ (a : ℤ_[p]) (A₁ B₁ : ℤ_[p][X]), IsUnit a ∧ A = C a * ∏ ζ ∈ Z, G ζ + C (p : ℤ_[p]) * A₁ ∧
      B = C (p : ℤ_[p]) * B₁ := by
  classical
  have hzi : Set.InjOn (fun ζ => red (z ζ)) Z := fun ζ _ ζ' _ h => by simpa [hz] using h
  have hDen : (∏ ζ ∈ Z, G ζ).map red = ∏ ζ ∈ Z, (X - C (red (z ζ))) ^ e ζ := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun ζ hζ => by rw [hGr ζ hζ, hz]
  -- the partition of the integral roots
  have hfin : finRoots U = ∑ ζ ∈ Z, (finRoots U).filter fun α => ‖α - ψ (z ζ)‖ < 1 :=
    multiset_eq_sum_filter Z _ _ fun α hα => by
      obtain ⟨c, hc, hcZ⟩ := hpart α hα
      exact existsUnique_disc hz hc hcZ
  have hfilt : ∀ ζ, (finRoots U).filter (fun α => ‖α - ψ (z ζ)‖ < 1) =
      U.roots.filter fun α => ‖α - ψ (z ζ)‖ < 1 := by
    intro ζ
    rw [finRoots, Multiset.filter_filter]
    refine Multiset.filter_congr fun α _ => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have hz1 : ‖ψ (z ζ)‖ ≤ 1 := by rw [norm_algebraMap_zp]; exact PadicInt.norm_le_one _
    exact norm_le_one_of_disc hz1 h
  have hinf : ((A.map red) ^ 2 - (B.map red) ^ 2 * f.map red).natDegree ≤ 2 * ∑ ζ ∈ Z, e ζ := by
    have h1 := natDegree_red_le hU hF1
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hfin, Multiset.card_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ζ hζ => by rw [hfilt, hcount ζ hζ]
  exact spec_lift Z z hzi e hf hDen (fun ζ hζ => by rw [hz]; exact hdv ζ hζ) hinf hAB

end Risch.JacK
