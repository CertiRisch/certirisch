import Risch.G5.K.S5Coords
import Risch.G5.Base.S5Prep

/-!
# K0-3 step 5: ADR 0038 P4, part 22 over `K`: `discAll` per place, and the branch `Y₀`

* `discAll_specK`: `main`'s `discAll_spec` with the service's `inDiscK R` (no map).
* `exists_Y0σ`: `main`'s `exists_Y0` with `algebraMap ℚ ℚ_[p]` replaced by `σ₀ : K →+* ℚ_[p]`
  (class σ (kind 1), for every `σ₀`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **`discAll` per place.** -/
theorem discAll_specK {R : DegOnePrime K} {xA yA : K} {s : WSuppK K W} {E : Mults}
    (hE : Risch.GC.K.checkMults s E = true) (h : discAllK R xA yA s E = true) :
    (∀ l ∈ E.fin, ∀ x ∈ l, 0 ≤ x) ∧ (∀ x ∈ E.inf, x = 0) ∧ (∀ x : LPlaceK s, 0 ≤ multAtK s E x) ∧
      ∀ x : LPlaceK s, multAtK s E x ≠ 0 → inDiscK R xA yA s.fins[x.1].places[x.2] = true := by
  simp only [discAllK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hl1, hl2, -⟩ := Risch.GC.K.checkMults_spec hE
  have hlen : ∀ x : LPlaceK s, ∃ (hk : (x.1 : ℕ) < E.fin.length)
      (hi : (x.2 : ℕ) < (E.fin[(x.1 : ℕ)]'hk).length),
      multAtK s E x = (E.fin[(x.1 : ℕ)]'hk)[(x.2 : ℕ)]'hi := by
    intro x
    have hk : (x.1 : ℕ) < E.fin.length := by have := x.1.2; omega
    have hl := hl2 x.1 x.1.2
    rw [List.getD_eq_getElem _ _ hk] at hl
    have hi : (x.2 : ℕ) < (E.fin[(x.1 : ℕ)]'hk).length := by rw [hl]; exact x.2.2
    refine ⟨hk, hi, ?_⟩
    simp only [multAtK, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
  refine ⟨h1, h2, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨hk, hi, he⟩ := hlen x
    rw [he]; exact h1 _ (List.getElem_mem hk) _ (List.getElem_mem hi)
  · obtain ⟨hk, hi, he⟩ := hlen x
    have hkz : (x.1 : ℕ) < (s.fins.zip E.fin).length := by
      rw [List.length_zip]; exact lt_min x.1.2 hk
    have hm1 := h3 _ (List.getElem_mem hkz)
    rw [List.getElem_zip] at hm1
    have hiz : (x.2 : ℕ) < (s.fins[(x.1 : ℕ)].places.zip (E.fin[(x.1 : ℕ)]'hk)).length := by
      rw [List.length_zip]; exact lt_min x.2.2 hi
    have hm2 := hm1 _ (List.getElem_mem hiz)
    rw [List.getElem_zip] at hm2
    rcases hm2 with h0 | hd
    · exact absurd (he.trans h0) hx
    · exact hd

/-- **The branch `Y₀`.** -/
theorem exists_Y0σ {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (C : Curve K) (f : Poly K)
    (xA yA : K) (hy0 : yA ≠ 0) (hn : 1 ≤ C.n) (hfy : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∃ Y₀ : PowerSeries ℚ_[p], Y₀ ^ C.n = shiftQpσ σ₀ f xA ∧
      PowerSeries.constantCoeff Y₀ = σ₀ yA := by
  have hc : PowerSeries.constantCoeff (shiftQpσ σ₀ f xA) = σ₀ yA ^ C.n := by
    rw [shiftQpσ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add, qpPolyσ, eval_map,
      ← map_pow, hfy, eval₂_at_apply]
  refine G5.exists_branch_n C.n _ _ hc ?_
  refine IsUnit.mul (Ne.isUnit (by exact_mod_cast (show C.n ≠ 0 by omega)))
    (Ne.isUnit (pow_ne_zero _ ((map_ne_zero σ₀).2 hy0)))

end Risch.G5.K
