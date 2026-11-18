import Risch.G5.S5Coords

/-!
# ADR 0038 P4, part 22: `discAll` per place, and the branch `Y₀`

* `discAll_spec`: `E ≥ 0`, `E = 0` at infinity, and every listed place with `E(w) ≠ 0` passes
  `inDisc`.
* `exists_Y0`: the branch `Y₀ ∈ ℚ_p⟦t⟧` with `Y₀ⁿ = f(x_A + t)`, `Y₀(0) = y_A` (Hensel, `y_A ≠ 0`).
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

/-- **`discAll` per place.** -/
theorem discAll_spec {p : ℕ} {xA yA : ℚ} {s : WSupp} {E : Mults} (hE : checkMults s E = true)
    (h : discAll p xA yA s E = true) :
    (∀ l ∈ E.fin, ∀ x ∈ l, 0 ≤ x) ∧ (∀ x ∈ E.inf, x = 0) ∧ (∀ x : LPlace s, 0 ≤ multAt s E x) ∧
      ∀ x : LPlace s, multAt s E x ≠ 0 → inDisc p xA yA s.fins[x.1].places[x.2] = true := by
  simp only [discAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hE
  have hlen : ∀ x : LPlace s, ∃ (hk : (x.1 : ℕ) < E.fin.length)
      (hi : (x.2 : ℕ) < (E.fin[(x.1 : ℕ)]'hk).length),
      multAt s E x = (E.fin[(x.1 : ℕ)]'hk)[(x.2 : ℕ)]'hi := by
    intro x
    have hk : (x.1 : ℕ) < E.fin.length := by have := x.1.2; omega
    have hl := hl2 x.1 x.1.2
    rw [List.getD_eq_getElem _ _ hk] at hl
    have hi : (x.2 : ℕ) < (E.fin[(x.1 : ℕ)]'hk).length := by rw [hl]; exact x.2.2
    refine ⟨hk, hi, ?_⟩
    simp only [multAt, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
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
theorem exists_Y0 {p : ℕ} [Fact p.Prime] (C : Curve) (f : PQ) (xA yA : ℚ) (hy0 : yA ≠ 0)
    (hn : 1 ≤ C.n) (hfy : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∃ Y₀ : PowerSeries ℚ_[p], Y₀ ^ C.n = shiftQp p f xA ∧
      PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]) := by
  have hc : PowerSeries.constantCoeff (shiftQp p f xA) = ((yA : ℚ) : ℚ_[p]) ^ C.n := by
    rw [shiftQp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add, qpPoly, eval_map,
      ← Rat.cast_pow, hfy, ← eq_ratCast (algebraMap ℚ ℚ_[p]) xA, eval₂_at_apply, eq_ratCast]
  refine exists_branch_n C.n _ _ hc ?_
  refine IsUnit.mul (Ne.isUnit (by exact_mod_cast (show C.n ≠ 0 by omega)))
    (Ne.isUnit (pow_ne_zero _ (by exact_mod_cast hy0)))

end Risch.G5
