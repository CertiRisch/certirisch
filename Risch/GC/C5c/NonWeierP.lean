import Risch.GC.C5c.Torsion

/-!
# ADR 0065 C5c-5, L8-P: a nonzero Taylor determinant gives a left inverse mod `p` for almost every `p`

`invLQ M`: the rows of `M⁻¹` (`M` square over `ℚ`, `detK M ≠ 0`) as lists. It is an exact left inverse, so
`leftInvPK`'s identity test reads `0`; its other tests are `p`-integrality, which holds at every realized prime not
dividing `N`, the product of the denominators of `M`'s and `M⁻¹`'s entries (`exists_leftInv_of_detK`).
`exists_leftInv_of_det` is the instance at `taylorC … g`, with `(holoIdxC n δ).length = genusC δ` from `δ.length = n`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K

/-! ## Lengths -/

lemma sum_range_getDZ (f : ℤ → ℕ) : ∀ l : List ℤ,
    ((List.range l.length).map fun i => f (l.getD i 0)).sum = (l.map f).sum
  | [] => by simp
  | d :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, List.map_cons,
      List.sum_cons]
    congr 1
    simpa [Function.comp_def] using sum_range_getDZ f l

/-- `|holoIdxC n δ| = genusC δ` when `δ.length = n`. -/
lemma length_holoIdxC (n : ℕ) (δ : List ℤ) (hδ : δ.length = n) : (holoIdxC n δ).length = genusC δ := by
  rcases δ with _ | ⟨d0, δ'⟩
  · subst hδ; rfl
  · subst hδ
    rw [holoIdxC, List.length_flatMap, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      if_pos rfl, List.length_nil, zero_add, List.map_map, genusC, List.drop_one, List.tail_cons]
    rw [← sum_range_getDZ (fun d => (d - 1).toNat) δ']
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp

lemma length_taylorC (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (δ : List ℤ) (d : ℕ) :
    (taylorC n mc xA a δ d).length = (holoIdxC n δ).length := by
  rw [taylorC_eq, List.length_map]

lemma length_row_taylorC (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (δ : List ℤ) (d : ℕ) :
    ∀ r ∈ taylorC n mc xA a δ d, r.length = d := by
  intro r hr
  rw [taylorC_eq, List.mem_map] at hr
  obtain ⟨_, -, rfl⟩ := hr
  simp

/-! ## The exact left inverse of a square list matrix -/

section LeftInv

open Risch.G5.K

private lemma zip_range_sumQ (h : List ℚ → ℚ) : ∀ (M : List (List ℚ)) (φ : ℕ → ℚ),
    ((((List.range M.length).map φ).zip M).map fun lr => lr.1 * h lr.2).sum =
      ((List.range M.length).map fun i => φ i * h (M.getD i [])).sum
  | [], _ => by simp
  | r :: rs, φ => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons,
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    have := zip_range_sumQ h rs (φ ∘ Nat.succ)
    simpa [Function.comp_def] using this

/-- Entry `(a, i)` of `M⁻¹` (`0` outside). -/
noncomputable def invEntQ (g : ℕ) (M : List (List ℚ)) (a i : ℕ) : ℚ :=
  if h : a < g ∧ i < g then (toMatK g M)⁻¹ ⟨a, h.1⟩ ⟨i, h.2⟩ else 0

/-- The rows of `M⁻¹`. -/
noncomputable def invLQ (g : ℕ) (M : List (List ℚ)) : List (List ℚ) :=
  (List.range g).map fun a => (List.range g).map fun i => invEntQ g M a i

lemma invLQ_mul (g : ℕ) (M : List (List ℚ)) (hlen : M.length = g) (hdet : (toMatK g M).det ≠ 0)
    (a b : ℕ) (ha : a < g) (hb : b < g) :
    ((((invLQ g M).getD a []).zip M).map fun lr => lr.1 * sgetK lr.2 b).sum = if a = b then 1 else 0 := by
  have hrow : (invLQ g M).getD a [] = (List.range g).map (invEntQ g M a) := by
    unfold invLQ
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range]
  rw [hrow, ← hlen, zip_range_sumQ (fun r => sgetK r b), hlen, sum_range_listK]
  have hinv := Matrix.nonsing_inv_mul (toMatK g M) (isUnit_iff_ne_zero.2 hdet)
  have hab := congrFun (congrFun hinv ⟨a, ha⟩) ⟨b, hb⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hab
  have hab' : (if (⟨a, ha⟩ : Fin g) = ⟨b, hb⟩ then (1 : ℚ) else 0) = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [h, Fin.ext_iff]
  rw [← hab', ← hab]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold invEntQ
  simp only [show a < g ∧ (i : ℕ) < g from ⟨ha, i.2⟩]
  rfl

/-- At a realized prime, a rational whose denominator is prime to `p` is integral. -/
lemma pIntK_of_den {R : DegOnePrime ℚ} [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]} (hR : R.Realizes σ) (q : ℚ)
    (h : ¬ R.p ∣ q.den) : pIntK R q = true := by
  refine (hR.isInt_iff q).2 ?_
  rw [σ_eq_cast]
  refine (norm_le_one_iff_Zq q).2 ((mem_Zq R.p).2 ?_)
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- **L8-P, for any square list matrix.** -/
theorem exists_leftInv_of_detK (g : ℕ) (M : List (List ℚ)) (hlen : M.length = g) (hrow : ∀ r ∈ M, r.length = g)
    (hdet : detK M ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ (R : DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]), R.Realizes σ → ¬ R.p ∣ N →
      leftInvPK R (invLQ g M) M g = true := by
  classical
  rw [detK_eq_det_toMatK g M hlen hrow] at hdet
  refine ⟨((invLQ g M ++ M).flatten.map (·.den)).prod, ?_, fun R _ σ hR hN => ?_⟩
  · exact Nat.pos_of_ne_zero (List.prod_ne_zero (by simp [Rat.den_ne_zero]))
  have hint : ∀ q ∈ (invLQ g M ++ M).flatten, pIntK R q = true := fun q hq =>
    pIntK_of_den hR q fun hp => hN (hp.trans (List.dvd_prod (List.mem_map.2 ⟨q, hq, rfl⟩)))
  have h0 := isInt_zero_res_zeroσ R hR
  simp only [leftInvPK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨by simp [invLQ], fun r hr => ⟨?_, fun q hq => hint q
    (List.mem_flatten.2 ⟨r, List.mem_append_left _ hr, hq⟩)⟩⟩,
    fun r hr q hq => hint q (List.mem_flatten.2 ⟨r, List.mem_append_right _ hr, hq⟩)⟩, ?_⟩
  · simp only [invLQ, List.mem_map] at hr
    obtain ⟨_, -, rfl⟩ := hr
    simp [hlen]
  · intro a ha b hb
    rw [List.mem_range] at ha hb
    rw [invLQ_mul g M hlen hdet a b ha hb, sub_self]
    simp only [pZeroK, Bool.and_eq_true, beq_iff_eq]
    exact h0

end LeftInv

/-- **L8-P (`exists_leftInv_of_det`)**: a nonzero Taylor determinant at `g` gives a left inverse at every realized
prime not dividing one `N`. Departures from the draft: `δ.length = n` (the draft's form is false for
`δ = [0, 2]`, `n = 1`: no rows, `genusC = 1`) and `R.Realizes σ` (a `DegOnePrime`'s `isInt` means nothing without
it). -/
theorem exists_leftInv_of_det (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (δ : List ℤ) (hδ : δ.length = n)
    (hdet : detK (taylorC n mc xA a δ (genusC δ)) ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ (R : DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]), R.Realizes σ → ¬ R.p ∣ N →
      ∃ L, leftInvPK R L (taylorC n mc xA a δ (genusC δ)) (genusC δ) = true := by
  obtain ⟨N, hN, h⟩ := exists_leftInv_of_detK (genusC δ) _
    (by rw [length_taylorC, length_holoIdxC n δ hδ]) (length_row_taylorC n mc xA a δ _) hdet
  exact ⟨N, hN, fun R _ σ hR hp => ⟨_, h R σ hR hp⟩⟩

end Risch.GC.C5c
