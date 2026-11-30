import Risch.AlgC.M2.RB.PsiRow

/-!
# ADR 0058 part B, stage B2: a linear block's contribution to a row

For a linear `Rᵢ = z − r`: `ℚ(r) = ℚ`, so `R_j` is the minimal polynomial over it of each root `β`,
`π_r(β) = −R_{j,d−1}/d` (`avgOver_rat_root`), and `psiBlockQ`'s row contribution is
`Σ_{R_j(β)=0} βˡ·ψᵢ^{(r)}(π_r(β))` (`blockRow_Q`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField Risch.GC Risch.GCInt IntermediateField

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `ℚ → ℚ(r)` is onto for a rational `r`. -/
lemma algebraMap_adjoin_rat_surj (r : ℚ) :
    Function.Surjective (algebraMap ℚ (IntermediateField.adjoin ℚ {(r : Ck)})) := by
  rintro ⟨w, hw⟩
  have hbot : IntermediateField.adjoin ℚ {(r : Ck)} = ⊥ :=
    adjoin_simple_eq_bot_iff.2 (by simp)
  rw [hbot] at hw
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hw
  exact ⟨q, rfl⟩

/-- **`π_r` of a root of a monic irreducible `R_j` over ℚ**, `r` rational: the average of its roots. -/
theorem avgOver_rat_root (r : ℚ) (Rj : PQ) (hm : Rj.leadingCoeff = 1) (hirr : Irreducible (tp Rj))
    (β : Ck) (hβ : (tp Rj).eval₂ (algebraMap ℚ Ck) β = 0) :
    avgOver (r : Ck) β = ((-Rj.coeff (Rj.natDegree - 1) / Rj.natDegree : ℚ) : Ck) := by
  set K := IntermediateField.adjoin ℚ {(r : Ck)}
  set e : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K)
    ⟨(algebraMap ℚ K).injective, algebraMap_adjoin_rat_surj r⟩
  have hmon : (tp Rj).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hm]
  have hnat : (tp Rj).natDegree = Rj.natDegree := (CPolynomial.natDegree_toPoly Rj).symm
  have hd : 1 ≤ Rj.natDegree := by rw [← hnat]; exact hirr.natDegree_pos
  have hmin : minpoly K β = (tp Rj).map e.toRingHom := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (hmon.map _)).symm
    · have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).2 hirr
      simpa using this
    · rw [aeval_def, eval₂_map]
      have : (algebraMap K Ck).comp e.toRingHom = algebraMap ℚ Ck := RingHom.ext_rat _ _
      rw [this, hβ]
  have hnc : (tp Rj).nextCoeff = Rj.coeff (Rj.natDegree - 1) := by
    rw [nextCoeff, hnat, if_neg (show ¬ Rj.natDegree = 0 by omega)]
    exact (CPolynomial.coeff_toPoly Rj _).symm
  rw [avgOver, hmin, natDegree_map, nextCoeff_map (f := e.toRingHom) e.injective, hnc, hnat]
  have hc : ((e.toRingHom (Rj.coeff (Rj.natDegree - 1)) : K) : Ck) = (Rj.coeff (Rj.natDegree - 1) : Ck) := by
    show ((algebraMap ℚ K (Rj.coeff _) : K) : Ck) = _
    rw [← IntermediateField.algebraMap_apply, eq_ratCast]
    exact map_ratCast _ _
  rw [hc]
  push_cast
  ring


lemma coordAt_one_rat (r : Ck) (q : ℚ) : coordAt 1 r (q : Ck) 0 = q := by
  have hex : ∃ a : Fin 1 → ℚ, (q : Ck) = ∑ j, (a j : Ck) * r ^ (j : ℕ) := ⟨fun _ => q, by simp⟩
  unfold coordAt
  rw [dite_cond_eq_true (eq_true hex), dif_pos (by norm_num : 0 < 1)]
  have h := Classical.choose_spec hex
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_zero, pow_zero, mul_one,
    Finset.sum_singleton] at h
  exact_mod_cast h.symm

/-- `psiBlockQ`'s single row. -/
lemma cell_psiBlockQ (Rj : PQ) (l : ℕ) (hl : l < Rj.natDegree) :
    cell (psiBlockQ Rj) 0 l =
      -(((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray[Rj.natDegree - 1]!) /
        (Rj.natDegree : ℚ) *
      (psGen id ((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray
        Rj.natDegree Rj.natDegree)[l]! := by
  unfold cell psiBlockQ
  simp only []
  rw [getElem!_pos _ 0 (by simp), getElem!_pos _ l (by simp [hl])]
  simp


/-- **Block `i`'s contribution to row `(j, l)`, linear `Rᵢ`.** -/
theorem blockRow_Q (Ri Rj : PQ) (h1 : Ri.natDegree = 1) (hmi : Ri.leadingCoeff = 1)
    (hmj : Rj.leadingCoeff = 1) (hirr : Irreducible (tp Rj)) (c : List PQ)
    (hc : ∀ k < Ri.natDegree, (c.getD k 0).natDegree < Ri.natDegree) (l : ℕ) (hl : l < Rj.natDegree) :
    ((blockRow (psiBlockQ Rj) c Ri.natDegree l : ℚ) : Ck) =
      ∑ β ∈ rootsZ Ck Rj, β ^ l * ∑ ρ ∈ rootsZ Ck Ri, psiAt c Ri.natDegree ρ (avgOver ρ β) := by
  classical
  -- the root of `Rᵢ`
  set r : ℚ := -Ri.coeff 0
  have hRi : tp Ri = X - Polynomial.C r := by
    have hmon : (tp Ri).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hmi]
    rw [hmon.eq_X_add_C (by rw [← CPolynomial.natDegree_toPoly, h1]), ← CPolynomial.coeff_toPoly]
    simp [r, sub_eq_add_neg]
  have hroots : rootsZ Ck Ri = {(r : Ck)} := by
    rw [rootsZ, hRi, Polynomial.map_sub, map_X, Polynomial.map_C, roots_X_sub_C, eq_ratCast]
    simp
  have harr : ((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff) =
      (List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k := by
    simp [hmj]
  have hd : 1 ≤ Rj.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact hirr.natDegree_pos
  have hpi : -(((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray[Rj.natDegree - 1]!) /
      (Rj.natDegree : ℚ) = -Rj.coeff (Rj.natDegree - 1) / Rj.natDegree := by
    rw [harr, getElem!_pos _ _ (by simp only [List.size_toArray, List.length_map, List.length_range]; omega)]
    simp
  have hc0 : (c.getD 0 0).natDegree = 0 := by have := hc 0 (by omega); omega
  have hcval : ∀ ρ : Ck, cval ρ (c.getD 0 0) = ((c.getD 0 0).coeff 0 : Ck) := fun ρ => by
    rw [cval, eq_C_of_natDegree_eq_zero (p := tp (c.getD 0 0)) (by rw [← CPolynomial.natDegree_toPoly]; exact hc0), eval₂_C,
      eq_ratCast, ← CPolynomial.coeff_toPoly]
  rw [blockRow, h1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_mod, Nat.zero_div, mul_one]
  rw [cell_psiBlockQ Rj l hl, hpi, harr, Rat.cast_mul, Rat.cast_mul,
    psGen_Q_cast Rj hmj Rj.natDegree l hl, hroots]
  simp only [Finset.sum_singleton]
  have hstep : ∀ β ∈ rootsZ Ck Rj, β ^ l * psiAt c 1 (r : Ck) (avgOver (r : Ck) β) =
      β ^ l * (((c.getD 0 0).coeff 0 : Ck) * ((-Rj.coeff (Rj.natDegree - 1) / Rj.natDegree : ℚ) : Ck)) := by
    intro β hβ
    have hRj0 : Rj ≠ 0 := ne_zero_of_lc hmj
    rw [avgOver_rat_root r Rj hmj hirr β ((mem_rootsZ hRj0 β).1 hβ), psiAt]
    simp only [Finset.range_one, Finset.sum_singleton, hcval, coordAt_one_rat]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, sum_rootsZ_pow Rj hirr]
  ring

end Risch.AlgC.M2
