import Risch.NumField.Bridges

/-!
# ADR 0033 N1, S1a: scaling and Gauss

`exists_int_factor`: a factorization of the monic `m` over `ℚ` gives monic integer factors of
`f = scaleRoots m D`.
-/

open Polynomial CompPoly Risch.GC

namespace Risch.NumField

theorem exists_int_factor (m : PQ) (D : ℕ) (hm : (CPolynomial.toPoly m).Monic) (hD : 1 ≤ D)
    (hint : (scaled m D).all (·.den == 1) = true)
    (hred : ¬ Irreducible (CPolynomial.toPoly m)) (h1 : 1 ≤ m.natDegree) :
    ∃ g h : ℤ[X], g.Monic ∧ h.Monic ∧ g * h = toPolyZ ((scaled m D).map (·.num)) ∧
      0 < g.natDegree ∧ 0 < h.natDegree := by
  set M := CPolynomial.toPoly m with hMdef
  set F := toPolyZ ((scaled m D).map (·.num)) with hFdef
  have hn : m.natDegree = M.natDegree := CPolynomial.natDegree_toPoly m
  have hlen : (scaled m D).length = m.natDegree + 1 := by simp [scaled]
  -- (1) F maps to M.scaleRoots D
  have hmap : F.map (algebraMap ℤ ℚ) = M.scaleRoots (D : ℚ) := by
    ext i
    rw [coeff_map, coeff_scaleRoots, hFdef, coeff_toPolyZ]
    by_cases hi : i < m.natDegree + 1
    · have hi' : i < (scaled m D).length := by rw [hlen]; exact hi
      have hget : (scaled m D)[i] = m.coeff i * (D : ℚ) ^ (m.natDegree - i) := by
        simp [scaled]
      have hden : ((scaled m D)[i]).den = 1 := by
        have := List.all_eq_true.mp hint _ (List.getElem_mem hi')
        simpa using this
      rw [List.getD_eq_getElem _ _ (by simpa using hi')]
      simp only [List.getElem_map, eq_intCast]
      rw [Rat.coe_int_num_of_den_eq_one hden, hget, CPolynomial.coeff_toPoly, hn]
    · rw [List.getD_eq_default _ _ (by simp [hlen]; omega)]
      have : M.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
  -- F is monic
  have hFdeg : F.natDegree = M.natDegree := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℚ)) F, hmap,
      natDegree_scaleRoots]
  have hFmonic : F.Monic := by
    have hmm : (F.map (algebraMap ℤ ℚ)).Monic := by rw [hmap]; exact (monic_scaleRoots_iff _).mpr hm
    unfold Monic at hmm ⊢
    rw [leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℚ))] at hmm
    exact (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [hmm, map_one])
  -- (2) M factors into monic factors of positive degree
  have hM1 : M ≠ 1 := by
    intro h; rw [h] at hn; simp at hn; omega
  obtain ⟨a, b, ha, hb, hab, hda, hdb⟩ : ∃ a b : ℚ[X], a.Monic ∧ b.Monic ∧ a * b = M ∧
      a.natDegree ≠ 0 ∧ b.natDegree ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hred
    refine (hm.irreducible_iff_natDegree).mpr ⟨hM1, fun f g hf hg hfg => ?_⟩
    by_contra h2; push Not at h2
    exact h2.2 (hc f g hf hg hfg h2.1)
  -- (3) map F is reducible
  have hredQ : ¬ Irreducible (F.map (algebraMap ℤ ℚ)) := by
    rw [hmap]
    intro hirr
    have hsc : M.scaleRoots (D : ℚ) = a.scaleRoots (D : ℚ) * b.scaleRoots (D : ℚ) := by
      rw [← hab]; apply mul_scaleRoots'; rw [ha.leadingCoeff, hb.leadingCoeff]; simp
    have := ((monic_scaleRoots_iff _).mpr hm).irreducible_iff_natDegree.mp hirr
    rcases this.2 _ _ ((monic_scaleRoots_iff _).mpr ha) ((monic_scaleRoots_iff _).mpr hb)
      hsc.symm with h | h
    · exact hda (by rwa [natDegree_scaleRoots] at h)
    · exact hdb (by rwa [natDegree_scaleRoots] at h)
  -- (4) Gauss
  have hFred : ¬ Irreducible F := by
    rwa [hFmonic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  have hF1 : F ≠ 1 := by
    intro h; rw [h] at hFdeg; simp at hFdeg; omega
  by_contra hc
  push Not at hc
  apply hFred
  refine (hFmonic.irreducible_iff_natDegree).mpr ⟨hF1, fun f g hf hg hfg => ?_⟩
  by_contra h2; push Not at h2
  exact h2.2 (Nat.le_zero.mp (hc f g hf hg hfg (Nat.pos_of_ne_zero h2.1)))

end Risch.NumField
