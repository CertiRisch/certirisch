import Risch.NumField.Irreducible
import Risch.NumField.ModFacComplete
import Risch.GC.Places.Defs

/-!
# Milestone W, W1: the completeness of `checkIrrZ` (ADR 0033's Zassenhaus certificate)

**G-S1** `Risch.G5.checkIrrZ_complete` (signed off by the lead): every monic irreducible
`m ∈ ℚ[z]` has a `ZCert` that `checkIrrZ` accepts; its corollary `Risch.G5.checkIrrQZ_complete`
for `checkIrrQZ` (`Risch/GC/Places/Defs.lean`).

The certificate built (the scope note's steps 1–8): the scale `D` = the product of `m`'s
coefficient denominators (W1a); one pattern prime `p` with `fz mod p` squarefree (W1b); its factors
are the Hensel lifts mod `p^k` (W1e, `liftList`) of `fz mod p`'s monic irreducible factors (W1c),
with Rabin witnesses (W1d); `k` past the Mignotte bound; the exhaustion passes because a zero
remainder would give a monic integer factor of `fz` of degree strictly between `0` and `n` (W1f).
-/

open Polynomial CompPoly Risch.GC

namespace Risch.NumField

namespace W1

/-! ## W1a: the scale -/

theorem den_mul_eq_one (q : ℚ) (j : ℤ) : (q * (((q.den : ℤ) * j : ℤ) : ℚ)).den = 1 := by
  have : q * (((q.den : ℤ) * j : ℤ) : ℚ) = ((q.num * j : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [this]
  exact Rat.den_intCast _

/-- The product of the coefficient denominators makes every scaled coefficient integral. -/
theorem exists_scale (m : PQ) (hm : (CPolynomial.toPoly m).Monic) :
    ∃ D : ℕ, 1 ≤ D ∧ (scaled m D).all (·.den == 1) = true := by
  set n := m.natDegree with hn
  refine ⟨∏ i ∈ Finset.range (n + 1), (m.coeff i).den,
    Finset.prod_pos fun i _ => (m.coeff i).den_pos, ?_⟩
  set D := ∏ i ∈ Finset.range (n + 1), (m.coeff i).den with hD
  simp only [scaled, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
    beq_iff_eq]
  intro i hi
  rcases Nat.lt_or_ge i n with hlt | hge
  · obtain ⟨j, hj⟩ : (m.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    have : (D : ℚ) ^ (n - i) = (((m.coeff i).den : ℤ) * (j * (D : ℤ) ^ (n - i - 1)) : ℤ) := by
      rw [show n - i = (n - i - 1) + 1 by omega, pow_succ]
      push_cast
      rw [hj]; push_cast; ring
    rw [this]
    exact den_mul_eq_one _ _
  · have hi' : i = n := by omega
    have hc : m.coeff n = 1 := by
      rw [CPolynomial.coeff_toPoly, hn, CPolynomial.natDegree_toPoly, ← leadingCoeff, hm]
    rw [hi', hc, Nat.sub_self, pow_zero, mul_one]
    rfl

/-- `fz` maps to `m.scaleRoots D` over `ℚ` (as in `exists_int_factor`). -/
theorem map_toPolyZ_scaled (m : PQ) (D : ℕ) (hint : (scaled m D).all (·.den == 1) = true) :
    (toPolyZ ((scaled m D).map (·.num))).map (algebraMap ℤ ℚ) =
      (CPolynomial.toPoly m).scaleRoots (D : ℚ) := by
  have hn : m.natDegree = (CPolynomial.toPoly m).natDegree := CPolynomial.natDegree_toPoly m
  have hlen : (scaled m D).length = m.natDegree + 1 := by simp [scaled]
  ext i
  rw [coeff_map, coeff_scaleRoots, coeff_toPolyZ]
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
    have : (CPolynomial.toPoly m).coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this]

theorem monic_of_map_rat {F : ℤ[X]} (h : (F.map (algebraMap ℤ ℚ)).Monic) : F.Monic := by
  unfold Monic at h ⊢
  rw [leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℚ))] at h
  exact (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h, map_one])

/-- Scaling the roots by a nonzero factor keeps a monic polynomial irreducible (it is inverted by
scaling by the inverse). -/
theorem irreducible_scaleRoots {M : ℚ[X]} (hM : M.Monic) (hirr : Irreducible M) {D : ℚ}
    (hD : D ≠ 0) : Irreducible (M.scaleRoots D) := by
  have hMs := (monic_scaleRoots_iff D).mpr hM
  refine hMs.irreducible_iff_natDegree.mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have h0 := congrArg natDegree h1
    rw [natDegree_scaleRoots, natDegree_one, hM.natDegree_eq_zero] at h0
    exact hirr.not_isUnit (h0 ▸ isUnit_one)
  · have hback : M = f.scaleRoots D⁻¹ * g.scaleRoots D⁻¹ := by
      rw [← mul_scaleRoots' _ _ _ (by rw [hf.leadingCoeff, hg.leadingCoeff]; norm_num), hfg,
        ← scaleRoots_mul, mul_inv_cancel₀ hD, scaleRoots_one]
    have := (hM.irreducible_iff_natDegree.mp hirr).2 _ _ ((monic_scaleRoots_iff _).mpr hf)
      ((monic_scaleRoots_iff _).mpr hg) hback.symm
    simpa [natDegree_scaleRoots] using this

/-- A monic integer divisor of a monic `F` irreducible over `ℚ` has degree `0` or `deg F`. -/
theorem natDegree_of_dvd {F : ℤ[X]} (hF : F.Monic) (hirr : Irreducible (F.map (algebraMap ℤ ℚ)))
    {G : ℤ[X]} (hG : G.Monic) (hd : G ∣ F) : G.natDegree = 0 ∨ G.natDegree = F.natDegree := by
  obtain ⟨H, rfl⟩ := hd
  have hH : H.Monic := by
    have := hF.leadingCoeff
    rwa [leadingCoeff_monic_mul hG] at this
  rw [Polynomial.map_mul] at hirr
  rcases ((hG.map _).mul (hH.map _)).irreducible_iff_natDegree.mp hirr |>.2 _ _ (hG.map _)
    (hH.map _) rfl with h | h
  · left; rwa [hG.natDegree_map] at h
  · right; rw [hH.natDegree_map] at h; rw [hG.natDegree_mul hH, h, add_zero]

end W1

end Risch.NumField
