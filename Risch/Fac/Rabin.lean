import Risch.Fac.Defs
import Risch.NumField.Complete

/-!
# F1a: the Rabin witnesses are complete (ADR 0052 F-S2)

`rabinWit_complete`: for a monic irreducible `g` over `𝔽_p`, the computed witnesses `rabinWit p g`
(the Bézout pairs CompPoly's `normXgcd` returns) pass ADR 0025's `rabinCheck`.

The mathematics is `Risch.NumField.W1.exists_rabinCheck` (some witnesses exist, from Mathlib's
`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`); what is new here is that the computed
pair works: `normXgcd`'s gcd is `1` for coprime inputs, and `ofFp` round-trips through
`ofIntList`. GCL §8.4 (Berlekamp's setting); Rabin's test as in ADR 0025.
-/

open Polynomial CompPoly Risch.GC Risch.NumField

namespace Risch.AlgC

/-- `ztrim` drops trailing zeros only: coefficients are unchanged. -/
theorem getD_ztrim (l : List ℤ) (i : ℕ) : (ztrim l).getD i 0 = l.getD i 0 := by
  set Z := (l.reverse.takeWhile (· == 0)).reverse with hZ
  have hsplit : l = ztrim l ++ Z := by
    rw [hZ]; unfold ztrim
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  have hz : ∀ x ∈ Z, x = 0 := by
    intro x hx
    rw [hZ, List.mem_reverse] at hx
    simpa using List.mem_takeWhile_imp hx
  conv_rhs => rw [hsplit]
  by_cases hi : i < (ztrim l).length
  · rw [List.getD_append _ _ _ _ hi]
  · rw [not_lt] at hi
    rw [List.getD_append_right _ _ _ _ hi, List.getD_eq_default _ _ hi, List.getD_eq_getElem?_getD]
    cases h : Z[i - (ztrim l).length]? with
    | none => rfl
    | some x => exact (hz x (List.mem_of_getElem? h)).symm

section ModP

variable (p : ℕ) [Fact p.Prime]

/-- `ofFp` round-trips through ADR 0025's `ofIntList`. -/
theorem ofIntList_ofFp (g : Poly (ZMod p)) : ofIntList p (ofFp p g) = g := by
  apply CPolynomial.toPoly_injective
  rw [W1.toPoly_ofIntList]
  ext i
  rw [Polynomial.coeff_map, coeff_toPolyZ, ofFp, getD_ztrim, getD_range_map,
    ← CPolynomial.coeff_toPoly]
  split_ifs with hi
  · simp
  · rw [CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    simp

/-- **F-S2.** The Rabin witnesses pass for every monic irreducible `g` over `𝔽_p`. -/
theorem rabinWit_complete (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1)
    (hirr : Irreducible (CPolynomial.toPoly g)) :
    rabinCheck p g g.natDegree (rabinWit p g) = true := by
  have hm : (CPolynomial.toPoly g).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hg]
  set G := CPolynomial.toPoly g with hG
  have hn : g.natDegree = G.natDegree := CPolynomial.natDegree_toPoly g
  have hpos : 0 < G.natDegree := hirr.natDegree_pos
  have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
  have key : ∀ m, G.natDegree ∣ m ↔ G ∣ X ^ p ^ m - X := fun m => by
    have := hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := m)
    rwa [hcard] at this
  -- the witness polynomial is coprime to `g`
  have hcop : ∀ r ∈ g.natDegree.primeFactorsList.dedup,
      IsCoprime (CPolynomial.toPoly (frob p g (g.natDegree / r) - CPolynomial.X % g)) G := by
    intro r hr
    rw [List.mem_dedup, Nat.mem_primeFactorsList (by omega)] at hr
    obtain ⟨hrp, hrn⟩ := hr
    have hc : IsCoprime (X ^ p ^ (g.natDegree / r) - X : (ZMod p)[X]) G := by
      apply IsCoprime.symm
      rw [hirr.coprime_iff_not_dvd]
      intro hd
      rw [← key, ← hn] at hd
      have h1 : 0 < g.natDegree / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrn) hrp.pos
      have h2 : g.natDegree / r < g.natDegree := Nat.div_lt_self (by omega) hrp.one_lt
      exact absurd (Nat.le_of_dvd h1 hd) (by omega)
    rw [CPolynomial.toPoly_sub, toPoly_frob p g hm, toPoly_mod_monic hm, CPolynomial.X_toPoly]
    have h1 := EuclideanDomain.div_add_mod (X ^ p ^ (g.natDegree / r) : (ZMod p)[X]) G
    have h2 := EuclideanDomain.div_add_mod (X : (ZMod p)[X]) G
    have : X ^ p ^ (g.natDegree / r) % G - X % G =
        (X ^ p ^ (g.natDegree / r) - X) + G * (X / G - X ^ p ^ (g.natDegree / r) / G) := by
      linear_combination h1 - h2
    rw [this]
    exact hc.add_mul_left_left _
  simp only [rabinCheck, rabinWit, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.length_map]
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · apply CPolynomial.toPoly_injective
    rw [toPoly_frob p g hm, toPoly_mod_monic hm, CPolynomial.X_toPoly]
    apply Polynomial.mod_eq_of_dvd_sub
    rw [hn]
    exact (key _).1 dvd_rfl
  · rintro ⟨r, st⟩ hy
    rw [List.zip_map_right, List.mem_map] at hy
    obtain ⟨⟨r1, r2⟩, hmem, hrs⟩ := hy
    have h12 : r1 = r2 := W1.eq_of_mem_zip_self _ _ _ hmem
    subst h12
    simp only [Prod.map, id, Prod.mk.injEq] at hrs
    obtain ⟨rfl, rfl⟩ := hrs
    have hr : r1 ∈ g.natDegree.primeFactorsList.dedup := (List.of_mem_zip hmem).1
    set w := frob p g (g.natDegree / r1) - CPolynomial.X % g with hw
    have hb := CPolynomial.normXgcd_bezout w g 0
    simp only [CPolynomial.Bezout] at hb
    have h1 : (CPolynomial.normXgcd w g).1 = 1 := by
      apply CPolynomial.toPoly_injective
      rw [CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one, normalize_eq_one]
      exact (hcop r1 hr).isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _)
        (EuclideanDomain.gcd_dvd_right _ _)
    rw [ofIntList_ofFp, ofIntList_ofFp]
    rw [← h1, hb]

end ModP

end Risch.AlgC
