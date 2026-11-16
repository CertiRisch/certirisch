import Risch.NumField.Subset

/-!
# ADR 0033 N1, S1b: degree patterns

`natDegree_mem_subSums`: a checked factorization mod `p` constrains the degree of every monic
integer factor of `f`.
-/

open Polynomial CompPoly Risch.GC

namespace Risch.NumField

/-- `allDistinct` as a statement about indices. -/
lemma allDistinct_spec {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) (h : allDistinct xs = true)
    (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j) : xs[i] ≠ xs[j] := by
  intro heq
  unfold allDistinct at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h i hi j hj
  simp [hij, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, heq] at this

lemma prime_of_checkModFac {fz : List ℤ} {c : ModFac} {ds : List ℕ}
    (h : checkModFac fz c = some ds) : c.p.Prime := by
  unfold checkModFac at h
  split at h
  · assumption
  · simp at h

/-- Unpacking `checkModFac` into plain facts. -/
lemma checkModFac_spec {fz : List ℤ} {c : ModFac} {ds : List ℕ} [Fact c.p.Prime] [Fact (1 < c.p)]
    (h : checkModFac fz c = some ds) :
    (∀ x ∈ c.facs.map (polyZ c.p), x.leadingCoeff = 1 ∧ 1 ≤ x.natDegree) ∧
    (c.facs.map (polyZ c.p)).prod = polyZ c.p fz ∧
    allDistinct (c.facs.map (polyZ c.p)) = true ∧
    (c.facs.map (polyZ c.p)).length = c.rabin.length ∧
    (∀ x ∈ (c.facs.map (polyZ c.p)).zip c.rabin, rabinCheck c.p x.1 x.1.natDegree x.2 = true) ∧
    ds = (c.facs.map (polyZ c.p)).map (·.natDegree) := by
  unfold checkModFac at h
  split at h
  case isFalse => simp at h
  dsimp only at h
  split at h
  case isFalse => simp at h
  rename_i hc
  simp only [Option.some.injEq] at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hmon, hprod⟩, hdist⟩, hlen⟩, hrab⟩ := hc
  exact ⟨hmon, hprod, hdist, hlen, hrab, h.symm⟩

/-- The product bridge: `toPoly` of a list product is the product over indices. -/
lemma toPoly_list_prod_fin {R : Type*} [Field R] [DecidableEq R] (gs : List (Poly R)) :
    CPolynomial.toPoly gs.prod = ∏ i : Fin gs.length, CPolynomial.toPoly gs[i] := by
  induction gs with
  | nil => simp [CPolynomial.toPoly_one]
  | cons a l ih =>
    rw [List.prod_cons, CPolynomial.toPoly_mul, ih]
    exact (Fin.prod_univ_succ (fun i : Fin (l.length + 1) => CPolynomial.toPoly (a :: l)[i])).symm

/-- The core argument, over plain facts about the factor list. -/
lemma natDegree_mem_of_factors (p : ℕ) [Fact p.Prime] (gs : List (Poly (ZMod p))) (fz : List ℤ)
    (hmon : ∀ x ∈ gs, (CPolynomial.toPoly x).Monic)
    (hirr : ∀ x ∈ gs, Irreducible (CPolynomial.toPoly x))
    (hd : ∀ (i j : ℕ) (hi : i < gs.length) (hj : j < gs.length), i ≠ j → gs[i] ≠ gs[j])
    (hprod : CPolynomial.toPoly gs.prod = (toPolyZ fz).map (Int.castRingHom (ZMod p)))
    {g h' : ℤ[X]} (hg : g.Monic) (hgh : g * h' = toPolyZ fz) :
    g.natDegree ∈ subSums (gs.map (·.natDegree)) := by
  classical
  set π := Int.castRingHom (ZMod p)
  let G : Fin gs.length → (ZMod p)[X] := fun i => CPolynomial.toPoly gs[i]
  have hGm : ∀ i ∈ (Finset.univ : Finset (Fin gs.length)), (G i).Monic :=
    fun i _ => hmon _ (List.getElem_mem _)
  have hGi : ∀ i ∈ (Finset.univ : Finset (Fin gs.length)), Irreducible (G i) :=
    fun i _ => hirr _ (List.getElem_mem _)
  have hGd : ∀ i ∈ (Finset.univ : Finset (Fin gs.length)),
      ∀ j ∈ (Finset.univ : Finset (Fin gs.length)), i ≠ j → G i ≠ G j :=
    fun i _ j _ hij hG => hd i j i.2 j.2 (fun h => hij (Fin.ext h)) (CPolynomial.toPoly_injective hG)
  have hdvd : g.map π ∣ ∏ i, G i := by
    rw [← toPoly_list_prod_fin, hprod, ← hgh, Polynomial.map_mul]; exact dvd_mul_right _ _
  have heq := eq_prod_of_dvd_prod Finset.univ G hGm hGi hGd (hg.map π) hdvd
  have hdeg := congrArg Polynomial.natDegree heq
  rw [hg.natDegree_map, natDegree_prod_of_monic _ _ fun i hi =>
    hGm i (Finset.mem_univ _)] at hdeg
  rw [hdeg]
  have := sum_mem_subSums_map gs (·.natDegree) (Finset.univ.filter fun i => G i ∣ g.map π)
  convert this using 2
  exact (CPolynomial.natDegree_toPoly _).symm

/-- **S1b (ADR 0033).** A checked factorization mod `p`: every monic integer factor of `f` has a
degree that is a sub-sum of the pattern. -/
theorem natDegree_mem_subSums {fz : List ℤ} {c : ModFac} {ds : List ℕ}
    (h : checkModFac fz c = some ds) {g h' : ℤ[X]} (hg : g.Monic) (hh : h'.Monic)
    (hgh : g * h' = toPolyZ fz) : g.natDegree ∈ subSums ds := by
  have hp := prime_of_checkModFac h
  have : Fact c.p.Prime := ⟨hp⟩
  have : Fact (1 < c.p) := ⟨hp.one_lt⟩
  obtain ⟨hmon, hprod, hdist, hlen, hrab, rfl⟩ := checkModFac_spec h
  set gs := c.facs.map (polyZ c.p)
  have hmon' : ∀ x ∈ gs, (CPolynomial.toPoly x).Monic := fun x hx => by
    rw [Polynomial.Monic.def, ← CPolynomial.leadingCoeff_toPoly]; exact (hmon x hx).1
  have hirr : ∀ x ∈ gs, Irreducible (CPolynomial.toPoly x) := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi2 : i < c.rabin.length := hlen ▸ hi
    have hz : i < (gs.zip c.rabin).length := by rw [List.length_zip, ← hlen, Nat.min_self]; exact hi
    have hmz := hrab _ (List.getElem_mem hz)
    rw [List.getElem_zip] at hmz
    exact irreducible_of_rabinCheck c.p _ (hmon' _ hx) (hmon _ hx).2 _ hmz
  exact natDegree_mem_of_factors c.p gs fz hmon' hirr (allDistinct_spec gs hdist)
    (by rw [hprod, toPoly_polyZ]) hg hgh

end Risch.NumField
