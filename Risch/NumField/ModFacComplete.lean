import Risch.NumField.Patterns
import Risch.NumField.HenselLift

/-!
# General number fields: the pattern prime exists (milestone W, W1b–W1d)

Proof helpers for the completeness of `checkIrrZ` (`Risch/NumField/Complete.lean`):

* `exists_rabinCheck` (W1d): every monic irreducible polynomial over `𝔽_q` passes `rabinCheck` with
  some witnesses (the converse of `rabinCheck_spec`, from Mathlib's
  `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`);
* `exists_factors` (W1c): a monic squarefree polynomial over `𝔽_p` is the product of a duplicate-free
  list of monic irreducibles (`normalizedFactors`);
* `exists_prime_squarefree` (W1b): a monic `F ∈ ℤ[X]`, separable over `ℚ`, stays squarefree mod some
  prime (its Bézout pair with `F′`, cleared of denominators);
* `checkModFac_of` (W1c): `checkModFac`'s converse reading, for factors given as integer polynomials.
-/

open Polynomial CompPoly Risch.GC

namespace Risch.NumField

namespace W1

/-- The coefficient list of an integer polynomial. -/
noncomputable def coeffList (P : ℤ[X]) : List ℤ := (List.range (P.natDegree + 1)).map P.coeff

theorem toPolyZ_coeffList (P : ℤ[X]) : toPolyZ (coeffList P) = P := by
  ext i
  rw [coeff_toPolyZ, coeffList, getD_range_map]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem toPoly_polyZ_coeffList (N : ℕ) [Fact (1 < N)] (P : ℤ[X]) :
    CPolynomial.toPoly (polyZ N (coeffList P)) = P.map (Int.castRingHom (ZMod N)) := by
  rw [toPoly_polyZ, toPolyZ_coeffList]

/-- Every polynomial over `ZMod N` is `polyZ` of an integer list. -/
theorem exists_polyZ (N : ℕ) [Fact (1 < N)] (g : (ZMod N)[X]) :
    ∃ cs : List ℤ, CPolynomial.toPoly (polyZ N cs) = g := by
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod N)) ZMod.intCast_surjective g
  exact ⟨coeffList P, toPoly_polyZ_coeffList N P⟩

/-- `toPoly` of a list product. -/
theorem toPoly_list_prod (N : ℕ) [Fact (1 < N)] (l : List (Poly (ZMod N))) :
    CPolynomial.toPoly l.prod = (l.map CPolynomial.toPoly).prod := by
  induction l with
  | nil => simp [CPolynomial.toPoly_one]
  | cons a l ih => rw [List.prod_cons, CPolynomial.toPoly_mul, ih, List.map_cons, List.prod_cons]

/-- A choice of related elements, one per list entry. -/
theorem exists_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∃ b, R a b) → ∃ m, List.Forall₂ R l m
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨m, hm⟩ := exists_forall₂ l fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: m, List.Forall₂.cons hb hm⟩

/-- `allDistinct` of a duplicate-free list (the converse of `allDistinct_spec`). -/
theorem allDistinct_of_nodup {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) (h : xs.Nodup) :
    allDistinct xs = true := by
  unfold allDistinct
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  intro i hi j hj
  by_cases hij : i = j
  · exact Or.inl hij
  · right
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    simp only [Option.some.injEq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    exact fun heq => hij ((h.getElem_inj_iff).mp heq)

section Rabin

variable (q : ℕ) [Fact q.Prime]

theorem toPoly_ofIntList (cs : List ℤ) :
    CPolynomial.toPoly (ofIntList q cs) = (toPolyZ cs).map (Int.castRingHom (ZMod q)) := by
  have : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
  exact toPoly_polyZ q cs

/-- Bézout witnesses for `rabinCheck` from coprimality. -/
theorem exists_bezout (x : Poly (ZMod q)) (hm : (CPolynomial.toPoly x).Monic) (j : ℕ)
    (hcop : IsCoprime (X ^ q ^ j - X : (ZMod q)[X]) (CPolynomial.toPoly x)) :
    ∃ st : List ℤ × List ℤ,
      ofIntList q st.1 * (frob q x j - CPolynomial.X % x) + ofIntList q st.2 * x = 1 := by
  have : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
  obtain ⟨u, v, huv⟩ := hcop
  set G := CPolynomial.toPoly x with hG
  obtain ⟨s, hs⟩ := exists_polyZ q u
  obtain ⟨t, ht⟩ := exists_polyZ q (v + u * (X ^ q ^ j / G - X / G))
  refine ⟨(s, t), CPolynomial.toPoly_injective ?_⟩
  have h1 := EuclideanDomain.div_add_mod (X ^ q ^ j : (ZMod q)[X]) G
  have h2 := EuclideanDomain.div_add_mod (X : (ZMod q)[X]) G
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.toPoly_sub, toPoly_frob q x hm, toPoly_mod_monic hm, CPolynomial.X_toPoly,
    CPolynomial.toPoly_one, toPoly_ofIntList, toPoly_ofIntList, ← toPoly_polyZ, ← toPoly_polyZ, hs,
    ht, ← hG]
  linear_combination huv + u * h1 - u * h2

/-- **Rabin completeness.** A monic irreducible polynomial over `𝔽_q` passes `rabinCheck` with
some witnesses. -/
theorem exists_rabinCheck (x : Poly (ZMod q)) (hm : (CPolynomial.toPoly x).Monic)
    (hirr : Irreducible (CPolynomial.toPoly x)) :
    ∃ w, rabinCheck q x x.natDegree w = true := by
  set G := CPolynomial.toPoly x with hG
  have hn : x.natDegree = G.natDegree := CPolynomial.natDegree_toPoly x
  have hpos : 0 < G.natDegree := hirr.natDegree_pos
  have hcard : Nat.card (ZMod q) = q := Nat.card_zmod q
  have key : ∀ m, G.natDegree ∣ m ↔ G ∣ X ^ q ^ m - X := fun m => by
    have := hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := m)
    rwa [hcard] at this
  have hcop : ∀ r ∈ x.natDegree.primeFactorsList.dedup,
      IsCoprime (X ^ q ^ (x.natDegree / r) - X : (ZMod q)[X]) G := by
    intro r hr
    rw [List.mem_dedup, Nat.mem_primeFactorsList (by omega)] at hr
    obtain ⟨hrp, hrn⟩ := hr
    apply IsCoprime.symm
    rw [hirr.coprime_iff_not_dvd]
    intro hd
    rw [← key, ← hn] at hd
    have h1 : 0 < x.natDegree / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrn) hrp.pos
    have h2 : x.natDegree / r < x.natDegree := Nat.div_lt_self (by omega) hrp.one_lt
    exact absurd (Nat.le_of_dvd h1 hd) (by omega)
  obtain ⟨w, hw⟩ := exists_forall₂
    (R := fun r (st : List ℤ × List ℤ) =>
      ofIntList q st.1 * (frob q x (x.natDegree / r) - CPolynomial.X % x) + ofIntList q st.2 * x = 1)
    _ fun r hr => exists_bezout q x hm _ (hcop r hr)
  rw [List.forall₂_iff_zip] at hw
  refine ⟨w, ?_⟩
  simp only [rabinCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨?_, hw.1⟩, ?_⟩
  · apply CPolynomial.toPoly_injective
    rw [toPoly_frob q x hm, toPoly_mod_monic hm, CPolynomial.X_toPoly]
    apply Polynomial.mod_eq_of_dvd_sub
    rw [hn]
    exact (key _).1 dvd_rfl
  · rintro ⟨r, st⟩ hy
    exact hw.2 hy

end Rabin

/-- **The factorization mod `p`.** A monic squarefree polynomial over `𝔽_p` is the product of a
duplicate-free list of monic irreducibles. -/
theorem exists_factors (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (hf : f.Monic)
    (hsq : Squarefree f) :
    ∃ gs : List (ZMod p)[X], gs.prod = f ∧ gs.Nodup ∧ ∀ g ∈ gs, g.Monic ∧ Irreducible g := by
  set s := UniqueFactorizationMonoid.normalizedFactors f with hs
  have hf0 : f ≠ 0 := hf.ne_zero
  have hmem : ∀ g ∈ s, g.Monic ∧ Irreducible g := fun g hg => by
    have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
    refine ⟨?_, hi⟩
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor g hg]
    exact Polynomial.monic_normalize hi.ne_zero
  refine ⟨s.toList, ?_, ?_, fun g hg => hmem g (Multiset.mem_toList.mp hg)⟩
  · have hmon := monic_list_prod s.toList fun g hg => (hmem g (Multiset.mem_toList.mp hg)).1
    rw [Multiset.prod_toList] at hmon ⊢
    exact eq_of_monic_of_associated hmon hf (UniqueFactorizationMonoid.prod_normalizedFactors hf0)
  · rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf0).mp hsq

/-- **A squarefree prime.** An `F ∈ ℤ[X]` that is separable over `ℚ` is squarefree mod some
prime `p` (any prime past the denominators of a Bézout pair of `F` and `F′`). -/
theorem exists_prime_squarefree (F : ℤ[X])
    (hsep : (F.map (algebraMap ℤ ℚ)).Separable) :
    ∃ p, p.Prime ∧ Squarefree (F.map (Int.castRingHom (ZMod p))) := by
  obtain ⟨s, t, hst⟩ := hsep
  obtain ⟨b1, hb1, hs⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) s
  obtain ⟨b2, hb2, ht⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) t
  set s0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) s
  set t0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) t
  have hb1' : b1 ≠ 0 := nonZeroDivisors.ne_zero hb1
  have hb2' : b2 ≠ 0 := nonZeroDivisors.ne_zero hb2
  have hkey : C b2 * s0 * F + C b1 * t0 * derivative F = C (b1 * b2) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hs, ht,
      ← derivative_map]
    rw [Algebra.smul_def, Algebra.smul_def]
    simp only [eq_intCast, map_mul, ← C_eq_intCast]
    linear_combination (C ((b1 : ℚ)) * C ((b2 : ℚ))) * hst
  obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes ((b1 * b2).natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_⟩
  have he : ((b1 * b2 : ℤ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    intro hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hb1' hb2')) hd
    omega
  apply Polynomial.Separable.squarefree
  have hk := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hkey
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at hk
  refine ⟨C ((Int.castRingHom (ZMod p)) (b1 * b2))⁻¹ * (C ((Int.castRingHom (ZMod p)) b2) *
      s0.map (Int.castRingHom (ZMod p))),
    C ((Int.castRingHom (ZMod p)) (b1 * b2))⁻¹ * (C ((Int.castRingHom (ZMod p)) b1) *
      t0.map (Int.castRingHom (ZMod p))), ?_⟩
  have hinv : C ((Int.castRingHom (ZMod p)) (b1 * b2))⁻¹ * C ((Int.castRingHom (ZMod p)) (b1 * b2))
      = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (by simpa using he), C_1]
  linear_combination C ((Int.castRingHom (ZMod p)) (b1 * b2))⁻¹ * hk + hinv

/-- **`checkModFac`'s converse.** Monic integer polynomials whose reductions mod `p` are pairwise
distinct irreducibles with product `fz mod p` give a passing pattern (with some Rabin witnesses). -/
theorem checkModFac_of (p : ℕ) [Fact p.Prime] (fz : List ℤ) (ls : List ℤ[X])
    (hirr : ∀ l ∈ ls, l.Monic ∧ Irreducible (l.map (Int.castRingHom (ZMod p))))
    (hnd : (ls.map (Polynomial.map (Int.castRingHom (ZMod p)))).Nodup)
    (hprod : (ls.map (Polynomial.map (Int.castRingHom (ZMod p)))).prod =
      (toPolyZ fz).map (Int.castRingHom (ZMod p))) :
    ∃ rabin ds, checkModFac fz ⟨p, ls.map coeffList, rabin⟩ = some ds := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  set gs := (ls.map coeffList).map (polyZ p) with hgs
  have hgsP : gs.map CPolynomial.toPoly = ls.map (Polynomial.map (Int.castRingHom (ZMod p))) := by
    simp only [hgs, List.map_map]
    apply List.map_congr_left
    intro l _
    simp only [Function.comp_apply, toPoly_polyZ_coeffList]
  have hmemG : ∀ x ∈ gs, (CPolynomial.toPoly x).Monic ∧ Irreducible (CPolynomial.toPoly x) := by
    intro x hx
    simp only [hgs, List.map_map, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [Function.comp_apply, toPoly_polyZ_coeffList]
    exact ⟨(hirr l hl).1.map _, (hirr l hl).2⟩
  obtain ⟨rabin, hrab⟩ := exists_forall₂
    (R := fun (x : Poly (ZMod p)) w => rabinCheck p x x.natDegree w = true) gs
    fun x hx => exists_rabinCheck p x (hmemG x hx).1 (hmemG x hx).2
  rw [List.forall₂_iff_zip] at hrab
  refine ⟨rabin, gs.map (·.natDegree), ?_⟩
  unfold checkModFac
  simp only [hp, ↓reduceDIte]
  split
  · rfl
  rename_i hc
  exfalso
  apply hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨fun x hx => ?_, ?_⟩, ?_⟩, hrab.1⟩, fun y hy => hrab.2 hy⟩
  · rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.natDegree_toPoly]
    exact ⟨(hmemG x hx).1, (hmemG x hx).2.natDegree_pos⟩
  · apply CPolynomial.toPoly_injective
    rw [toPoly_list_prod, hgsP, hprod, toPoly_polyZ]
  · apply allDistinct_of_nodup
    apply List.Nodup.of_map CPolynomial.toPoly
    rw [hgsP]; exact hnd

end W1

end Risch.NumField
