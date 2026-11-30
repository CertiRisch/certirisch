import Risch.AlgC.F2.Trager

/-!
# ADR 0056 stage F2d: Trager's step is a complete factorization (F2-S3)

`factorSqfNF a` shifts `a` to `b = a(z − sα)` with a squarefree norm (F2-S2b), whose factors are the
lifted gcds (`trager_step`), and shifts each back by the automorphism `z ↦ z + sα`
(`shiftEquiv`), which preserves products, irreducibility, monicity and distinctness.
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial UniqueFactorizationMonoid

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-- `p(z) ↦ p(z + c)`, a multiplicative equivalence. -/
noncomputable def shiftEquiv {K : Type*} [CommRing K] (c : K) : K[X] ≃* K[X] where
  toFun p := p.comp (X + C c)
  invFun p := p.comp (X - C c)
  left_inv p := by simp [Polynomial.comp_assoc]
  right_inv p := by simp [Polynomial.comp_assoc]
  map_mul' p q := Polynomial.mul_comp p q _

lemma shiftEquiv_apply {K : Type*} [CommRing K] (c : K) (p : K[X]) : shiftEquiv c p = p.comp (X + C c) := rfl

lemma shiftEquiv_symm_apply {K : Type*} [CommRing K] (c : K) (p : K[X]) :
    (shiftEquiv c).symm p = p.comp (X - C c) := rfl

/-- The monic irreducible factors of a monic squarefree polynomial. -/
lemma nf_facts {K : Type*} [Field K] [DecidableEq K] {p : K[X]} (hp : p.Monic) (hsq : Squarefree p) :
    (normalizedFactors p).prod = p ∧ (normalizedFactors p).Nodup ∧
      ∀ f ∈ normalizedFactors p, f.Monic ∧ Irreducible f := by
  have hp0 := hp.ne_zero
  have hmon : ∀ f ∈ normalizedFactors p, f.Monic := fun f hf => by
    rw [← normalize_normalized_factor f hf]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor f hf).ne_zero
  refine ⟨eq_of_monic_of_associated (by simpa using Polynomial.monic_multiset_prod_of_monic _ id hmon) hp
    (prod_normalizedFactors hp0), (squarefree_iff_nodup_normalizedFactors hp0).1 hsq,
    fun f hf => ⟨hmon f hf, irreducible_of_normalized_factor f hf⟩⟩

lemma toPoly_shiftNF_neg (s : ℚ) (g : Poly (NF P)) :
    tp (shiftNF (-s) g) = shiftEquiv (NF.ofRat s * NF.gen) (tp g) := by
  rw [toPoly_shiftNF, shiftEquiv_apply, ofRat_eq_algebraMap, ofRat_eq_algebraMap, map_neg, neg_mul,
    Polynomial.C_neg, sub_neg_eq_add]

/-- **F2-S3 (Trager's step is a complete factorization; GCL Theorems 8.16–8.17, pp. 380–381).** -/
theorem factorSqfNF_spec (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a))
    (hd : 1 ≤ a.natDegree) :
    (factorSqfNF a).prod = a ∧ (factorSqfNF a).Nodup ∧
      ∀ q ∈ factorSqfNF a, q.leadingCoeff = 1 ∧ Irreducible (tp q) := by
  classical
  have hmon : (tp a).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact ha
  by_cases h1 : a.natDegree ≤ 1
  · have hdeg : (tp a).degree = 1 := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, ← CPolynomial.natDegree_toPoly]
      exact_mod_cast le_antisymm h1 hd
    rw [factorSqfNF, if_pos h1]
    exact ⟨List.prod_singleton, List.nodup_singleton _, fun q hq => by
      rw [List.mem_singleton.1 hq]; exact ⟨ha, Polynomial.irreducible_of_degree_eq_one hdeg⟩⟩
  set s := findShift a (shiftBound a) with hs
  set b := shiftNF (s : ℚ) a with hb
  set c : NF P := NF.ofRat (s : ℚ) * NF.gen with hc
  have htb : tp b = (shiftEquiv c).symm (tp a) := by rw [hb, toPoly_shiftNF, shiftEquiv_symm_apply]
  have hbmon : (tp b).Monic := by rw [htb, shiftEquiv_symm_apply]; exact hmon.comp_X_sub_C _
  have hbsq : Squarefree (tp b) := by rw [htb]; exact squarefree_mulEquiv _ hsq
  have hNb : Squarefree (tp (normQ b)) := (sqfreeQ_iff _).1 (findShift_spec a ha hsq)
  have hT := trager_step b hbmon hbsq hNb
  simp only at hT
  obtain ⟨hFprod, hFnodup, hFfac⟩ := nf_facts hbmon hbsq
  have hback : ∀ p, shiftEquiv c ((shiftEquiv c).symm p) = p := fun p => MulEquiv.apply_symm_apply _ p
  rw [factorSqfNF, if_neg h1]
  simp only [← hs, ← hb]
  split_ifs with h2
  · -- the norm has one irreducible factor: `b`, hence `a`, is irreducible
    have hcard : (normalizedFactors (tp b)).card ≤ 1 := by
      rw [← hT, Multiset.coe_card, List.length_map]; exact h2
    have hne : normalizedFactors (tp b) ≠ 0 := by
      intro h0
      rw [h0, Multiset.prod_zero] at hFprod
      have : (tp b).natDegree = 0 := by rw [← hFprod, Polynomial.natDegree_one]
      rw [htb, shiftEquiv_symm_apply, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one,
        ← CPolynomial.natDegree_toPoly] at this
      omega
    obtain ⟨f, hf⟩ : ∃ f, normalizedFactors (tp b) = {f} := by
      rcases Multiset.card_eq_one.1 (le_antisymm hcard (Multiset.card_pos.2 hne)) with ⟨f, hf⟩
      exact ⟨f, hf⟩
    have hbirr : Irreducible (tp b) := by
      rw [← hFprod, hf, Multiset.prod_singleton]; exact (hFfac f (by rw [hf]; exact Multiset.mem_singleton_self f)).2
    have hairr : Irreducible (tp a) := by
      rw [← hback (tp a), ← htb]; exact (MulEquiv.irreducible_iff _).2 hbirr
    exact ⟨List.prod_singleton, List.nodup_singleton _, fun q hq => by
      rw [List.mem_singleton.1 hq]; exact ⟨ha, hairr⟩⟩
  · set L := (factorQ (normQ b)).map fun pe => tp (monicNF (CPolynomial.normXgcd b (liftQ pe.1)).1) with hL
    set R := (factorQ (normQ b)).map fun pe => shiftNF (-(s : ℚ)) (monicNF (CPolynomial.normXgcd b (liftQ pe.1)).1)
      with hR
    have hRL : R.map tp = L.map (shiftEquiv c) := by
      rw [hR, hL, List.map_map, List.map_map]
      exact List.map_congr_left fun pe _ => by simp only [Function.comp_apply, toPoly_shiftNF_neg, hc]
    have hLnodup : L.Nodup := by rw [← Multiset.coe_nodup, hT]; exact hFnodup
    have hLmem : ∀ x ∈ L, x ∈ normalizedFactors (tp b) := fun x hx => by rw [← hT]; exact Multiset.mem_coe.2 hx
    refine ⟨?_, ?_, ?_⟩
    · apply CPolynomial.toPoly_injective
      rw [← CPolynomial.ringEquiv_apply, map_list_prod]
      have : R.map CPolynomial.ringEquiv = R.map tp := List.map_congr_left fun q _ => CPolynomial.ringEquiv_apply q
      rw [this, hRL, ← map_list_prod, ← Multiset.prod_coe, hT, hFprod, htb, hback]
    · exact List.Nodup.of_map tp (hRL ▸ hLnodup.map (shiftEquiv c).injective)
    · intro q hq
      have hq' : tp q ∈ L.map (shiftEquiv c) := hRL ▸ List.mem_map_of_mem hq
      obtain ⟨f, hf, hfq⟩ := List.mem_map.1 hq'
      obtain ⟨hfm, hfi⟩ := hFfac f (hLmem f hf)
      refine ⟨?_, ?_⟩
      · rw [CPolynomial.leadingCoeff_toPoly, ← hfq, shiftEquiv_apply]; exact hfm.comp_X_add_C _
      · rw [← hfq]; exact (MulEquiv.irreducible_iff _).2 hfi

end Risch.AlgC.F2
