import Risch.AlgC.F2.Lift

/-!
# ADR 0056 stage F2d: Theorem 8.17 (GCL p. 381) and Trager's step (F2-S3)

For a monic squarefree `b` with a squarefree norm `N`: the monic irreducible factors `F` of `b`
(`normalizedFactors`) have irreducible, pairwise distinct norms whose product is `N`, so they match
`factorQ N` one to one (unique factorization); and `gcd(b, q)` is exactly the factor with norm `q`
(`trager_step`). Shifting back by the automorphism `z ↦ z + sα` gives F2-S3.
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial UniqueFactorizationMonoid

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

lemma squarefree_mulEquiv {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) {x : M} (h : Squarefree x) :
    Squarefree (e x) := by
  intro y hy
  have : e.symm y * e.symm y ∣ x := by
    obtain ⟨c, hc⟩ := hy
    exact ⟨e.symm c, by rw [← map_mul, ← map_mul, ← hc, MulEquiv.symm_apply_apply]⟩
  have hu := h _ this
  simpa using hu.map e

/-- A Mathlib polynomial as a CompPoly one. -/
noncomputable def ofP (g : (NF P)[X]) : Poly (NF P) := CPolynomial.ringEquiv.symm g

lemma tp_ofP (g : (NF P)[X]) : tp (ofP g) = g := by
  rw [ofP, ← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]

/-- The norm of a Mathlib polynomial. -/
noncomputable def nm (g : (NF P)[X]) : ℚ[X] := tp (normQ (ofP g))

lemma nm_tp (b : Poly (NF P)) : nm (tp b) = tp (normQ b) := by
  rw [nm]; congr 2; exact CPolynomial.toPoly_injective (tp_ofP _)

lemma nm_mul (g h : (NF P)[X]) : nm (g * h) = nm g * nm h := by
  rw [nm, nm, nm, ← toPoly_normQ_mul]; congr 2
  exact CPolynomial.toPoly_injective (by rw [tp_ofP, CPolynomial.toPoly_mul, tp_ofP, tp_ofP])

lemma nm_one : nm (1 : (NF P)[X]) = 1 := by
  apply map_injective_ι (P := P)
  rw [nm, normQ_map_eq_prod, tp_ofP, Polynomial.map_one]
  simp

lemma nm_multiset_prod (m : Multiset (NF P)[X]) : nm m.prod = (m.map nm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [nm_one]
  | cons a m ih => rw [Multiset.prod_cons, nm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

lemma nm_map (p : ℚ[X]) : nm (p.map (algebraMap ℚ (NF P))) = p ^ P.d := by
  obtain ⟨q, rfl⟩ := CPolynomial.ringEquiv.surjective p
  rw [CPolynomial.ringEquiv_apply, ← toPoly_liftQ, nm_tp, toPoly_normQ_liftQ]

lemma dvd_nm (g : (NF P)[X]) (hg : g.Monic) : g ∣ (nm g).map (algebraMap ℚ (NF P)) := by
  have := dvd_normQ (ofP g) (by rwa [tp_ofP])
  rwa [tp_ofP, toPoly_liftQ] at this

lemma monic_nm (g : (NF P)[X]) (hg : g.Monic) : (nm g).Monic := monic_normQ _ (by rwa [tp_ofP])

lemma irreducible_nm (g : (NF P)[X]) (hg : g.Monic) (hi : Irreducible g) (hs : Squarefree (nm g)) :
    Irreducible (nm g) := irreducible_normQ _ (by rwa [tp_ofP]) (by rwa [tp_ofP]) hs

set_option maxHeartbeats 1000000 in
/-- **Theorem 8.17 (GCL p. 381).** For a monic squarefree `b` with a squarefree norm, the lifted
gcds with the norm's factors are exactly the monic irreducible factors of `b`. -/
theorem trager_step (b : Poly (NF P)) (hb : (tp b).Monic) (hsq : Squarefree (tp b))
    (hN : Squarefree (tp (normQ b))) :
    let L := (factorQ (normQ b)).map fun pe => tp (monicNF (CPolynomial.normXgcd b (liftQ pe.1)).1)
    (L : Multiset (NF P)[X]) = normalizedFactors (tp b) := by
  intro L
  classical
  set F := normalizedFactors (tp b) with hF
  have hb0 : tp b ≠ 0 := hb.ne_zero
  have hFnodup : F.Nodup := (squarefree_iff_nodup_normalizedFactors hb0).1 hsq
  have hFirr : ∀ f ∈ F, Irreducible f := fun f hf => irreducible_of_normalized_factor f hf
  have hFmon : ∀ f ∈ F, f.Monic := fun f hf => by
    rw [← normalize_normalized_factor f hf]
    exact Polynomial.monic_normalize (hFirr f hf).ne_zero
  have hFprod : F.prod = tp b :=
    eq_of_monic_of_associated (by simpa using Polynomial.monic_multiset_prod_of_monic F id hFmon) hb
      (prod_normalizedFactors hb0)
  have hNeq : tp (normQ b) = (F.map nm).prod := by rw [← nm_tp, ← hFprod, nm_multiset_prod]
  have hnmirr : ∀ f ∈ F, Irreducible (nm f) := fun f hf =>
    irreducible_nm f (hFmon f hf) (hFirr f hf)
      (hN.squarefree_of_dvd (by rw [hNeq]; exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hf)))
  have hnmmon : ∀ f ∈ F, (nm f).Monic := fun f hf => monic_nm f (hFmon f hf)
  have hmapnodup : (F.map nm).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    by_contra hc
    push_neg at hc
    have h2 : Multiset.replicate 2 x ≤ F.map nm := Multiset.le_count_iff_replicate_le.1 hc
    have hdvd : x * x ∣ tp (normQ b) := by
      rw [hNeq]
      have := Multiset.prod_dvd_prod_of_le h2
      rwa [Multiset.prod_replicate, sq] at this
    obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 (Multiset.count_pos.1 (by omega : 0 < Multiset.count x (F.map nm)))
    exact (hnmirr f hf).not_isUnit (hN _ hdvd)
  have hinj := Multiset.inj_on_of_nodup_map hmapnodup
  -- the norm's factorization
  have hNmon : (tp (normQ b)).Monic := monic_normQ b hb
  have hN0 : normQ b ≠ 0 := fun h => hNmon.ne_zero (by rw [h, CPolynomial.toPoly_zero])
  obtain ⟨hexp, hnd, hfac⟩ := factorQ_spec (normQ b) hN0
  have hlc : (normQ b).leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hNmon
  have htpexp : tp (normQ b) = ((factorQ (normQ b)).map fun pe => tp pe.1 ^ pe.2).prod := by
    conv_lhs => rw [← hexp]
    rw [expandF, hlc, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul,
      ← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun pe _ => ?_
    simp only [Function.comp_apply, map_pow, CPolynomial.ringEquiv_apply]
  have he1 : ∀ pe ∈ factorQ (normQ b), pe.2 = 1 := by
    intro pe hpe
    obtain ⟨-, hirr, he⟩ := hfac pe hpe
    by_contra hne
    have h2 : tp pe.1 * tp pe.1 ∣ tp (normQ b) := by
      rw [htpexp]
      refine dvd_trans ?_ (List.dvd_prod (List.mem_map_of_mem hpe))
      rw [← sq]; exact pow_dvd_pow _ (by omega)
    exact hirr.not_isUnit (hN _ h2)
  set Q := (factorQ (normQ b)).map fun pe => tp pe.1 with hQ
  have hNQ : tp (normQ b) = Q.prod := by
    rw [htpexp, hQ]; congr 1
    exact List.map_congr_left fun pe hpe => by rw [he1 pe hpe, pow_one]
  have hQF : (Q : Multiset ℚ[X]) = F.map nm := by
    have hrel := factors_unique (f := (Q : Multiset ℚ[X])) (g := F.map nm)
      (fun x hx => by
        obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx); exact (hfac pe hpe).2.1)
      (fun x hx => by obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 hx; exact hnmirr f hf)
      (by rw [Multiset.prod_coe, ← hNQ, hNeq]; exact Associated.refl _)
    refine Multiset.rel_eq.1 (hrel.mono fun x hx y hy hxy => ?_)
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 hy
    refine eq_of_monic_of_associated ?_ (hnmmon f hf) hxy
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hfac pe hpe).1
  -- the gcd with each factor of the norm is the factor of `b` with that norm
  have hgcd : ∀ pe ∈ factorQ (normQ b), ∃ f ∈ F, nm f = tp pe.1 ∧
      tp (monicNF (CPolynomial.normXgcd b (liftQ pe.1)).1) = f := by
    intro pe hpe
    have hmemQ : tp pe.1 ∈ F.map nm := by
      rw [← hQF]; exact Multiset.mem_coe.2 (List.mem_map_of_mem hpe)
    obtain ⟨f, hf, hnm⟩ := Multiset.mem_map.1 hmemQ
    refine ⟨f, hf, hnm, ?_⟩
    obtain ⟨-, hqirr, -⟩ := hfac pe hpe
    set G := EuclideanDomain.gcd (tp b) (tp (liftQ (P := P) pe.1)) with hG
    have hfb : f ∣ tp b := hFprod ▸ Multiset.dvd_prod hf
    have hfq : f ∣ tp (liftQ (P := P) pe.1) := by rw [toPoly_liftQ, ← hnm]; exact dvd_nm f (hFmon f hf)
    have hfG : f ∣ G := EuclideanDomain.dvd_gcd hfb hfq
    have hG0 : G ≠ 0 := fun h => hb0 (EuclideanDomain.gcd_eq_zero_iff.1 h).1
    have hGsq : Squarefree G := hsq.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
    obtain ⟨H, hH⟩ := hfG
    have hHu : IsUnit H := by
      by_contra hHu
      have hH0 : H ≠ 0 := fun h => hG0 (by rw [hH, h, mul_zero])
      obtain ⟨r, hr, hrH⟩ := WfDvdMonoid.exists_irreducible_factor hHu hH0
      have hHG : H ∣ G := ⟨f, by rw [hH, mul_comm]⟩
      have hrb : r ∣ tp b := hrH.trans (hHG.trans (EuclideanDomain.gcd_dvd_left _ _))
      have hrq : r ∣ tp (liftQ (P := P) pe.1) := hrH.trans (hHG.trans (EuclideanDomain.gcd_dvd_right _ _))
      obtain ⟨f'', hf''F, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hb0 hr hrb
      have hf''q : f'' ∣ (tp pe.1).map (algebraMap ℚ (NF P)) := by
        rw [← toPoly_liftQ]; exact hassoc.symm.dvd.trans hrq
      have hnmdvd : nm f'' ∣ tp pe.1 ^ P.d := by
        obtain ⟨k, hk⟩ := hf''q
        rw [← nm_map, hk, nm_mul]; exact dvd_mul_right _ _
      have h1 : nm f'' ∣ tp pe.1 :=
        (UniqueFactorizationMonoid.irreducible_iff_prime.1 (hnmirr f'' hf''F)).dvd_of_dvd_pow hnmdvd
      have h2 : nm f'' = nm f := by
        rw [hnm]
        refine eq_of_monic_of_associated (hnmmon f'' hf''F) ?_ ((hnmirr f'' hf''F).associated_of_dvd hqirr h1)
        rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hfac pe hpe).1
      have h3 : f'' = f := hinj f'' hf''F f hf h2
      subst h3
      have hfH : f'' ∣ H := hassoc.symm.dvd.trans hrH
      have : f'' * f'' ∣ G := by rw [hH]; exact mul_dvd_mul_left _ hfH
      exact (hFirr f'' hf''F).not_isUnit (hGsq _ this)
    have hGf : Associated G f := by rw [hH]; exact associated_mul_unit_left f H hHu
    have hnorm : normalize G = f :=
      eq_of_monic_of_associated (Polynomial.monic_normalize hG0) (hFmon f hf) ((normalize_associated G).trans hGf)
    have hx : tp (CPolynomial.normXgcd b (liftQ pe.1)).1 = f := by
      rw [CPolynomial.normXgcd_fst_toPoly, ← hG, hnorm]
    rw [monicNF, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.leadingCoeff_toPoly, hx,
      (hFmon f hf).leadingCoeff, inv_one, Polynomial.C_1, one_mul]
  -- `L` is `F`
  have hLF : ∀ x ∈ L, x ∈ F := fun x hx => by
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hx
    obtain ⟨f, hf, -, he⟩ := hgcd pe hpe
    rw [he]; exact hf
  have hLnm : L.map nm = Q := by
    rw [List.map_map, hQ]
    exact List.map_congr_left fun pe hpe => by
      obtain ⟨f, hf, hnm, he⟩ := hgcd pe hpe
      simp only [Function.comp_apply]; rw [he, hnm]
  have hQnodup : Q.Nodup := by
    have : Q = ((factorQ (normQ b)).map Prod.fst).map tp := by rw [hQ, List.map_map]; rfl
    rw [this]
    exact hnd.map CPolynomial.toPoly_injective
  have hLnodup : L.Nodup := List.Nodup.of_map nm (hLnm ▸ hQnodup)
  have hle : (L : Multiset (NF P)[X]) ≤ F :=
    (Multiset.le_iff_subset (Multiset.coe_nodup.2 hLnodup)).2 fun x hx => hLF x (Multiset.mem_coe.1 hx)
  refine Multiset.eq_of_le_of_card_le hle ?_
  have hc1 : (F.map nm).card = (Q : Multiset ℚ[X]).card := by rw [hQF]
  rw [Multiset.card_map] at hc1
  rw [hc1, Multiset.coe_card, Multiset.coe_card, ← hLnm, List.length_map]

end Risch.AlgC.F2
