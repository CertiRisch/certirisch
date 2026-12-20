import Risch.GC.C6c.SemDefs

/-!
# ADR 0065 C6c-6: S8 `deg_wdiv_eq_degWK` (the run's `degWK` is `Divisor.deg`)

Statement verbatim from the signed-off draft v2 (§28.19).

Each listed witness names exactly one place (`fibre_place`), distinct listed witnesses name distinct places
(`placeIs_inj` in a fibre, `placeIs_disjoint` across fibres with distinct `π`), unlisted finite places carry `0`
(`wdivFun_inl_zero`) and every infinite place is listed (`inf_listed_of`). A listed place's residue field is
`K[t]/(μ)` (`exists_resEquiv`), so its degree is `deg μ`. The degree sum over the support is then the sum over the
listed witnesses, which is `degWK` (`degE_eq_sumK`, `sum_zip_fin`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 IsDedekindDomain

section Degree

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W]

/-- A checked place's residue degree is `deg μ` (its residue field is `K[t]/(μ)`). -/
lemma finrank_res_of_placeIs {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : Risch.GC.K.BasisFacts C B mc) {π : Poly K}
    {w : Risch.GC.K.PlaceWK K W} (h : Risch.GC.K.checkPlaceK S C B π w = true)
    {v : HeightOneSpectrum (Risch.GC.K.OC C)} (hv : Risch.GC.K.PlaceIs C w v.asIdeal) :
    Module.finrank K (Risch.GC.K.OC C ⧸ v.asIdeal) = w.μ.natDegree := by
  obtain ⟨e, -, -⟩ := M4.P2.exists_resEquiv hmax h hv
  have pc : Risch.GC.K.PlaceCheck S C B π w := Risch.GC.K.placeCheck_of h
  rw [e.toLinearEquiv.finrank_eq, CPolynomial.natDegree_toPoly]
  have := (AdjoinRoot.powerBasis (S.sound _ _ pc.μIrr).ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim] at this
  convert this

/-- **C6c-6-S8 `deg_wdiv_eq_degWK`** (generic `K`). On a support with `SuppFacts` and checked multiplicities, the run's
`degWK` is the degree (`C5c.Divisor.deg`) of the witnessed divisor: each listed place has degree `deg μ_w`, and
distinct listed places name distinct places. -/
theorem deg_wdiv_eq_degWK (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    C5c.Divisor.deg C D = degWK s m := by
  classical
  have hfibk : ∀ k : Fin s.fins.length, Risch.GC.K.checkFibreK S C B s.fins[k] = true :=
    fun k => hs.fibs _ (List.getElem_mem _)
  -- the place of each listed finite witness
  have hPf : ∀ x : G5.K.LPlaceK s, ∃ v : HeightOneSpectrum (Risch.GC.K.OC C),
      ∀ v' : HeightOneSpectrum (Risch.GC.K.OC C),
        Risch.GC.K.PlaceIs C s.fins[x.1].places[x.2] v'.asIdeal ↔ v' = v := fun x => by
    obtain ⟨v, -, -, -, huniq, -, -⟩ := Risch.GC.K.fibre_place B mc hs.fin s.fins[x.1] (hfibk x.1) x.2
    exact ⟨v, huniq⟩
  choose pf hpf using hPf
  -- the place of each witness at infinity
  have hX : CPolynomial.toPoly s.inf.π = Polynomial.X := by rw [hs.piInf, Risch.GC.pXK, CPolynomial.X_toPoly]
  have hPi : ∀ i : Fin s.inf.places.length, ∃ v : Risch.GC.K.InfPlace C,
      ∀ v' : HeightOneSpectrum (Risch.GC.K.OC C.atInf),
        Risch.GC.K.PlaceIs C.atInf s.inf.places[i] v'.asIdeal ↔ v' = v.1 := fun i => by
    obtain ⟨v, -, -, -, huniq, -, hmem⟩ := Risch.GC.K.fibre_place Bs mcs hs.inf s.inf hs.fibInf i
    rw [hX] at hmem
    exact ⟨⟨v, hmem⟩, huniq⟩
  choose pi hpi using hPi
  set T : Finset (Risch.GC.K.Place C) := (Finset.univ.image fun x => (Sum.inl (pf x) : Risch.GC.K.Place C)) ∪
    (Finset.univ.image fun i => (Sum.inr (pi i) : Risch.GC.K.Place C)) with hT
  have hsupp : D.support ⊆ T := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP
    rcases P with v | w
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ?_)
      by_contra hno
      push Not at hno
      apply hP
      rw [hD]
      refine Risch.GC.K.wdivFun_inl_zero C v fun fw hfw w hw hpl => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
      exact hno ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ (Finset.mem_univ _) (congrArg Sum.inl ((hpf ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ v).1 hpl).symm)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ?_)
      obtain ⟨i, hi, hpl⟩ := Risch.GC.K.inf_listed_of C hs w
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, congrArg Sum.inr (Subtype.ext ((hpi ⟨i, hi⟩ w.1).1 hpl).symm)⟩
  have hinjf : Set.InjOn (fun x => (Sum.inl (pf x) : Risch.GC.K.Place C))
      ((Finset.univ : Finset (G5.K.LPlaceK s)) : Set (G5.K.LPlaceK s)) := by
    rintro ⟨k, i⟩ - ⟨k', i'⟩ - hxy
    have hv : pf ⟨k, i⟩ = pf ⟨k', i'⟩ := Sum.inl_injective hxy
    have h1 := (hpf ⟨k, i⟩ (pf ⟨k, i⟩)).2 rfl
    have h2 := (hpf ⟨k', i'⟩ (pf ⟨k, i⟩)).2 hv
    by_cases hk : k = k'
    · subst hk
      by_cases hi : i = i'
      · subst hi; rfl
      · exact (Risch.GC.K.placeIs_inj hs.fin s.fins[k] (hfibk k) hi h1 h2).elim
    · have hne : s.fins[k].π ≠ s.fins[k'].π := by
        have := hs.dist k k' k.2 k'.2 (fun e => hk (Fin.ext e))
        simpa [List.getElem?_eq_getElem k.2, List.getElem?_eq_getElem k'.2] using this
      have := (pf ⟨k, i⟩).isPrime
      exact (Risch.GC.K.placeIs_disjoint (hfibk k) (hfibk k') hne (List.getElem_mem _) (List.getElem_mem _)
        h1 h2).elim
  have hinji : Set.InjOn (fun i => (Sum.inr (pi i) : Risch.GC.K.Place C))
      ((Finset.univ : Finset (Fin s.inf.places.length)) : Set (Fin s.inf.places.length)) := by
    rintro i - i' - hii
    have hv : pi i = pi i' := Sum.inr_injective hii
    by_contra hne
    have h1 := (hpi i (pi i).1).2 rfl
    have h2 := (hpi i' (pi i).1).2 (by rw [hv])
    exact Risch.GC.K.placeIs_inj hs.inf s.inf hs.fibInf hne h1 h2
  have hdisj : Disjoint (Finset.univ.image fun x => (Sum.inl (pf x) : Risch.GC.K.Place C))
      (Finset.univ.image fun i => (Sum.inr (pi i) : Risch.GC.K.Place C)) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 h2
    exact Sum.inr_ne_inl h
  rw [C5c.Divisor.deg, Finsupp.sum_of_support_subset D hsupp _ (fun _ _ => by rw [zero_mul]), hT,
    Finset.sum_union hdisj, Finset.sum_image hinjf, Finset.sum_image hinji, degWK, G5.K.degE_eq_sumK s m hm]
  obtain ⟨-, -, hl3⟩ := Risch.GC.K.checkMults_spec hm
  rw [G5.sum_zip_fin _ s.inf.places m.inf hl3]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hpl := (hpf x (pf x)).2 rfl
    have hw := Risch.GC.K.wdivFun_inl_of C hs hm x.1 x.1.2 x.2 x.2.2 (pf x) hpl
    rw [hD, hw, C5c.placeDeg]
    congr 2
    exact finrank_res_of_placeIs hs.fin ((Risch.GC.K.checkFibre_spec (hfibk x.1)).1 _ (List.getElem_mem _)) hpl
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hpl := (hpi i (pi i).1).2 rfl
    have hw := Risch.GC.K.wdivFun_inr_of C hs hm i i.2 (pi i) hpl
    rw [hD, hw, C5c.placeDeg, List.getD_eq_getElem _ _ (by rw [hl3]; exact i.2)]
    congr 2
    exact finrank_res_of_placeIs hs.inf ((Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.getElem_mem _)) hpl

end Degree

end Risch.GC.C6c
