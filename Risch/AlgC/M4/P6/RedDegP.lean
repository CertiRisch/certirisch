import Risch.AlgC.M4.P6.RedDivInfP
import Risch.AlgC.M4.P2.Norm
import Risch.AlgC.M3.RedDeg3

/-!
# ADR 0062 P6 (C, the reduction): the degree of the reduced divisor

`degK3_redDivσP`: `deg D̄ = Σ D(v)·#(points over v)` (any `D`; no injectivity is needed, since each point contributes
one unit). At a witnessed place the count is `deg μ_w`:
- finite places: `[κ(v) : K]` points (`ncard_overPlσP`), and `κ(v) ≅ K[t]/(μ_w)` (`exists_resEquiv`);
- places at infinity: through the link at infinity, the points over `w` are those over `w` as a finite place of
  `C.atInf`, all with `t = 0` (`ncard_ptsP_inf`).

So `deg D̄ = degWK s m` for `D = wdiv s m` (`redDivσP_deg`), milestone 3's `redDiv_deg_of3` with these counts.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M3 (PtK3 degK3)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section Count

variable {T : Type} [Field T] [IsAlgClosed T] (τ : K →+* T)

/-- **The points over a witnessed finite place**: `deg μ_w` of them. -/
theorem ncard_ptsP_fin (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    {B : OrderBasis K} {mc : MaxCert K} (hmax : BasisFacts C B mc) {π : Poly K} {w : PlaceWK K W}
    (h : checkPlaceK S C B π w = true) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal) :
    {P : PtK3 T | OverPlσP τ C (.inl v) P}.ncard = w.μ.natDegree := by
  have hset : {P : PtK3 T | OverPlσP τ C (.inl v) P} = Sum.inl '' {q : T × T | OverPlσP τ C (.inl v) (.inl q)} := by
    ext P
    rcases P with q | u
    · simp
    · simp only [Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      exact fun h => h
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, (ncard_overPlσP C τ v hsm).1]
  obtain ⟨e, -, -⟩ := Risch.AlgC.M4.P2.exists_resEquiv hmax h hv
  have pc := placeCheck_of (S := S) (C := C) (B := B) (π := π) (w := w) h
  rw [e.toLinearEquiv.finrank_eq, CPolynomial.natDegree_toPoly]
  have := (AdjoinRoot.powerBasis (S.sound _ _ pc.μIrr).ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim] at this
  exact this

/-- A point over a place at infinity, read on `C.atInf`, has `t = 0`. -/
lemma fst_eq_zero_of_inf (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 1 ≤ C.n) (w : InfPlace C)
    (ξ η : T) (hP : OverPlσP τ C.atInf (.inl w.1) (.inl (ξ, η))) : ξ = 0 := by
  have hlt : Place.val C.atInf (.inl w.1) (algebraMap (RatFunc K) (FF C.atInf)
      (algebraMap K[X] (RatFunc K) Polynomial.X)) < 1 := by
    rw [RatFunc.algebraMap_X, ← xF, Risch.G5.K.xF_atInf_eqK C]
    exact (w.1.valuation_lt_one_iff_mem _).2 w.2
  have := hP.2 _ _ (inRK_vecX C.atInf hn _) hlt
  rwa [evKσ_vecX τ C.atInf.n hn, eval₂_X] at this

/-- **The points over a witnessed place at infinity**: `deg μ_w` of them. -/
theorem ncard_ptsP_inf (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    {Bi : OrderBasis K} {mci : MaxCert K} (hmax : BasisFacts C.atInf Bi mci) {π : Poly K} {w' : PlaceWK K W}
    (h : checkPlaceK S C.atInf Bi π w' = true) (w : InfPlace C) (hv : PlaceIs C.atInf w' w.1.asIdeal) :
    {P : PtK3 T | OverPlσP τ C (.inr w) P}.ncard = w'.μ.natDegree := by
  have hn : 1 ≤ C.n := by have := hC.1; omega
  set U := {u : T | OverPlσP τ C (.inr w) (.inr u)}
  have h1 : {P : PtK3 T | OverPlσP τ C (.inr w) P} = Sum.inr '' U := by
    ext P
    rcases P with q | u
    · simp only [Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      exact fun h => h
    · simp [U]
  have h2 : {P : PtK3 T | OverPlσP τ C.atInf (.inl w.1) P} = Sum.inl '' ((fun u => ((0 : T), u)) '' U) := by
    ext P
    rcases P with ⟨ξ, η⟩ | u
    · simp only [Set.mem_setOf_eq, Set.mem_image, Sum.inl.injEq, U]
      constructor
      · intro hP
        obtain rfl := fst_eq_zero_of_inf τ C hn w ξ η hP
        exact ⟨(0, η), ⟨η, (overPlσP_inf_iff_P τ C hC hsq w η).2 hP, rfl⟩, rfl⟩
      · rintro ⟨q, ⟨u, hu, rfl⟩, hq⟩
        rw [← hq]
        exact (overPlσP_inf_iff_P τ C hC hsq w u).1 hu
    · simp only [Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      exact fun h => h
  have hU := ncard_ptsP_fin τ C.atInf (smoothProjP_atInf C hC hsq hsm) hmax h w.1 hv
  rw [h2, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2)] at hU
  rw [h1, Set.ncard_image_of_injective _ Sum.inr_injective, hU]

end Count

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}

local notation "𝕂" => PadicAlgCl R.p

lemma degK3_ptsRedσP (C : Curve K) [Fact (Irreducible C.toPolyK)] (v : Place C) :
    degK3 (ptsRedσP σ₀ C v) = ({P | OverPlσP (embσ σ₀) C v P}.ncard : ℤ) := by
  unfold ptsRedσP
  split_ifs with h
  · rw [degK3, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    rw [Set.ncard_eq_toFinset_card _ h]; simp
  · rw [Set.Infinite.ncard h]; rfl

/-- **`deg D̄ = Σ D(v)·#(points over v)`.** -/
lemma degK3_redDivσP (C : Curve K) [Fact (Irreducible C.toPolyK)] (D : Divisor C) :
    degK3 (redDivσP σ₀ C D) = D.sum fun v m => m * ({P | OverPlσP (embσ σ₀) C v P}.ncard : ℤ) := by
  rw [redDivσP, Finsupp.sum, degK3, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, ← degK3, degK3_ptsRedσP]

/-- **The degree of the reduced divisor is the support's degree** (`redDiv_deg_of3` on P). -/
theorem redDivσP_deg (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) (m : Mults)
    (hs : SuppFacts S C B mc Bi mci s) (hm : checkMults s m = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :
    degK3 (redDivσP σ₀ C D) = Risch.AlgC.M2.degWK s m := by
  classical
  have hB_basis := hs.fin
  have hBi_basis := hs.inf
  have hfib := hs.fibs
  have hfi := hs.fibInf
  have hπ := hs.piInf
  have hdist := hs.dist
  have hmax := hB_basis
  obtain ⟨-, -, hl3⟩ := checkMults_spec hm
  have hnamed : ∀ x : LPlaceK s, ∃ v : HeightOneSpectrum (OC C),
      PlaceIs C (s.fins[x.1].places[x.2]) v.asIdeal ∧
        ∀ v' : HeightOneSpectrum (OC C), PlaceIs C (s.fins[x.1].places[x.2]) v'.asIdeal → v' = v := by
    intro x
    obtain ⟨v, -, -, -, huniq, -, -⟩ := fibre_place B mc hmax s.fins[x.1] (hfib _ (List.getElem_mem _)) x.2
    exact ⟨v, (huniq v).2 rfl, fun v' h => (huniq v').1 h⟩
  choose nm hnm huniq using hnamed
  have hinj : ∀ x y : LPlaceK s, nm x = nm y → x = y := by
    rintro ⟨k, i⟩ ⟨k', i'⟩ hxy
    by_cases hk : k = k'
    · subst hk
      by_contra hne
      have hii : i ≠ i' := fun h => hne (by rw [h])
      exact placeIs_inj hmax s.fins[k] (hfib _ (List.getElem_mem _)) hii (hnm ⟨k, i⟩) (hxy ▸ hnm ⟨k, i'⟩)
    · exfalso
      have hne : s.fins[k].π ≠ s.fins[k'].π := by
        have := hdist k k' k.2 k'.2 (fun h => hk (Fin.ext h))
        simpa [List.getElem?_eq_getElem k.2, List.getElem?_eq_getElem k'.2] using this
      have := (nm ⟨k, i⟩).isPrime
      exact placeIs_disjoint (hfib _ (List.getElem_mem _)) (hfib _ (List.getElem_mem _)) hne
        (List.getElem_mem _) (List.getElem_mem _) (hnm ⟨k, i⟩) (hxy ▸ hnm ⟨k', i'⟩)
  have hnamedI : ∀ j : Fin s.inf.places.length, ∃ w : InfPlace C,
      PlaceIs C.atInf (s.inf.places.get j) w.1.asIdeal ∧
        ∀ w' : InfPlace C, PlaceIs C.atInf (s.inf.places.get j) w'.1.asIdeal → w' = w := by
    intro j
    obtain ⟨w, -, -, -, huq, -⟩ := val_bridge_inf_of C Bi mci hBi_basis s.inf hπ hfi j
    exact ⟨w, (huq w).2 rfl, fun w' h => (huq w').1 h⟩
  choose nmI hnmI huniqI using hnamedI
  have hinjI : ∀ j k, nmI j = nmI k → j = k := by
    intro j k hjk
    by_contra hne
    exact placeIs_inj hBi_basis s.inf hfi hne (hnmI j) (hjk ▸ hnmI k)
  set V : Finset (Place C) := (Finset.univ.image fun x => (Sum.inl (nm x) : Place C)) ∪
    (Finset.univ.image fun j => (Sum.inr (nmI j) : Place C))
  have hsupp : D.support ⊆ V := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv
    rcases v with v | w
    · by_contra hnot
      apply hv
      rw [hD]
      refine wdivFun_inl_zero C v fun fw hfw w hw hPl => hnot ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
      have := huniq ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ v hPl
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨⟨k, hk⟩, ⟨i, hi⟩⟩, Finset.mem_univ _, by rw [this]⟩)
    · obtain ⟨k, hk, hPk⟩ := inf_listed_of C hs w
      have := huniqI ⟨k, hk⟩ w hPk
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨k, hk⟩, Finset.mem_univ _, by rw [this]⟩)
  rw [degK3_redDivσP R C, Finsupp.sum, Finset.sum_subset hsupp (fun v _ hv => by
    rw [Finsupp.notMem_support_iff.1 hv, zero_mul])]
  rw [Finset.sum_union (by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 h2
    exact Sum.inr_ne_inl h),
    Finset.sum_image (fun x _ y _ h => hinj x y (Sum.inl_injective h)),
    Finset.sum_image (fun x _ y _ h => hinjI x y (Sum.inr_injective h))]
  have hfin : ∀ x : LPlaceK s, D (Sum.inl (nm x)) *
      ({P | OverPlσP (embσ σ₀) C (Sum.inl (nm x)) P}.ncard : ℤ) =
        multAtK s m x * ((s.fins[x.1].places[x.2]).μ.natDegree : ℤ) := by
    intro x
    rw [ncard_ptsP_fin (embσ σ₀) C hsm hmax
      ((checkFibre_spec (hfib _ (List.getElem_mem _))).1 _ (List.getElem_mem _)) (nm x) (hnm x),
      hD, wdivFun_inl_of C hs hm x.1 x.1.2 x.2 x.2.2 (nm x) (hnm x)]
    rfl
  rw [Finset.sum_congr rfl fun x _ => hfin x, Risch.AlgC.M2.degWK, ← degE_eq_sumK s m hm]
  congr 1
  rw [Risch.AlgC.M3.sum_zip_map s.inf.places m.inf hl3 (fun w => (w.μ.natDegree : ℤ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hPj : PlaceIs C.atInf s.inf.places[(j : ℕ)] (nmI j).1.asIdeal := hnmI j
  rw [hD, wdivFun_inr_of C hs hm j j.2 (nmI j) hPj,
    ncard_ptsP_inf (embσ σ₀) C hC hsq hsm hBi_basis
      ((checkFibre_spec hfi).1 _ (List.getElem_mem _)) (nmI j) hPj]
  rfl

end Risch.AlgC.M4.P6
