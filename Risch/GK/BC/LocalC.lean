import Risch.GK.BC.B2Gen
import Risch.GK.BC.ResDivKSep
import Risch.GK.BC.LocalBC
/-!
# ADR 0065 C6a-3 (b): the local facts of base-changed places, algebraically (§26.2, §27.2 (b))

Class C's replacement for class P's smooth `place_complete_P` / `place_distinct_P`: no point model, any curve.

For a witnessed ℚ-place `P` (witness `w`, residue generator `r = z(w.resgen)`) and its base change `s = z(w.resgen ↦ K)`:
* `exists_res`: every element of `OC` is `g(r)` modulo `P` (the residue map `z ↦ σ(z)(0)` has values in
  `ℚ[t]/(μ_w)`, and `r ↦ t`);
* `exists_gen`: hence every element of `OC_K` (spanned by `bc B`, `hspK`) is `g(s)` modulo every prime over `P`, with
  `g ∈ K[X]` independent of the prime (the elements with this property form a `K`-subalgebra containing `x` and the
  basis);
* `mem_Q`: `μₖ(s)` lies in the named place `Q μₖ` (the residue generator's value is a root of `μₖ`);
  `exists_mem_Q'`: some `μₖ(s)` lies in any prime over `P` (`∏ μₖ(s) = μ_w(r)`, mapped, lies in `P`);
* `eq_of_gen`: two maximal ideals containing `μₖ(s)` (`μₖ` irreducible) in which every element is `g(s)` are equal.

Completeness (`place_complete_C`, C6a-3-S4) and distinctness (`place_distinct_C`, C6a-3-S5, by coprimality) follow.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

open Polynomial CompPoly Risch.GC Risch.AlgC
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)
open IsDedekindDomain

namespace Risch.GK.BC

section Alg

/-- Two maximal ideals of an `F`-algebra, both containing `μ(s)` for an irreducible `μ`, are equal if every element of
the first is `g(s)` modulo both (`F[s]/(μ(s))` is a field). -/
lemma eq_of_gen {F R : Type} [Field F] [CommRing R] [Algebra F R] {Q₁ Q₂ : Ideal R}
    (h1m : Q₁.IsMaximal) (h2m : Q₂.IsMaximal) (s : R) {μ : F[X]} (hμ : Irreducible μ)
    (h₁ : aeval s μ ∈ Q₁) (h₂ : aeval s μ ∈ Q₂)
    (hgen : ∀ z ∈ Q₁, ∃ g : F[X], z - aeval s g ∈ Q₁ ∧ z - aeval s g ∈ Q₂) : Q₁ = Q₂ := by
  refine h1m.eq_of_le h2m.ne_top fun z hz => ?_
  obtain ⟨g, hg₁, hg₂⟩ := hgen z hz
  have hgs : aeval s g ∈ Q₁ := by
    have := Q₁.sub_mem hz hg₁
    rwa [sub_sub_cancel] at this
  have hdvd : μ ∣ g := by
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hμ.coprime_iff_not_dvd).2 hnd
    have h3 := congrArg (aeval s) hab
    rw [map_add, map_mul, map_mul, map_one] at h3
    exact h1m.ne_top ((Ideal.eq_top_iff_one _).2
      (h3 ▸ Q₁.add_mem (Q₁.mul_mem_left _ h₁) (Q₁.mul_mem_left _ hgs)))
  obtain ⟨q, rfl⟩ := hdvd
  have h4 : aeval s (μ * q) ∈ Q₂ := by rw [map_mul]; exact Q₂.mul_mem_right _ h₂
  have := Q₂.add_mem hg₂ h4
  rwa [sub_add_cancel] at this

lemma exists_mem_of_list_prod {R : Type} [CommRing R] {Q : Ideal R} (hQ : Q.IsPrime) (l : List R)
    (h : l.prod ∈ Q) : ∃ a ∈ l, a ∈ Q := by
  induction l with
  | nil => exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h)) hQ.ne_top
  | cons a l ih =>
    rw [List.prod_cons] at h
    rcases hQ.mem_or_mem h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, hbQ⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hbQ⟩

end Alg

section Res

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- **The residue generator generates.** At a checked witness's place, every element of `OC` is a polynomial in the
residue generator `z(x.resgen)`, modulo the place. -/
lemma exists_res (hmax : Risch.GC.K.BasisFacts C B mc) {π : Poly K} {x : Risch.GC.K.PlaceWK K W}
    (hx : Risch.GC.K.checkPlaceK S C B π x = true) {Q : Ideal (Risch.GC.K.OC C)}
    (hQ : Risch.GC.K.PlaceIs C x Q) (z : Risch.GC.K.OC C) :
    ∃ g : K[X], z - eval₂ (algebraMap K (Risch.GC.K.OC C)) (Risch.GC.K.zOC hmax x.resgen) g ∈ Q := by
  have pc := Risch.GC.K.placeCheck_of hx
  have : Fact (Irreducible (CPolynomial.toPoly x.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  obtain ⟨ε, hε, hv⟩ := hQ
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε z))
  refine ⟨g, ?_⟩
  rw [Risch.GC.K.eq_placeW hmax pc hε hv, Risch.GC.K.mem_placeIdeal_iff, RingHom.map_sub, RingHom.map_sub,
    Polynomial.hom_eval₂, Polynomial.hom_eval₂ _ _ PowerSeries.constantCoeff]
  have hT : x.ys.length ≤ max (x.M + 1) (x.ys.length + 1) := by omega
  have hr := Risch.GC.K.resgen_value hε hmax hμm hT x.resgen pc.resgen.1.1 pc.resgen.2
  rw [show (PowerSeries.constantCoeff : PowerSeries (Risch.GC.K.Kμ x.μ) →+* _).comp
      ((Risch.GC.K.sigmaW hε).comp (algebraMap K (Risch.GC.K.OC C))) =
        algebraMap K (Risch.GC.K.Kμ x.μ) from ?_]
  · erw [hr]
    rw [← Polynomial.aeval_def, AdjoinRoot.aeval_eq, hg, sub_self]
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) (Risch.GC.K.OC C), Risch.GC.K.sigma_algebraMap]
    simp only [Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← Polynomial.C_eq_algebraMap, Polynomial.aeval_C, PowerSeries.algebraMap_apply,
      PowerSeries.constantCoeff_C]

end Res

section Main

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-- An element mapping (by `bcMap`) to one of `P` lies in every prime over `P`. -/
lemma mem_of_liesOver (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    {P : HeightOneSpectrum (Risch.GC.K.OC C)} {Q : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))} {e : ℕ}
    (hlo : LiesOver C φ (.inl Q) (.inl P) e) {b : Risch.GC.K.OC C} {b' : Risch.GC.K.OC (CM.mapC φ C)}
    (hb : (b' : FF (CM.mapC φ C)) = bcMap φ C (b : FF C)) (hP : b ∈ P.asIdeal) : b' ∈ Q.asIdeal := by
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := FF C)] at hP
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := FF (CM.mapC φ C))]
  have h2 := hlo.2 (b : FF C)
  change Q.valuation (FF (CM.mapC φ C)) _ = P.valuation (FF C) _ ^ e at h2
  have hne : e ≠ 0 := by have := hlo.1; omega
  change Q.valuation (FF (CM.mapC φ C)) (b' : FF (CM.mapC φ C)) < 1
  rw [hb, h2]
  exact pow_lt_one₀ zero_le hP hne

/-- Base change of `h(z_u)` is `h(z_{u ↦ K})` (any `f : ℚ →+* OC`: the instances of `algebraMap ℚ` differ). -/
lemma coe_aeval_bc (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    {B : OrderBasis K₀} {mc : MaxCert K₀} (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc)) (u : List (Poly K₀))
    (h : K₀[X]) :
    ((aeval (Risch.GC.K.zOC hmaxK (u.map ((CM.pm φ)))) (h.map φ) :
        Risch.GC.K.OC (CM.mapC φ C)) : FF (CM.mapC φ C)) =
      bcMap φ C ((eval₂ (algebraMap K₀ (Risch.GC.K.OC C)) (Risch.GC.K.zOC hmax u) h : Risch.GC.K.OC C) : FF C) := by
  have hs : algebraMap (Risch.GC.K.OC (CM.mapC φ C)) (FF (CM.mapC φ C))
      (Risch.GC.K.zOC hmaxK (u.map ((CM.pm φ)))) =
      bcMap φ C (algebraMap (Risch.GC.K.OC C) (FF C) (Risch.GC.K.zOC hmax u)) := (bcMap_vecL φ C B u).symm
  change algebraMap (Risch.GC.K.OC (CM.mapC φ C)) (FF (CM.mapC φ C)) (aeval _ _) =
    bcMap φ C (algebraMap (Risch.GC.K.OC C) (FF C) (eval₂ _ _ _))
  rw [aeval_def, eval₂_map, hom_eval₂, hom_eval₂, hom_eval₂, hs]
  congr 1
  refine RingHom.ext fun a => ?_
  have h1 := bcMap_const φ C a
  simp only [RingHom.coe_comp, Function.comp_apply] at h1 ⊢
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  convert h1.symm using 1
  · exact IsScalarTower.algebraMap_apply K K[X] (FF (CM.mapC φ C)) (φ a)
  · exact congrArg (bcMap φ C) (IsScalarTower.algebraMap_apply K₀ K₀[X] (FF C) a)

variable (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W) (C : Curve K₀) [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (CM.mapC φ C).toPolyK)] {B : OrderBasis K₀} {mc : MaxCert K₀}

/-- **K1.** A named place `Q ν` lies over `P` (index 1). -/
lemma liesOver_named (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (hspK : ((CM.mapB φ) B).span (CM.mapC φ C) =
      (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule)
    {π : (Poly K₀)} {w : Risch.GC.K.PlaceWK K₀ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {P : HeightOneSpectrum (Risch.GC.K.OC C)} (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    {ν πν : Poly K} (hν : ν.leadingCoeff = 1) (hνirr : Irreducible (CPolynomial.toPoly ν))
    (hdvd : CPolynomial.toPoly ν ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hπ : πν.leadingCoeff = 1) (hπirr : Irreducible (CPolynomial.toPoly πν))
    (hroot : nred ν (sevalQ ν 1 πν [(CM.pm φ) w.α]).head! = 0)
    (Qν : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)))
    (hQν : Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w ν πν) Qν.asIdeal) :
    LiesOver C φ (.inl Qν) (.inl P) 1 := by
  obtain ⟨Q₀, hQ₀, hlo⟩ := lb_exists_place_bc φ S₀ S C B mc hmaxK π w hw P hP ν πν hν hνirr hdvd hπ hπirr hroot
  have hwk := checkPlaceK_bcAt φ S₀ S C B π w hw ν πν hν hνirr hdvd hπ hπirr hroot
  have : Qν = Q₀ := HeightOneSpectrum.ext (Risch.G5.K.placeIs_eq_of_check_of hmaxK hspK hwk hQν hQ₀)
  rwa [this]

/-- **K2.** `ν(s)` lies in the named place `Q ν`. -/
lemma mem_named (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    {π : (Poly K₀)} {w : Risch.GC.K.PlaceWK K₀ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {ν πν : Poly K} (hν : ν.leadingCoeff = 1) (hνirr : Irreducible (CPolynomial.toPoly ν))
    (hdvd : CPolynomial.toPoly ν ∣ CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hπ : πν.leadingCoeff = 1) (hπirr : Irreducible (CPolynomial.toPoly πν))
    (hroot : nred ν (sevalQ ν 1 πν [(CM.pm φ) w.α]).head! = 0)
    (Qν : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C)))
    (hQν : Risch.GC.K.PlaceIs (CM.mapC φ C) ((PlaceWK.bcAt φ) S w ν πν) Qν.asIdeal) :
    aeval (Risch.GC.K.zOC hmaxK (w.resgen.map ((CM.pm φ)))) (CPolynomial.toPoly ν) ∈ Qν.asIdeal := by
  have hwk := checkPlaceK_bcAt φ S₀ S C B π w hw ν πν hν hνirr hdvd hπ hπirr hroot
  have h := (polyAt_mem_iff hmaxK hwk hQν ν).2 AdjoinRoot.mk_self
  rw [zOC_polyAtCoords] at h
  exact h

/-- **K3.** Some factor `μₖ(s)` lies in any prime over `P`. -/
lemma exists_mem_over (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    {π : (Poly K₀)} {w : Risch.GC.K.PlaceWK K₀ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {P : HeightOneSpectrum (Risch.GC.K.OC C)} (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly ((CM.pm φ) w.μ) = (μs.map CPolynomial.toPoly).prod)
    {Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))} {e : ℕ}
    (hlo : LiesOver C φ (.inl Q') (.inl P) e) :
    ∃ ν ∈ μs, aeval (Risch.GC.K.zOC hmaxK (w.resgen.map ((CM.pm φ)))) (CPolynomial.toPoly ν) ∈
      Q'.asIdeal := by
  have h := (polyAt_mem_iff (S := S₀) hmax hw hP w.μ).2 AdjoinRoot.mk_self
  rw [zOC_polyAtCoords] at h
  have hE := mem_of_liesOver φ C hlo (b := _) (b' := aeval (Risch.GC.K.zOC hmaxK (w.resgen.map ((CM.pm φ))))
    ((CPolynomial.toPoly w.μ).map φ)) (coe_aeval_bc φ C hmax hmaxK w.resgen _) h
  rw [← ebc_toPoly_mapP, hprod, map_list_prod, List.map_map] at hE
  obtain ⟨a, ha, haQ⟩ := exists_mem_of_list_prod Q'.isPrime _ hE
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 ha
  exact ⟨ν, hν, haQ⟩

/-- **K4.** Every element of `OC_K` is `g(s)` modulo every prime over `P`, for one `g ∈ K[X]`. -/
lemma exists_gen (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (hspK : ((CM.mapB φ) B).span (CM.mapC φ C) =
      (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule)
    {π : (Poly K₀)} {w : Risch.GC.K.PlaceWK K₀ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {P : HeightOneSpectrum (Risch.GC.K.OC C)} (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (z : Risch.GC.K.OC (CM.mapC φ C)) :
    ∃ g : K[X], ∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))) (e : ℕ),
      LiesOver C φ (.inl Q') (.inl P) e →
        z - aeval (Risch.GC.K.zOC hmaxK (w.resgen.map ((CM.pm φ)))) g ∈ Q'.asIdeal := by
  set s := Risch.GC.K.zOC hmaxK (w.resgen.map ((CM.pm φ)))
  let T : Subalgebra K (Risch.GC.K.OC (CM.mapC φ C)) :=
    { carrier := {z | ∃ g : K[X], ∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ C))) (e : ℕ),
        LiesOver C φ (.inl Q') (.inl P) e → z - aeval s g ∈ Q'.asIdeal}
      mul_mem' := by
        rintro a b ⟨ga, ha⟩ ⟨gb, hb⟩
        refine ⟨ga * gb, fun Q' e hlo => ?_⟩
        have : a * b - aeval s (ga * gb) = (a - aeval s ga) * b + aeval s ga * (b - aeval s gb) := by
          rw [map_mul]; ring
        rw [this]
        exact Q'.asIdeal.add_mem (Q'.asIdeal.mul_mem_right _ (ha Q' e hlo))
          (Q'.asIdeal.mul_mem_left _ (hb Q' e hlo))
      add_mem' := by
        rintro a b ⟨ga, ha⟩ ⟨gb, hb⟩
        refine ⟨ga + gb, fun Q' e hlo => ?_⟩
        have : a + b - aeval s (ga + gb) = (a - aeval s ga) + (b - aeval s gb) := by
          rw [map_add]; ring
        rw [this]
        exact Q'.asIdeal.add_mem (ha Q' e hlo) (hb Q' e hlo)
      algebraMap_mem' := fun c => ⟨Polynomial.C c, fun Q' e hlo => by
        rw [aeval_C, sub_self]; exact Q'.asIdeal.zero_mem⟩ }
  have hlift : ∀ (b : Risch.GC.K.OC C) (b' : Risch.GC.K.OC (CM.mapC φ C)),
      (b' : FF (CM.mapC φ C)) = bcMap φ C (b : FF C) → b' ∈ T := by
    intro b b' hb
    obtain ⟨h, hh⟩ := exists_res (S := S₀) hmax hw hP b
    refine ⟨h.map φ, fun Q' e hlo => mem_of_liesOver φ C hlo ?_ hh⟩
    rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, hb, map_sub]
    congr 1
    exact coe_aeval_bc φ C hmax hmaxK w.resgen h
  have hX : algebraMap K[X] (Risch.GC.K.OC (CM.mapC φ C)) X ∈ T :=
    hlift (algebraMap K₀[X] (Risch.GC.K.OC C) X) _ (by
      change algebraMap K[X] (FF (CM.mapC φ C)) X = bcMap φ C (algebraMap K₀[X] (FF C) X)
      rw [bcMap_iota, Polynomial.map_X])
  have hCc : ∀ c : K, algebraMap K[X] (Risch.GC.K.OC (CM.mapC φ C)) (Polynomial.C c) ∈ T := fun c => by
    rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    exact T.algebraMap_mem c
  have hpoly : ∀ p : K[X], algebraMap K[X] (Risch.GC.K.OC (CM.mapC φ C)) p ∈ T := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => exact hCc a
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | monomial n a _ =>
      rw [map_mul, map_pow]
      exact T.mul_mem (hCc a) (T.pow_mem hX _)
  have hbv : ∀ i : Fin (CM.mapC φ C).n, ∃ β : Risch.GC.K.OC (CM.mapC φ C),
      (β : FF (CM.mapC φ C)) = Risch.GC.K.bv ((CM.mapB φ) B) (CM.mapC φ C) i ∧ β ∈ T := by
    intro i
    have hiK : IsIntegral K[X] (Risch.GC.K.bv ((CM.mapB φ) B) (CM.mapC φ C) i) :=
      IsIntegral.of_mem_of_fg (Risch.GC.K.ord hmaxK) (Risch.GC.K.ord_fg hmaxK) _
        (Submodule.subset_span ⟨i, rfl⟩)
    have hiQ : IsIntegral K₀[X] (Risch.GC.K.bv B C (i : Fin C.n)) :=
      IsIntegral.of_mem_of_fg (Risch.GC.K.ord hmax) (Risch.GC.K.ord_fg hmax) _
        (Submodule.subset_span ⟨(i : Fin C.n), rfl⟩)
    refine ⟨⟨_, hiK⟩, rfl, hlift ⟨_, hiQ⟩ _ ?_⟩
    exact (bcMap_bE φ C B i).symm
  choose β hβ hβT using hbv
  obtain ⟨u, -, hu⟩ := Risch.GC.K.exists_coords_of hmaxK hspK z.1 z.2
  have hz : z = ∑ i : Fin (CM.mapC φ C).n,
      algebraMap K[X] (Risch.GC.K.OC (CM.mapC φ C)) (CPolynomial.toPoly (lget u i)) * β i := by
    apply Subtype.ext
    rw [← hu, Risch.GC.K.vecL]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, hβ i]
  have hzT : z ∈ T := hz ▸ T.sum_mem fun i _ => T.mul_mem (hpoly _) (hβT i)
  exact hzT

/-- **C6a-3-S4. Completeness, algebraically** (any curve, smooth or not): `OC_K` and `OC` are both spanned by `B`,
so `OC_K/P·OC_K ≅ κ(P) ⊗_ℚ K ≅ ∏ₖ K[t]/(μₖ)`. -/
theorem place_complete_C (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W)
    (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (B : OrderBasis K₀) (mc : MaxCert K₀) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hsp : B.span C = (integralClosure (Polynomial K₀) (FF C)).toSubmodule)
    (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (hspK : ((CM.mapB φ) B).span (CM.mapC φ C) =
      (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule) :
    CompleteBC φ S₀ S C B := by
  intro π w hw P hP μs hprod πj hμk hμkirr hπj hπjirr hroot Q hQ Q' e hlo
  obtain ⟨ν, hν, hνQ'⟩ := exists_mem_over φ S₀ C hmax hmaxK hw hP μs hprod hlo
  have hdvd : CPolynomial.toPoly ν ∣ CPolynomial.toPoly ((CM.pm φ) w.μ) :=
    hprod ▸ List.dvd_prod (List.mem_map_of_mem hν)
  have hloν := liesOver_named φ S₀ S C hmaxK hspK hw hP (hμk ν hν) (hμkirr ν hν) hdvd (hπj ν hν)
    (hπjirr ν hν) (hroot ν hν) (Q ν) (hQ ν hν)
  have hνQ := mem_named φ S₀ S C hmaxK hw (hμk ν hν) (hμkirr ν hν) hdvd (hπj ν hν)
    (hπjirr ν hν) (hroot ν hν) (Q ν) (hQ ν hν)
  refine ⟨ν, hν, HeightOneSpectrum.ext ?_⟩
  refine (eq_of_gen (Q ν).isMaximal Q'.isMaximal _ (hμkirr ν hν) hνQ hνQ' fun z _ => ?_).symm
  obtain ⟨g, hg⟩ := exists_gen φ S₀ C hmax hmaxK hspK hw hP z
  exact ⟨g, hg _ _ hloν, hg _ _ hlo⟩

/-- **C6a-3-S5. Distinctness, algebraically.** -/
theorem place_distinct_C (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W)
    (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (B : OrderBasis K₀) (mc : MaxCert K₀) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hsp : B.span C = (integralClosure (Polynomial K₀) (FF C)).toSubmodule)
    (hmaxK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (hspK : ((CM.mapB φ) B).span (CM.mapC φ C) =
      (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule) :
    DistinctBC φ S₀ S C B := by
  intro π w hw P hP μs hprod hcop πj hμk hμkirr hπj hπjirr hroot Q hQ μk μk' hm hm' hne hQQ
  have hdvdOf : ∀ ν ∈ μs, CPolynomial.toPoly ν ∣ CPolynomial.toPoly ((CM.pm φ) w.μ) := fun ν hν =>
    hprod ▸ List.dvd_prod (List.mem_map_of_mem hν)
  have h1 := mem_named φ S₀ S C hmaxK hw (hμk μk hm) (hμkirr μk hm) (hdvdOf μk hm) (hπj μk hm)
    (hπjirr μk hm) (hroot μk hm) (Q μk) (hQ μk hm)
  have h2 := mem_named φ S₀ S C hmaxK hw (hμk μk' hm') (hμkirr μk' hm') (hdvdOf μk' hm') (hπj μk' hm')
    (hπjirr μk' hm') (hroot μk' hm') (Q μk') (hQ μk' hm')
  rw [← hQQ] at h2
  obtain ⟨a, b, hab⟩ := hcop μk hm μk' hm' hne
  have h3 := congrArg (aeval (Risch.GC.K.zOC hmaxK (w.resgen.map ((CM.pm φ))))) hab
  rw [map_add, map_mul, map_mul, map_one] at h3
  exact (Q μk).isMaximal.ne_top ((Ideal.eq_top_iff_one _).2
    (h3 ▸ (Q μk).asIdeal.add_mem ((Q μk).asIdeal.mul_mem_left _ h1) ((Q μk).asIdeal.mul_mem_left _ h2)))

end Main

end Risch.GK.BC
