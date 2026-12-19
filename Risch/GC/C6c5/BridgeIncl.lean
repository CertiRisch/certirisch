import Risch.GC.C6c5.BridgeOver

/-!
# ADR 0065 C6c-5, S8′ chain P3: the inclusion (a), through `C₀`

Internal, unsigned. For `P′ = inl v′` over `P = inl v` (affine chart), and places `Q̄` of `redCurveK (R′∘ι) C`,
`Q′` of `redCurveK R′ (mapC ι C)` over the same place `Q` of `C₀`: `redIdealK′ P′ ≤ Q′` gives `redIdealK P ≤ Q̄`
(`redIdealK_le_of_liesOver`); the same in the chart at infinity for infinite places (`redIdealInfK_le_of_liesOver`).
A generator `latKK c` (`c` integral, `latQK c ∈ P`) gives the `K′`-generator `latKK′ (ι ∘ c)` (`latQK′ (ι∘c) =
ιF (latQK c) ∈ P′`); both are images of the same element of `C₀` (`latKK_eq_map` at both primes,
`rcL_coordsOf_map`), so the valuation conditions move membership from `Q′` to `Q̄`.

Departure from the design check: P3 is stated as this containment (`r′ ≥ 1 ⇒ redIdealK P ≤ Q̄`), not as
`r′_{P′}(Q′) ≤ r_P(Q̄)`; the core needs only `r_P(Q̄) = 0 ⇒ r′_{P′}(Q′) = 0` (`redPlace_eq_zero_of_liesOver`,
`redPlace_inf_eq_zero_of_liesOver`), which follows with `redIdealK P ≠ ⊥`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c5

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.AlgC.M2 (LiesOverK RelMapK divBCK)
open Risch.GC.C6 (RedData rcL)
open Risch.GC.C6c.Ord (RelMap0)
open Risch.GC.C6c.Srch (comapF comapF_realizes)
open Risch.GC.C5c (Kbar)
open Risch.GC.C5c.OverK (redCurveK redDivK redPlaceK redIdealK redIdealInfK latQK latKK latQKi latKKi IntK)

local notation "tp" => CPolynomial.toPoly

/-! ## Generic: a `RelMap0` map keeps integrality -/

section Gen

variable {F F' : Type} [Field F] [DecidableEq F] [Field F'] [DecidableEq F'] {ι : F →+* F'}
  {D : Curve F} {D' : Curve F'} [Fact (Irreducible D.toPolyK)] [Fact (Irreducible D'.toPolyK)] {ιF : FF D →+* FF D'}

lemma relMap_mem_OC (h : RelMap0 ι D D' ιF) (a : Risch.GC.K.OC D) : ιF (a : FF D) ∈ Risch.GC.K.OC D' := by
  have e : (algebraMap F'[X] (FF D')).comp (Polynomial.mapRingHom ι) = ιF.comp (algebraMap F[X] (FF D)) :=
    RingHom.ext fun q => (Risch.GC.C6c3b.relMap_algPoly h q).symm
  exact (mem_integralClosure_iff _ _).2
    (IsIntegral.map_of_comp_eq (Polynomial.mapRingHom ι) ιF e ((mem_integralClosure_iff _ _).1 a.2))

end Gen

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']

/-! ## The `K′`-generator of a `K`-generator -/

section Lat

variable (ι : K →+* K') {C : Curve K} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]

lemma latQK_map {ιF : FF C →+* FF (CM.mapC ι C)} (hF : RelMapK ι C (CM.mapC ι C) ιF) (B : OrderBasis K)
    (c : Fin C.n → K[X]) :
    latQK (CM.mapC ι C) (CM.mapB ι B) (fun i => (c i).map ι) = ιF (latQK C B c) := by
  have hF0 : RelMap0 ι C (CM.mapC ι C) ιF := hF
  simp only [latQK, map_sum, map_mul, Risch.GC.C6c3b.relMap_algPoly hF0,
    Risch.GC.C6c3b.relMap_elemR hF0 (rfl : (CM.mapC ι C).n = C.n)]
  rfl

lemma hnInf (C : Curve K) : (CM.mapC ι C).atInf.n = C.atInf.n := rfl

lemma latQKi_map {ιF : FF C →+* FF (CM.mapC ι C)} (hF : RelMapK ι C (CM.mapC ι C) ιF) (Bi : OrderBasis K)
    (c : Fin C.atInf.n → K[X]) :
    latQKi (CM.mapC ι C) (CM.mapB ι Bi) (fun i => (c (Fin.cast (hnInf ι C) i)).map ι) =
      Risch.GC.C6c3b.ιInf C (CM.mapC ι C) ιF (latQKi C Bi c) := by
  have hF0 : RelMap0 ι C (CM.mapC ι C) ιF := hF
  have hi := Risch.GC.C6c3b.relMap_atInf hF0 (CM.infExp_map ι C)
  simp only [latQKi, map_sum, map_mul, Risch.GC.C6c3b.relMap_algPoly hi,
    Risch.GC.C6c3b.relMap_elemR hi (hnInf ι C)]
  rfl

variable (R : Risch.GC.K.DegOnePrime K') [Fact R.p.Prime]

lemma rPoly_map {σ : K' →+* ℚ_[R.p]} (hR : R.Realizes σ) (f : K[X]) :
    Risch.GC.C6.rPoly (RedData.ofPrime R hR) (f.map ι) =
      Risch.GC.C6.rPoly (RedData.ofPrime (comapF ι R) (comapF_realizes ι R σ hR)) f := by
  ext k
  refine (Risch.GC.C6.coeff_rPoly _ _ k).trans (Eq.trans ?_ (Risch.GC.C6.coeff_rPoly _ _ k).symm)
  rw [Polynomial.coeff_map]
  rfl

lemma rc_map {σ : K' →+* ℚ_[R.p]} (hR : R.Realizes σ) (f : K[X]) :
    Risch.GC.C6.rc (RedData.ofPrime R hR) ((CPolynomial.ringEquiv (R := K')).symm (f.map ι)) =
      Risch.GC.C6.rc (RedData.ofPrime (comapF ι R) (comapF_realizes ι R σ hR)) ((CPolynomial.ringEquiv (R := K)).symm f) := by
  unfold Risch.GC.C6.rc
  rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply, rPoly_map ι R hR]
  rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
  rfl

lemma rcL_coordsOf_map {σ : K' →+* ℚ_[R.p]} (hR : R.Realizes σ) {n n' : ℕ} (hn : n' = n) (c : Fin n → K[X]) :
    rcL (RedData.ofPrime R hR) (Risch.GC.C6c3b.coordsOf fun i : Fin n' => (c (Fin.cast hn i)).map ι) =
      rcL (RedData.ofPrime (comapF ι R) (comapF_realizes ι R σ hR)) (Risch.GC.C6c3b.coordsOf c) := by
  subst hn
  simp only [rcL, Risch.GC.C6c3b.coordsOf, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => rc_map ι R hR (c (Fin.cast rfl i)))

lemma intK_map {n : ℕ} {c : Fin n → K[X]} (hc : IntK (comapF ι R) c) : IntK R fun i => (c i).map ι :=
  fun i k => by rw [Polynomial.coeff_map]; exact hc i k

end Lat

/-! ## (a) in the affine chart -/

section InclFin

variable (ι : K →+* K') (R : Risch.GC.K.DegOnePrime K') [Fact R.p.Prime] {σ : K' →+* ℚ_[R.p]} (hR : R.Realizes σ)
  (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
  [Fact (Irreducible (CM.mapC ι C).toPolyK)] [Algebra.IsSeparable (RatFunc K') (FF (CM.mapC ι C))]
  {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
  [Fact (Irreducible (redCurveK (comapF ι R) C).toPolyK)]
  [Algebra.IsSeparable (RatFunc (Kbar (comapF ι R).p)) (FF (redCurveK (comapF ι R) C))]
  [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
  [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]

include hR in
/-- **P3 (a), affine chart.** -/
theorem redIdealK_le_of_liesOver {B : OrderBasis K} {B0 : OrderBasis (ZMod R.p)} {mc0 : MaxCert (ZMod R.p)}
    (hmax0 : Risch.GC.K.BasisFacts C0 B0 mc0) (hC0 : Risch.GC.C6.redCK (comapF ι R) C = some C0)
    (hB0 : Risch.GC.C6.redBK (comapF ι R) B = some B0)
    (ιF0 : FF C0 →+* FF (redCurveK (comapF ι R) C))
    (hι0 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK (comapF ι R) C) ιF0)
    (ιF1 : FF C0 →+* FF (redCurveK R (CM.mapC ι C)))
    (hι1 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF1)
    (Q : HeightOneSpectrum (Risch.GC.K.OC C0)) (Qb : HeightOneSpectrum (Risch.GC.K.OC (redCurveK (comapF ι R) C)))
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R (CM.mapC ι C))))
    (hvb : ∀ z, Risch.GC.K.Place.val _ (.inl Qb) (ιF0 z) = Risch.GC.K.Place.val C0 (.inl Q) z)
    (hv' : ∀ z, Risch.GC.K.Place.val _ (.inl Q') (ιF1 z) = Risch.GC.K.Place.val C0 (.inl Q) z)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (v' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC ι C))) (e : ℕ)
    (hP : LiesOverK ι C (CM.mapC ι C) (.inl v') (.inl v) e)
    (hle : redIdealK R (CM.mapC ι C) (CM.mapB ι B) (.inl v') ≤ Q'.asIdeal) :
    redIdealK (comapF ι R) C B (.inl v) ≤ Qb.asIdeal := by
  obtain ⟨he, ιF, hF, hv⟩ := hP
  have hR0 := comapF_realizes ι R σ hR
  have hC0' : Risch.GC.C6.redCK R (CM.mapC ι C) = some C0 := by rw [← redCK_comapF]; exact hC0
  have hB0' : Risch.GC.C6.redBK R (CM.mapB ι B) = some B0 := by rw [← redBK_comapF]; exact hB0
  rw [redIdealK, Ideal.span_le]
  rintro y ⟨c, hcI, hval, hy⟩
  set c' : Fin (CM.mapC ι C).n → K'[X] := fun i => (c (Fin.cast rfl i)).map ι with hc'
  have hval' : Risch.GC.K.Place.val _ (.inl v') (latQK (CM.mapC ι C) (CM.mapB ι B) c') < 1 := by
    rw [show latQK (CM.mapC ι C) (CM.mapB ι B) c' = ιF (latQK C B c) from latQK_map ι hF B c, hv]
    exact pow_lt_one₀ zero_le' hval (by omega)
  have himg1 := Risch.GC.C6c3b.latKK_eq_map R hR hmax0 hC0' hB0' ιF1 hι1 c'
  haveI : Fact (Irreducible (show Curve (ZMod (comapF ι R).p) from C0).toPolyK) := ‹Fact (Irreducible C0.toPolyK)›
  haveI : Algebra.IsSeparable (RatFunc (ZMod (comapF ι R).p)) (FF (show Curve (ZMod (comapF ι R).p) from C0)) :=
    ‹Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)›
  have himg0 := Risch.GC.C6c3b.latKK_eq_map (comapF ι R) hR0 hmax0 hC0 hB0 ιF0 hι0 c
  have hz : (Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) (Risch.GC.C6c3b.coordsOf c')) : FF C0) =
      Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime (comapF ι R) hR0) (Risch.GC.C6c3b.coordsOf c)) :=
    congrArg (fun L => (Risch.GC.K.zOC hmax0 L : FF C0)) (rcL_coordsOf_map ι R hR rfl c)
  set u : Risch.GC.K.OC (redCurveK R (CM.mapC ι C)) :=
    ⟨ιF1 (Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) (Risch.GC.C6c3b.coordsOf c'))), relMap_mem_OC hι1 _⟩
  have hu : u ∈ redIdealK R (CM.mapC ι C) (CM.mapB ι B) (.inl v') :=
    Ideal.subset_span ⟨c', intK_map ι R hcI, hval', himg1⟩
  have hlt1 : Risch.GC.K.Place.val _ (.inl Q')
      (ιF1 (Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) (Risch.GC.C6c3b.coordsOf c')))) < 1 :=
    (Q'.valuation_lt_one_iff_mem u).2 (hle hu)
  rw [hv', hz] at hlt1
  refine (Qb.valuation_lt_one_iff_mem (K := FF (redCurveK (comapF ι R) C)) y).1 ?_
  change Risch.GC.K.Place.val _ (.inl Qb) (algebraMap _ (FF (redCurveK (comapF ι R) C)) y) < 1
  rw [show algebraMap _ (FF (redCurveK (comapF ι R) C)) y = ιF0 _ from hy.trans himg0.symm]
  exact (hvb _).trans_lt hlt1

include hR in
/-- **P3, the zero form (affine chart).** `r_P(Q̄) = 0` (with `redIdealK P ≠ ⊥`) gives `r′_{P′}(Q′) = 0`. -/
theorem redPlace_eq_zero_of_liesOver {B Bi : OrderBasis K} {B0 : OrderBasis (ZMod R.p)} {mc0 : MaxCert (ZMod R.p)}
    (hmax0 : Risch.GC.K.BasisFacts C0 B0 mc0) (hC0 : Risch.GC.C6.redCK (comapF ι R) C = some C0)
    (hB0 : Risch.GC.C6.redBK (comapF ι R) B = some B0)
    (ιF0 : FF C0 →+* FF (redCurveK (comapF ι R) C))
    (hι0 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK (comapF ι R) C) ιF0)
    (ιF1 : FF C0 →+* FF (redCurveK R (CM.mapC ι C)))
    (hι1 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF1)
    (Q : HeightOneSpectrum (Risch.GC.K.OC C0)) (Qb : HeightOneSpectrum (Risch.GC.K.OC (redCurveK (comapF ι R) C)))
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R (CM.mapC ι C))))
    (hvb : ∀ z, Risch.GC.K.Place.val _ (.inl Qb) (ιF0 z) = Risch.GC.K.Place.val C0 (.inl Q) z)
    (hv' : ∀ z, Risch.GC.K.Place.val _ (.inl Q') (ιF1 z) = Risch.GC.K.Place.val C0 (.inl Q) z)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (v' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC ι C))) (e : ℕ)
    (hP : LiesOverK ι C (CM.mapC ι C) (.inl v') (.inl v) e)
    (hne : redIdealK (comapF ι R) C B (.inl v) ≠ ⊥)
    (h0 : redPlaceK (comapF ι R) C B Bi (.inl v) (.inl Qb) = 0) :
    redPlaceK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (.inl v') (.inl Q') = 0 := by
  classical
  rw [Risch.GC.C5c.OverK.redPlace_inl_inl] at h0 ⊢
  by_contra hne'
  have hmem : Q'.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors
      (redIdealK R (CM.mapC ι C) (CM.mapB ι B) (.inl v')) := by
    refine Multiset.one_le_count_iff_mem.1 ?_
    have : Multiset.count Q'.asIdeal (UniqueFactorizationMonoid.normalizedFactors
      (redIdealK R (CM.mapC ι C) (CM.mapB ι B) (.inl v'))) ≠ 0 := fun h => hne' (by rw [h]; rfl)
    omega
  have hle := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
  have hle0 := redIdealK_le_of_liesOver ι R hR C hmax0 hC0 hB0 ιF0 hι0 ιF1 hι1 Q Qb Q' hvb hv' v v' e hP hle
  have h1 := Risch.GC.C6c3b.one_le_count_of_le Qb hle0 hne
  have : Multiset.count Qb.asIdeal (UniqueFactorizationMonoid.normalizedFactors
      (redIdealK (comapF ι R) C B (.inl v))) = 0 := by exact_mod_cast h0
  omega

include hR in
/-- **P3 (a), chart at infinity.** -/
theorem redIdealInfK_le_of_liesOver {Bi : OrderBasis K} {Bi0 : OrderBasis (ZMod R.p)} {mci0 : MaxCert (ZMod R.p)}
    (hmax0 : Risch.GC.K.BasisFacts C0.atInf Bi0 mci0) (hC0 : Risch.GC.C6.redCK (comapF ι R) C = some C0)
    (hBi0 : Risch.GC.C6.redBK (comapF ι R) Bi = some Bi0) (hE : C0.infExp = C.infExp)
    (ιF0 : FF C0 →+* FF (redCurveK (comapF ι R) C))
    (hι0 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK (comapF ι R) C) ιF0)
    (ιF1 : FF C0 →+* FF (redCurveK R (CM.mapC ι C)))
    (hι1 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF1)
    (Q : Risch.GC.K.InfPlace C0) (Qb : Risch.GC.K.InfPlace (redCurveK (comapF ι R) C))
    (Q' : Risch.GC.K.InfPlace (redCurveK R (CM.mapC ι C)))
    (hvb : ∀ z, Risch.GC.K.Place.val _ (.inr Qb) (ιF0 z) = Risch.GC.K.Place.val C0 (.inr Q) z)
    (hv' : ∀ z, Risch.GC.K.Place.val _ (.inr Q') (ιF1 z) = Risch.GC.K.Place.val C0 (.inr Q) z)
    (w : Risch.GC.K.InfPlace C) (w' : Risch.GC.K.InfPlace (CM.mapC ι C)) (e : ℕ)
    (hP : LiesOverK ι C (CM.mapC ι C) (.inr w') (.inr w) e)
    (hle : redIdealInfK R (CM.mapC ι C) (CM.mapB ι Bi) (.inr w') ≤ Q'.1.asIdeal) :
    redIdealInfK (comapF ι R) C Bi (.inr w) ≤ Qb.1.asIdeal := by
  obtain ⟨he, ιF, hF, hv⟩ := hP
  have hR0 := comapF_realizes ι R σ hR
  have hC0' : Risch.GC.C6.redCK R (CM.mapC ι C) = some C0 := by rw [← redCK_comapF]; exact hC0
  have hBi0' : Risch.GC.C6.redBK R (CM.mapB ι Bi) = some Bi0 := by rw [← redBK_comapF]; exact hBi0
  have hE' : C0.infExp = (CM.mapC ι C).infExp := hE.trans (CM.infExp_map ι C).symm
  have hEb' : (redCurveK R (CM.mapC ι C)).infExp = C0.infExp := by
    rw [Risch.GC.C6c.Ord.redCurveK_eq_mapC R hC0', CM.infExp_map]
  rw [redIdealInfK, Ideal.span_le]
  rintro y ⟨c, hcI, hval, hy⟩
  set c' : Fin (CM.mapC ι C).atInf.n → K'[X] := fun i => (c (Fin.cast (hnInf ι C) i)).map ι with hc'
  have hval' : Risch.GC.K.Place.val _ (.inr w')
      ((Risch.GC.K.phiInf (CM.mapC ι C)).symm (latQKi (CM.mapC ι C) (CM.mapB ι Bi) c')) < 1 := by
    rw [show latQKi (CM.mapC ι C) (CM.mapB ι Bi) c' = _ from latQKi_map ι hF Bi c]
    rw [show (Risch.GC.K.phiInf (CM.mapC ι C)).symm (Risch.GC.C6c3b.ιInf C (CM.mapC ι C) ιF (latQKi C Bi c)) =
      ιF ((Risch.GC.K.phiInf C).symm (latQKi C Bi c)) from by
        simp only [Risch.GC.C6c3b.ιInf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          RingEquiv.symm_apply_apply], hv]
    exact pow_lt_one₀ zero_le' hval (by omega)
  have himg1 := Risch.GC.C6c3b.latKKi_eq_map R hR hmax0 hC0' hBi0' hE' ιF1 hι1 c'
  haveI : Fact (Irreducible (show Curve (ZMod (comapF ι R).p) from C0).toPolyK) := ‹Fact (Irreducible C0.toPolyK)›
  haveI : Algebra.IsSeparable (RatFunc (ZMod (comapF ι R).p)) (FF (show Curve (ZMod (comapF ι R).p) from C0)) :=
    ‹Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)›
  have himg0 := Risch.GC.C6c3b.latKKi_eq_map (comapF ι R) hR0 hmax0 hC0 hBi0 hE ιF0 hι0 c
  have hz : (Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) (Risch.GC.C6c3b.coordsOf c')) : FF C0.atInf) =
      Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime (comapF ι R) hR0) (Risch.GC.C6c3b.coordsOf c)) :=
    congrArg (fun L => (Risch.GC.K.zOC hmax0 L : FF C0.atInf)) (rcL_coordsOf_map ι R hR (hnInf ι C) c)
  have hι1i := Risch.GC.C6c3b.relMap_atInf hι1 hEb'
  set u : Risch.GC.K.OC (redCurveK R (CM.mapC ι C)).atInf :=
    ⟨Risch.GC.C6c3b.ιInf C0 (redCurveK R (CM.mapC ι C)) ιF1
      (Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) (Risch.GC.C6c3b.coordsOf c'))), relMap_mem_OC hι1i _⟩
  have hu : u ∈ redIdealInfK R (CM.mapC ι C) (CM.mapB ι Bi) (.inr w') :=
    Ideal.subset_span ⟨c', intK_map ι R hcI, hval', himg1⟩
  have hlt1 : Q'.1.valuation (FF (redCurveK R (CM.mapC ι C)).atInf) (Risch.GC.C6c3b.ιInf C0 (redCurveK R (CM.mapC ι C))
      ιF1 (Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) (Risch.GC.C6c3b.coordsOf c')))) < 1 :=
    (Q'.1.valuation_lt_one_iff_mem (K := FF (redCurveK R (CM.mapC ι C)).atInf) u).2 (hle hu)
  have hlt2 : Q.1.valuation (FF C0.atInf)
      (Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime (comapF ι R) hR0) (Risch.GC.C6c3b.coordsOf c))) < 1 := by
    rw [← hz]; exact (Risch.GC.C6c3b.val_ιInf hv' _).symm.trans_lt hlt1
  refine (Qb.1.valuation_lt_one_iff_mem (K := FF (redCurveK (comapF ι R) C).atInf) y).1 ?_
  have e : ((y : Risch.GC.K.OC (redCurveK (comapF ι R) C).atInf) : FF (redCurveK (comapF ι R) C).atInf) = _ :=
    hy.trans himg0.symm
  exact (congrArg (fun t => Qb.1.valuation (FF (redCurveK (comapF ι R) C).atInf) t) e).trans_lt
    ((Risch.GC.C6c3b.val_ιInf hvb _).trans_lt hlt2)

include hR in
/-- **P3, the zero form (chart at infinity).** -/
theorem redPlace_inf_eq_zero_of_liesOver {B Bi : OrderBasis K} {Bi0 : OrderBasis (ZMod R.p)}
    {mci0 : MaxCert (ZMod R.p)}
    (hmax0 : Risch.GC.K.BasisFacts C0.atInf Bi0 mci0) (hC0 : Risch.GC.C6.redCK (comapF ι R) C = some C0)
    (hBi0 : Risch.GC.C6.redBK (comapF ι R) Bi = some Bi0) (hE : C0.infExp = C.infExp)
    (ιF0 : FF C0 →+* FF (redCurveK (comapF ι R) C))
    (hι0 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK (comapF ι R) C) ιF0)
    (ιF1 : FF C0 →+* FF (redCurveK R (CM.mapC ι C)))
    (hι1 : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF1)
    (Q : Risch.GC.K.InfPlace C0) (Qb : Risch.GC.K.InfPlace (redCurveK (comapF ι R) C))
    (Q' : Risch.GC.K.InfPlace (redCurveK R (CM.mapC ι C)))
    (hvb : ∀ z, Risch.GC.K.Place.val _ (.inr Qb) (ιF0 z) = Risch.GC.K.Place.val C0 (.inr Q) z)
    (hv' : ∀ z, Risch.GC.K.Place.val _ (.inr Q') (ιF1 z) = Risch.GC.K.Place.val C0 (.inr Q) z)
    (w : Risch.GC.K.InfPlace C) (w' : Risch.GC.K.InfPlace (CM.mapC ι C)) (e : ℕ)
    (hP : LiesOverK ι C (CM.mapC ι C) (.inr w') (.inr w) e)
    (hne : redIdealInfK (comapF ι R) C Bi (.inr w) ≠ ⊥)
    (h0 : redPlaceK (comapF ι R) C B Bi (.inr w) (.inr Qb) = 0) :
    redPlaceK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (.inr w') (.inr Q') = 0 := by
  classical
  rw [← Risch.GC.C5c.OverK.placeOf_inr w, Risch.GC.C5c.OverK.redPlace_placeOf_inr,
    Risch.GC.C5c.OverK.placeOf_inr] at h0
  rw [← Risch.GC.C5c.OverK.placeOf_inr w', Risch.GC.C5c.OverK.redPlace_placeOf_inr,
    Risch.GC.C5c.OverK.placeOf_inr]
  by_contra hne'
  have hmem : Q'.1.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors
      (redIdealInfK R (CM.mapC ι C) (CM.mapB ι Bi) (.inr w')) := by
    refine Multiset.one_le_count_iff_mem.1 ?_
    have : Multiset.count Q'.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors
      (redIdealInfK R (CM.mapC ι C) (CM.mapB ι Bi) (.inr w'))) ≠ 0 := fun h => hne' (by rw [h]; rfl)
    omega
  have hle := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
  have hle0 := redIdealInfK_le_of_liesOver ι R hR C hmax0 hC0 hBi0 hE ιF0 hι0 ιF1 hι1 Q Qb Q' hvb hv' w w' e hP hle
  have h1 := Risch.GC.C6c3b.one_le_count_of_le Qb.1 hle0 hne
  have : Multiset.count Qb.1.asIdeal (UniqueFactorizationMonoid.normalizedFactors
      (redIdealInfK (comapF ι R) C Bi (.inr w))) = 0 := by exact_mod_cast h0
  omega

end InclFin

end Risch.GC.C6c5
