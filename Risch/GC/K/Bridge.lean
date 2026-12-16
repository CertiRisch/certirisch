import Risch.GC.K.DivDefs
import Risch.GC.K.Sep

/-!
# Divisors: the valuation bridge (ADR 0029, stage G3a)

For a height-one prime `v` of `OC C` with G2's valuation identity (`IsPlaceValuation C ε v`), and an
expansion that is integral on `OC C`, Mathlib's valuation is `exp (-ord_t ∘ ε)`:
`v(z) ≤ exp k ↔ -k ≤ orderTop (ε z)` (`valuation_le_iff`; the G3 prototype's `Bridge.lean`, restated
for `v`). A checked place's expansion is integral on `OC C` (`orderTop_nonneg`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open IsDedekindDomain Polynomial CompPoly

section General

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {R : Type} [Field R]
  {ε : FF C →+* LaurentSeries R}

/-- Two ideals with the same valuation identity are equal (the case `k = 1`). -/
lemma isPlaceValuation_unique {P Q : Ideal (OC C)} (h1 : IsPlaceValuation C ε P)
    (h2 : IsPlaceValuation C ε Q) : P = Q := by
  ext z
  have a := h1 z 1
  have b := h2 z 1
  rw [pow_one] at a b
  rw [a, b]

variable (v : HeightOneSpectrum (OC C))

lemma intValuation_eq (hv : IsPlaceValuation C ε v.asIdeal)
    (hint : ∀ a : OC C, (0 : WithTop ℤ) ≤ (ε a.1).orderTop) (a : OC C) (ha : a ≠ 0) :
    v.intValuation a = WithZero.exp (-(ε a.1).order) := by
  have hεa : ε a.1 ≠ 0 := by
    rw [map_ne_zero_iff _ ε.injective]
    exact fun h => ha (Subtype.ext h)
  have hot : ((ε a.1).order : WithTop ℤ) = (ε a.1).orderTop := HahnSeries.order_eq_orderTop_of_ne_zero hεa
  have ho : 0 ≤ (ε a.1).order := by have := hint a; rw [← hot] at this; exact_mod_cast this
  set o := (ε a.1).order with ho_def
  set w := v.intValuation a
  have hw0 : w ≠ 0 := HeightOneSpectrum.intValuation_ne_zero _ _ ha
  have hle : w ≤ WithZero.exp (-((o.toNat : ℕ) : ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem]
    exact (hv a o.toNat).2 (Or.inr (by rw [Int.toNat_of_nonneg ho]))
  have hnle : ¬ w ≤ WithZero.exp (-(((o.toNat + 1 : ℕ)) : ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem]
    intro hm
    rcases (hv a (o.toNat + 1)).1 hm with h | h
    · exact hεa h
    · push_cast at h; rw [Int.toNat_of_nonneg ho] at h; linarith
  rw [← WithZero.exp_log hw0] at hle hnle ⊢
  rw [WithZero.exp_le_exp] at hle hnle
  rw [Int.toNat_of_nonneg ho] at hle
  push_cast at hnle
  rw [Int.toNat_of_nonneg ho] at hnle
  congr 1
  omega

/-- **The bridge** (the prototype's `valuation_le_iff`, for `v`). -/
theorem valuation_le_iff (hv : IsPlaceValuation C ε v.asIdeal)
    (hint : ∀ a : OC C, (0 : WithTop ℤ) ≤ (ε a.1).orderTop) (z : FF C) (k : ℤ) :
    v.valuation (FF C) z ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ (ε z).orderTop := by
  by_cases hz : z = 0
  · subst hz; simp
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (OC C)) z
  simp only at hz ⊢
  have ha : a ≠ 0 := by
    rintro rfl; exact hz (by simp)
  have hs : (s : OC C) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  rw [HeightOneSpectrum.valuation_of_mk', intValuation_eq v hv hint a ha,
    intValuation_eq v hv hint _ hs, ← WithZero.exp_sub]
  have hmk : IsLocalization.mk' (FF C) a s = a.1 / (s : OC C).1 := by
    rw [IsFractionRing.mk'_eq_div]; rfl
  have hεz : ε (IsLocalization.mk' (FF C) a s) ≠ 0 := by
    rw [map_ne_zero_iff _ ε.injective]; exact hz
  have hεs : ε (s : OC C).1 ≠ 0 := by
    rw [map_ne_zero_iff _ ε.injective]; exact fun h => hs (Subtype.ext h)
  have hord : (ε (IsLocalization.mk' (FF C) a s)).order = (ε a.1).order - (ε (s : OC C).1).order := by
    have hmul : ε (IsLocalization.mk' (FF C) a s) * ε (s : OC C).1 = ε a.1 := by
      rw [← map_mul, hmk, div_mul_cancel₀]
      exact fun h => hs (Subtype.ext h)
    have := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul hεz hεs] at this
    linarith
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hεz, hord, WithZero.exp_le_exp, WithTop.coe_le_coe]
  constructor <;> intro h <;> linarith

end General

section Witness

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {w : (PlaceWK K W)}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

include hε in
/-- A checked place's expansion is integral on `OC C`: `ord ε(a) ≥ 0`. -/
lemma orderTop_nonneg (a : OC C) : (0 : WithTop ℤ) ≤ (ε a.1).orderTop := by
  obtain ⟨s, hs⟩ := exists_ps_of_integral ε (rhoW w) (eps_algebraMap hε) a.2
  rw [hs]
  by_cases h0 : HahnSeries.ofPowerSeries ℤ (Kμ w.μ) s = 0
  · rw [h0, HahnSeries.orderTop_zero]; exact le_top
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]
    have := (ofPS_order_iff s 0).2 (by simp)
    rcases this with h | h
    · exact absurd h h0
    · exact_mod_cast h

end Witness

/-! ## A listed witness names exactly one prime -/

section Fibre

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}

lemma getD_eq_get (fw : (FibreWK K W)) (i : Fin fw.places.length) : fw.places.getD i default = fw.places.get i := by
  simp [List.getD_eq_getElem?_getD]

/-- The valuation ideal of any expansion with witness `wᵢ`'s data is `placeW` of it. -/
lemma eq_placeW {π : (Poly K)} {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (hmax : BasisFacts C B mc) (pc : PlaceCheck S C B π w)
    {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    {R : Ideal (OC C)} (hR : IsPlaceValuation C ε R) : R = placeW hε := by
  haveI := placeW_isMaximal hε pc
  obtain ⟨hu1, hu2⟩ := unif_facts hε hmax pc
  exact isPlaceValuation_unique hR
    (isPlaceValuation_of_uniformizer ε (rhoW w) (eps_algebraMap hε) (zOC hmax w.unif) hu1 hu2)

/-- In a checked fibre with S8's family `P`: an ideal that is the valuation ideal of some
expansion with `wᵢ`'s data is `P i` (the separators tell the places apart). -/
lemma eq_of_expansion (hmax : BasisFacts C B mc) (fw : (FibreWK K W)) (h : checkFibreK S C B fw = true)
    (P : Fin fw.places.length → Ideal (OC C))
    (hP : ∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i))
    (hcomp : ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
      ∃ i, Q = P i)
    (i : Fin fw.places.length)
    {ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))}
    (hε : IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε) {R : Ideal (OC C)}
    (hR : IsPlaceValuation C ε R) : R = P i := by
  obtain ⟨h1, -, h3, h4⟩ := checkFibre_spec h
  have hpc : ∀ k : Fin fw.places.length, PlaceCheck S C B fw.π (fw.places.get k) :=
    fun k => placeCheck_of (h1 _ (List.get_mem _ _))
  have hfact : ∀ k : Fin fw.places.length, Fact (Irreducible (CPolynomial.toPoly (fw.places.get k).μ)) :=
    fun k => ⟨S.sound _ _ (hpc k).μIrr⟩
  haveI := hfact i
  have hRW := eq_placeW hmax (hpc i) hε hR
  haveI := placeW_isMaximal hε (hpc i)
  haveI := placeW_liesOver hε (hpc i)
  obtain ⟨j, hj⟩ := hcomp (placeW hε) inferInstance inferInstance
  rw [hRW, hj]
  by_contra hne
  have hij : i ≠ j := fun e => hne (by rw [e])
  obtain ⟨εj, hεj, hvj⟩ := hP j
  haveI := hfact j
  have hPj := eq_placeW hmax (hpc j) hεj hvj
  have hμi := monic_of_lc (hpc i).μlc
  have hμj := monic_of_lc (hpc j).μlc
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · obtain ⟨u, hu⟩ := exists_sep h3 hlt j.2
    have := h4 _ hu
    simp only [getD_eq_get fw i, getD_eq_get fw j] at this
    obtain ⟨⟨⟨hi1, hi2⟩, hj1⟩, hj2⟩ := this
    have hmem := sep_mem hε hmax hμi (by omega) u hi1 hi2
    rw [hj, hPj] at hmem
    exact sep_not_mem hεj hmax hμj (by omega) u hj1 hj2 hmem
  · obtain ⟨u, hu⟩ := exists_sep h3 hlt i.2
    have := h4 _ hu
    simp only [getD_eq_get fw i, getD_eq_get fw j] at this
    obtain ⟨⟨⟨hj1, hj2⟩, hi1⟩, hi2⟩ := this
    have hmem := sep_mem hεj hmax hμj (by omega) u hj1 hj2
    rw [← hPj, ← hj] at hmem
    exact sep_not_mem hε hmax hμi (by omega) u hi1 hi2 hmem

end Fibre

end Risch.GC.K
