import Risch.GC.C6.C5c.RedS5thm
import Risch.GC.C6c3.Defs

/-!
# ADR 0065 C6c-3b B5 and D1: a part `≥ 1` at a finite place; the valuation condition never mixes chart types

* **B5** `one_le_redPlace_fin`: an ideal `J ≠ ⊥` inside a finite place `Q'` of `C̄` gives `factorsFin J Q' ≥ 1`, so
  `redPlaceK P Q' ≥ 1` when `J = redIdealK P`.
* **D1** `not_val_inl_inr`, `not_val_inr_inl`: the valuation condition `val_{Q'}(ιF z) = val_Q(z)` never pairs a
  finite place with an infinite one: test it at `z = x` (integral at every finite place, a pole at every infinite
  one).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.C5c Polynomial IsDedekindDomain
open Risch.GC.C5c.OverK (redCurveK redIdealK redPlaceK)
open Risch.GC.C6c.Ord (RelMap0)

namespace Risch.GC.C6c3b

/-! ## B5 -/

/-- A nonzero ideal inside a height-one prime has that prime among its normalized factors. -/
lemma one_le_count_of_le {A : Type} [CommRing A] [IsDedekindDomain A] {J : Ideal A} (Q' : HeightOneSpectrum A)
    (hle : J ≤ Q'.asIdeal) (hne : J ≠ ⊥) :
    1 ≤ Multiset.count Q'.asIdeal (UniqueFactorizationMonoid.normalizedFactors J) := by
  classical
  have hdvd : Q'.asIdeal ∣ J := Ideal.dvd_iff_le.2 hle
  obtain ⟨q, hq, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne Q'.prime.irreducible hdvd
  rw [associated_iff_eq] at hassoc
  rw [hassoc]
  exact Multiset.one_le_count_iff_mem.2 hq

/-- **B5 `one_le_redPlace_fin`.** An ideal inside a finite place of `C̄` gives a part `≥ 1` of `redPlaceK` there. -/
theorem one_le_redPlace_fin {K : Type} [Field K] [DecidableEq K] [CharZero K] (R : Risch.GC.K.DegOnePrime K)
    [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis K)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (Q' : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C)))
    (hle : redIdealK R C B (.inl v) ≤ Q'.asIdeal) (hne : redIdealK R C B (.inl v) ≠ ⊥) :
    1 ≤ redPlaceK R C B Bi (.inl v) (.inl Q') := by
  rw [Risch.GC.C5c.OverK.redPlace_inl_inl]
  exact_mod_cast one_le_count_of_le Q' hle hne

/-! ## D1 -/

section Val

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] (D : Curve F) [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)]

/-- `x` is integral at every finite place. -/
lemma val_xF_inl_le (v : HeightOneSpectrum (Risch.GC.K.OC D)) :
    Risch.GC.K.Place.val D (.inl v) (xF D) ≤ 1 := by
  show v.valuation (FF D) (xF D) ≤ 1
  rw [Risch.GC.C5c.xF_eq_algebraMap, IsScalarTower.algebraMap_apply (Polynomial F) (Risch.GC.K.OC D) (FF D)]
  exact v.valuation_le_one _

/-- `x` has a pole at every infinite place. -/
lemma one_lt_val_xF_inr (w : Risch.GC.K.InfPlace D) :
    1 < Risch.GC.K.Place.val D (.inr w) (xF D) := by
  show 1 < w.1.valuation (FF D.atInf) (Risch.GC.K.phiInf D (xF D))
  rw [Risch.GC.K.phiInf_xF, map_inv₀]
  have hlt : w.1.valuation (FF D.atInf) (xF D.atInf) < 1 := by
    rw [Risch.GC.C5c.xF_atInf_eq, IsScalarTower.algebraMap_apply (Polynomial F) (Risch.GC.K.OC D.atInf) (FF D.atInf),
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact w.2
  have h0 : 0 < w.1.valuation (FF D.atInf) (xF D.atInf) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Risch.GC.C5c.xF_atInf_ne_zero D))
  exact one_lt_inv₀ h0 |>.2 hlt

end Val

variable {K : Type} [Field K] [DecidableEq K] (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

/-- **D1 `not_val_inl_inr`.** The valuation condition never pairs a finite place of `C̄` with an infinite one of
`C₀` (test at `x`). -/
theorem not_val_inl_inr (C0 : Curve (ZMod R.p)) [Fact (Irreducible C0.toPolyK)]
    [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)] (Cb : Curve (Kbar R.p)) [Fact (Irreducible Cb.toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF Cb)] (ιF : FF C0 →+* FF Cb)
    (hι : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 Cb ιF)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC Cb)) (Q : Risch.GC.K.InfPlace C0) :
    ¬ ∀ z, Risch.GC.K.Place.val _ (.inl Q') (ιF z) = Risch.GC.K.Place.val C0 (.inr Q) z := by
  intro hv
  have h := hv (xF C0)
  rw [hι.1] at h
  exact absurd (h ▸ val_xF_inl_le Cb Q') (not_le.2 (one_lt_val_xF_inr C0 Q))

/-- **D1 `not_val_inr_inl`** (the mirror). -/
theorem not_val_inr_inl (C0 : Curve (ZMod R.p)) [Fact (Irreducible C0.toPolyK)]
    [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)] (Cb : Curve (Kbar R.p)) [Fact (Irreducible Cb.toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF Cb)] (ιF : FF C0 →+* FF Cb)
    (hι : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 Cb ιF)
    (Q' : Risch.GC.K.InfPlace Cb) (Q : HeightOneSpectrum (Risch.GC.K.OC C0)) :
    ¬ ∀ z, Risch.GC.K.Place.val _ (.inr Q') (ιF z) = Risch.GC.K.Place.val C0 (.inl Q) z := by
  intro hv
  have h := hv (xF C0)
  rw [hι.1] at h
  exact absurd (h ▸ one_lt_val_xF_inr Cb Q') (not_lt.2 (val_xF_inl_le C0 Q))

end Risch.GC.C6c3b
