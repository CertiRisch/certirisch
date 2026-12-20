import Risch.GC.C6c5.BridgeRed

/-!
# ADR 0065 C6c-5, S8′ chain P2: divisors along the constant-field extension `K → K′`

Internal, unsigned. On `C′ = mapC ι C`:
* **P2** `divOf_liesOver`, `xInf_liesOver` (the design check's texts): `ord_{P′}(ιF z) = e·ord_P(z)`, `x∞(P′) = e·x∞(P)`;
* `divOf_map_eq_divBCK`, `xInf_map_eq_divBCK`: so `div(ι f) = divBCK (div f)` and `x∞′ = divBCK x∞`;
* `divBCK_apply_sum`, `redDiv_divBCK`: the regrouping `red′(divBCK E)(Q′) = Σ_P E(P)·ρ_P(Q′)` with
  `ρ_P := red′(divBCK [P])`;
* `rho_eq_zero`: `ρ_P(Q′) = 0` once every `P′` over `P` has `r′_{P′}(Q′) = 0`;
* `inl_of_liesOver`, `inr_of_liesOver`: a place over a finite (infinite) place is finite (infinite).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c5

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.AlgC.M2 (LiesOverK RelMapK divBCK)
open Risch.GC.C5c (xInf eInf divOf)
open Risch.GC.C5c.OverK (redCurveK redDivK redPlaceK)

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']

section P2

variable (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]

lemma divOf_congr {F : Type} [Field F] [DecidableEq F] [PerfectField F] {D : Curve F} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc F) (FF D)] {a b : FF D} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    divOf D a ha = divOf D b hb := by
  subst h; rfl

/-- **P2.** `ord_{P'}(ιF z) = e·ord_P(z)` at `P'` over `P` with index `e`. -/
theorem divOf_liesOver (ιF : FF C →+* FF C') (hF : RelMapK ι C C' ιF) (z : FF C) (hz : z ≠ 0)
    (hz' : ιF z ≠ 0) (P' : Risch.GC.K.Place C') (P : Risch.GC.K.Place C) (e : ℕ)
    (hv : ∀ u : FF C, Risch.GC.K.Place.val C' P' (ιF u) = Risch.GC.K.Place.val C P u ^ e) :
    divOf C' (ιF z) hz' P' = (e : ℤ) * divOf C z hz P := by
  rw [Risch.GC.C5c.divOf_apply, Risch.GC.C5c.divOf_apply, hv, WithZero.log_pow, nsmul_eq_mul]
  ring

/-- A place over a finite place is finite. -/
lemma inl_of_liesOver (ιF : FF C →+* FF C') (hF : RelMapK ι C C' ιF) (w' : Risch.GC.K.InfPlace C')
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (e : ℕ)
    (hv : ∀ u : FF C, Risch.GC.K.Place.val C' (.inr w') (ιF u) = Risch.GC.K.Place.val C (.inl v) u ^ e) : False := by
  have h1 := hv (xF C)
  rw [hF.1] at h1
  have hl : Risch.GC.K.Place.val C (.inl v) (xF C) ^ e ≤ 1 := pow_le_one' (Risch.AlgC.M2.val_xF_le_oneK C v) e
  have hr := Risch.AlgC.M2.one_lt_val_xFK C' w'
  rw [h1] at hr
  exact absurd hl (not_le.2 hr)

/-- A place over an infinite place is infinite (for `e ≥ 1`). -/
lemma inr_of_liesOver (ιF : FF C →+* FF C') (hF : RelMapK ι C C' ιF) (v' : HeightOneSpectrum (Risch.GC.K.OC C'))
    (w : Risch.GC.K.InfPlace C) (e : ℕ) (he : 1 ≤ e)
    (hv : ∀ u : FF C, Risch.GC.K.Place.val C' (.inl v') (ιF u) = Risch.GC.K.Place.val C (.inr w) u ^ e) : False := by
  have h1 := hv (xF C)
  rw [hF.1] at h1
  have hl := Risch.AlgC.M2.val_xF_le_oneK C' v'
  have hr : 1 < Risch.GC.K.Place.val C (.inr w) (xF C) ^ e :=
    one_lt_pow₀ (Risch.AlgC.M2.one_lt_val_xFK C w) (by omega)
  rw [h1] at hl
  exact absurd hl (not_le.2 hr)

/-- **P2.** The pole divisor of `x` along the extension: `x∞(P') = e·x∞(P)`. -/
theorem xInf_liesOver (ιF : FF C →+* FF C') (hF : RelMapK ι C C' ιF)
    (P' : Risch.GC.K.Place C') (P : Risch.GC.K.Place C) (e : ℕ)
    (hv : ∀ u : FF C, Risch.GC.K.Place.val C' P' (ιF u) = Risch.GC.K.Place.val C P u ^ e) :
    xInf C' P' = (e : ℤ) * xInf C P := by
  rcases P' with v' | w' <;> rcases P with v | w
  · rw [Risch.GC.C5c.xInf_inl, Risch.GC.C5c.xInf_inl, mul_zero]
  · rw [Risch.GC.C5c.xInf_inl, Risch.GC.C5c.xInf_inr]
    rcases Nat.eq_zero_or_pos e with he | he
    · rw [he]; simp
    · exact (inr_of_liesOver ι C C' ιF hF v' w e he hv).elim
  · exact (inl_of_liesOver ι C C' ιF hF w' v e hv).elim
  · rw [Risch.GC.C5c.xInf_inr, Risch.GC.C5c.xInf_inr]
    have h1 := hv (xF C)
    rw [hF.1, Risch.GC.C6c3b.val_xF_inr, Risch.GC.C6c3b.val_xF_inr, ← WithZero.exp_nsmul, WithZero.exp_inj,
      nsmul_eq_mul] at h1
    exact_mod_cast h1

end P2

/-! ## On `mapC ι C`: every place lies over one place, and the divisors of polynomials and of `x` -/

section Map

variable (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]

lemma hC_map : (CM.mapC ι C).n = C.n ∧ (CM.mapC ι C).low = C.low.map (CPolynomial.mapRingHom ι) := ⟨rfl, rfl⟩

/-- The `RelMapK` map onto `mapC ι C`. -/
lemma exists_relMap : ∃ ιF : FF C →+* FF (CM.mapC ι C), RelMapK ι C (CM.mapC ι C) ιF := by
  obtain ⟨ιF, hx, hy, hc⟩ := Risch.AlgC.M2.exists_bcMapK ι C (CM.mapC ι C) (hC_map ι C)
  exact ⟨ιF, hx, hy, hc⟩

/-- Every place of `mapC ι C` lies over a place of `C`. -/
lemma exists_liesOver (hK' : Algebra.IsAlgebraic ℚ K') (P' : Risch.GC.K.Place (CM.mapC ι C)) :
    ∃ (P : Risch.GC.K.Place C) (e : ℕ), LiesOverK ι C (CM.mapC ι C) P' P e := by
  obtain ⟨ιF, hF⟩ := exists_relMap ι C
  obtain ⟨P, e, he, hv⟩ := Risch.AlgC.M2.exists_place_overK hK' ι C (CM.mapC ι C) (hC_map ι C) ιF hF.1 hF.2.1
    hF.2.2 P'
  exact ⟨P, e, he, ιF, hF, hv⟩

/-- `div(ι f) = divBCK (div f)`. -/
theorem divOf_map_eq_divBCK (hK' : Algebra.IsAlgebraic ℚ K') {f : K[X]} (hf : f ≠ 0) (hf' : f.map ι ≠ 0) :
    divOf (CM.mapC ι C) (algebraMap K'[X] (FF (CM.mapC ι C)) (f.map ι))
        (Risch.GC.C5c.algebraMap_poly_ne_zero hf') =
      divBCK ι C (CM.mapC ι C) (divOf C (algebraMap K[X] (FF C) f) (Risch.GC.C5c.algebraMap_poly_ne_zero hf)) := by
  ext P'
  obtain ⟨P, e, he, ιF, hF, hv⟩ := exists_liesOver ι C hK' P'
  have hF0 : Risch.GC.C6c.Ord.RelMap0 ι C (CM.mapC ι C) ιF := hF
  rw [Risch.AlgC.M2.divBCK_spec ι C (CM.mapC ι C) (hC_map ι C) ιF hF.1 hF.2.1 hF.2.2 _ P' P e he hv]
  have hz := Risch.GC.C5c.algebraMap_poly_ne_zero (C := C) hf
  have hz' : ιF (algebraMap K[X] (FF C) f) ≠ 0 := (map_ne_zero_iff _ ιF.injective).2 hz
  rw [divOf_congr (Risch.GC.C6c3b.relMap_algPoly hF0 f).symm _ hz']
  exact divOf_liesOver ι C (CM.mapC ι C) ιF hF _ hz hz' P' P e hv

/-- `x∞′ = divBCK x∞`. -/
theorem xInf_map_eq_divBCK (hK' : Algebra.IsAlgebraic ℚ K') :
    xInf (CM.mapC ι C) = divBCK ι C (CM.mapC ι C) (xInf C) := by
  ext P'
  obtain ⟨P, e, he, ιF, hF, hv⟩ := exists_liesOver ι C hK' P'
  rw [Risch.AlgC.M2.divBCK_spec ι C (CM.mapC ι C) (hC_map ι C) ιF hF.1 hF.2.1 hF.2.2 _ P' P e he hv]
  exact xInf_liesOver ι C (CM.mapC ι C) ιF hF P' P e hv

end Map

/-! ## The regrouping -/

section Regroup

variable (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]

/-- `divBCK` at `Q'` over `Q₀` with index `e₀`. -/
lemma divBCK_apply_of (D : Risch.GC.K.Divisor C) {Q' : Risch.GC.K.Place C'} {Q0 : Risch.GC.K.Place C} {e0 : ℕ}
    (h : LiesOverK ι C C' Q' Q0 e0) : divBCK ι C C' D Q' = (e0 : ℤ) * D Q0 := by
  rw [divBCK, Finsupp.onFinset_apply, Risch.AlgC.M2.divBCFunK_eq ι C C' D h]

/-- `divBCK` at a place over nothing. -/
lemma divBCK_apply_of_not (D : Risch.GC.K.Divisor C) {Q' : Risch.GC.K.Place C'}
    (h : ¬ ∃ Q e, LiesOverK ι C C' Q' Q e) : divBCK ι C C' D Q' = 0 := by
  classical
  rw [divBCK, Finsupp.onFinset_apply, Risch.AlgC.M2.divBCFunK, dif_neg h]

/-- The pointwise regrouping of `divBCK`. -/
lemma divBCK_apply_sum (D : Risch.GC.K.Divisor C) (Q' : Risch.GC.K.Place C') :
    divBCK ι C C' D Q' = D.sum fun P m => m * divBCK ι C C' (Finsupp.single P 1) Q' := by
  classical
  by_cases hex : ∃ Q e, LiesOverK ι C C' Q' Q e
  · obtain ⟨Q0, e0, h⟩ := hex
    rw [divBCK_apply_of ι C C' D h]
    simp only [divBCK_apply_of ι C C' _ h]
    rw [Finsupp.sum_eq_single Q0]
    · rw [Finsupp.single_eq_same]; ring
    · intro P _ hP
      simp [Ne.symm hP]
    · intro h0; simp
  · rw [divBCK_apply_of_not ι C C' D hex]
    simp only [divBCK_apply_of_not ι C C' _ hex, mul_zero]
    exact (Finset.sum_const_zero).symm

/-- `divBCK` as a sum of the base changes of single places. -/
lemma divBCK_eq_sum (D : Risch.GC.K.Divisor C) :
    divBCK ι C C' D = D.sum fun P m => m • divBCK ι C C' (Finsupp.single P 1) := by
  ext Q'
  rw [divBCK_apply_sum, Finsupp.sum_apply]
  rfl

end Regroup

section RedRegroup

variable (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
variable (R : Risch.GC.K.DegOnePrime K') [Fact R.p.Prime] (B' Bi' : OrderBasis K')
  [Fact (Irreducible (redCurveK R C').toPolyK)] [Algebra.IsSeparable (RatFunc (Risch.GC.C5c.Kbar R.p)) (FF (redCurveK R C'))]

/-- `redDivK` as an additive map. -/
noncomputable def redDivHom : Risch.GC.K.Divisor C' →+ Risch.GC.K.Divisor (redCurveK R C') where
  toFun := redDivK R C' B' Bi'
  map_zero' := by
    ext Q
    rw [Risch.GC.C5c.OverK.redDiv_apply, Finsupp.sum_zero_index]; rfl
  map_add' := Risch.GC.C5c.OverK.redDiv_add

/-- **The regrouping** `red′(divBCK E)(Q′) = Σ_P E(P)·ρ_P(Q′)`. -/
theorem redDiv_divBCK (E : Risch.GC.K.Divisor C) (Q' : Risch.GC.K.Place (redCurveK R C')) :
    redDivK R C' B' Bi' (divBCK ι C C' E) Q' =
      E.sum fun P m => m * redDivK R C' B' Bi' (divBCK ι C C' (Finsupp.single P 1)) Q' := by
  have h := map_finsuppSum (redDivHom C' R B' Bi') E fun P m => m • divBCK ι C C' (Finsupp.single P 1)
  rw [← divBCK_eq_sum] at h
  change redDivK R C' B' Bi' (divBCK ι C C' E) = _ at h
  rw [h, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun P _ => ?_
  change redDivK R C' B' Bi' (E P • divBCK ι C C' (Finsupp.single P 1)) Q' = _
  rw [Risch.GC.C5c.OverK.redDiv_zsmul, Finsupp.smul_apply, smul_eq_mul]

/-- `ρ_P(Q') = 0` when every `P'` over `P` has `r'_{P'}(Q') = 0`. -/
theorem rho_eq_zero (P : Risch.GC.K.Place C) (Q' : Risch.GC.K.Place (redCurveK R C'))
    (h : ∀ P' e, LiesOverK ι C C' P' P e → redPlaceK R C' B' Bi' P' Q' = 0) :
    redDivK R C' B' Bi' (divBCK ι C C' (Finsupp.single P 1)) Q' = 0 := by
  classical
  rw [Risch.GC.C5c.OverK.redDiv_apply]
  refine Finset.sum_eq_zero fun P' _ => ?_
  show divBCK ι C C' (Finsupp.single P 1) P' * redPlaceK R C' B' Bi' P' Q' = 0
  by_cases hex : ∃ Q e, LiesOverK ι C C' P' Q e
  · obtain ⟨Q0, e0, h0⟩ := hex
    rw [divBCK_apply_of ι C C' _ h0]
    by_cases hQ : Q0 = P
    · subst hQ; rw [h P' e0 h0, mul_zero]
    · simp [hQ]
  · rw [divBCK_apply_of_not ι C C' _ hex, zero_mul]

end RedRegroup

end Risch.GC.C6c5
