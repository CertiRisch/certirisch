import Risch.GC.C3.Order
import Risch.GC.C2.SupportC2

/-!
# ADR 0065 C3: valuations at the primes of `O` through C2's expansions (D-C3-2)

* `exists_under`: every height-one prime `P` of `O` lies over `(π)`, `π ∈ ℚ[x]` monic irreducible;
* `exists_place`: at `P`, an expansion `ε` (C2's `fibreC2` at `π`, then `fibre_complete`) with its valuation identity,
  `x ↦ α + c·tᵉ` (`c ≠ 0`) and `e = e_P`;
* `valuation_eq`: `v_P(z) = exp(−ord ε(z))` for `z ≠ 0`;
* **`val_deriv`** (C3-S3, Trager's Lemma [2]).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C3

open Polynomial Risch.GC CompPoly IsDedekindDomain
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)]

/-- Every height-one prime of `O` lies over a monic irreducible `π`. -/
lemma exists_under (P : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∃ π : PQ, π.leadingCoeff = 1 ∧ Irreducible (tp π) ∧ P.asIdeal.LiesOver (Ideal.span {tp π}) := by
  classical
  set p := Ideal.under ℚ[X] P.asIdeal
  have hp0 : p ≠ ⊥ := Ideal.under_ne_bot ℚ[X] P.ne_bot
  have hpP : p.IsPrime := Ideal.IsPrime.under ℚ[X] P.asIdeal
  set g := Submodule.IsPrincipal.generator p
  have hpg : p = Ideal.span {g} := (Ideal.span_singleton_generator p).symm
  have hg0 : g ≠ 0 := fun h => hp0 (by rw [hpg, h, Ideal.span_singleton_eq_bot.2 rfl])
  have hgP : Prime g := (Ideal.span_singleton_prime hg0).1 (hpg ▸ hpP)
  set g' := g * Polynomial.C g.leadingCoeff⁻¹
  have hu : IsUnit (Polynomial.C g.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hg0)))
  have hspan : Ideal.span {g'} = p := by rw [hpg, Ideal.span_singleton_mul_right_unit hu]
  have hirr : Irreducible g' := (irreducible_mul_isUnit hu).2 hgP.irreducible
  set π : PQ := CPolynomial.ringEquiv.symm g'
  have hπ : tp π = g' := by
    rw [← CPolynomial.ringEquiv_apply]; exact RingEquiv.apply_symm_apply _ _
  refine ⟨π, ?_, hπ ▸ hirr, ?_⟩
  · rw [CPolynomial.leadingCoeff_toPoly, hπ]; exact Polynomial.monic_mul_leadingCoeff_inv hg0
  · exact ⟨by rw [hπ, hspan]⟩

section ValEq

variable {L : Type} [Field L] (ε : FF C →+* LaurentSeries L) (P : HeightOneSpectrum (Risch.GC.K.OC C))
  (hPV : Risch.GC.K.IsPlaceValuation C ε P.asIdeal) (hint : ∀ r : Risch.GC.K.OC C, 0 ≤ (ε r.1).order)
include hPV hint

/-- On `O`: `v_P(r) = exp(−ord ε(r))`. -/
lemma intValuation_eq (r : Risch.GC.K.OC C) (hr : r ≠ 0) :
    P.intValuation r = WithZero.exp (-(ε r.1).order) := by
  have hεr : ε r.1 ≠ 0 := (map_ne_zero ε).2 (fun h => hr (Subtype.ext h))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (ε r.1).order = m := ⟨(ε r.1).order.toNat, (Int.toNat_of_nonneg (hint r)).symm⟩
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.1 (P.intValuation_ne_zero r hr)
  have h1 : r ∈ P.asIdeal ^ m := (hPV r m).2 (Or.inr hm.ge)
  have h2 : r ∉ P.asIdeal ^ (m + 1) := fun h => by
    rcases (hPV r (m + 1)).1 h with h0 | h0
    · exact hεr h0
    · push_cast at h0; omega
  rw [← P.intValuation_le_pow_iff_mem, ← hk] at h1 h2
  change WithZero.exp (Multiplicative.toAdd k) ≤ _ at h1
  change ¬ WithZero.exp (Multiplicative.toAdd k) ≤ _ at h2
  rw [WithZero.exp_le_exp] at h1 h2
  rw [← hk, hm]
  change WithZero.exp (Multiplicative.toAdd k) = _
  congr 1
  push_cast at h2
  omega

/-- **`v_P(z) = exp(−ord ε(z))`** on `FF C`. -/
lemma valuation_eq (z : FF C) (hz : z ≠ 0) :
    HeightOneSpectrum.valuation (FF C) P z = WithZero.exp (-(ε z).order) := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Risch.GC.K.OC C)) z
  simp only at hz ⊢
  have hs : (s : Risch.GC.K.OC C) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have hr : r ≠ 0 := by rintro rfl; exact hz (by simp)
  rw [HeightOneSpectrum.valuation_of_mk', intValuation_eq ε P hPV hint r hr,
    intValuation_eq ε P hPV hint s hs, ← WithZero.exp_sub]
  congr 1
  have hεs : ε (s : Risch.GC.K.OC C).1 ≠ 0 := (map_ne_zero ε).2 (fun h => hs (Subtype.ext h))
  have hmk : IsLocalization.mk' (FF C) r s * (s : Risch.GC.K.OC C).1 = r.1 := IsLocalization.mk'_spec _ _ _
  have := congrArg HahnSeries.order (congrArg ε hmk)
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero ε).2 hz) hεs] at this
  omega

end ValEq

/-- A place of a checked fibre passes `checkPlaceK`; its `e ≥ 1`, `μ` is irreducible, `c` is a unit. -/
lemma place_facts {W : Type} [Inhabited W] (S : Risch.AlgC.IrrCertSystem ℚ W) (B : OrderBasis)
    (fw : Risch.GC.K.FibreWK ℚ W) (h : Risch.GC.K.checkFibreK S C B fw = true)
    (w : Risch.GC.K.PlaceWK ℚ W) (hw : w ∈ fw.places) :
    1 ≤ w.e ∧ Irreducible (tp w.μ) ∧ Risch.GC.K.ev w.μ w.c ≠ 0 := by
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
  have hp := (h.1.1.1 w hw).1
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hμlc⟩, -⟩, hcμ⟩, he⟩, -⟩, hcu⟩, -⟩, -⟩, -⟩, -⟩ := hp
  have hμm := Risch.GC.K.monic_of_lc hμlc
  have hirr : Irreducible (tp w.μ) := S.sound _ _ hcμ
  haveI : Fact (Irreducible (tp w.μ)) := ⟨hirr⟩
  refine ⟨he, hirr, fun h0 => ?_⟩
  have := congrArg (Risch.GC.K.ev w.μ) hcu
  rw [Risch.GC.K.ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3v (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-- `d/dt (α + c·tᵉ) = c·e·t^{e−1}` has order `e − 1`. -/
lemma order_dXs {L : Type} [Field L] [CharZero L] (α c : L) (hc : c ≠ 0) (e : ℕ) (he : 1 ≤ e) :
    (PowerSeries.derivative (R := L) (PowerSeries.C α + PowerSeries.C c * PowerSeries.X ^ e)).order =
      ((e - 1 : ℕ) : ℕ∞) := by
  have hd : PowerSeries.derivative (R := L) (PowerSeries.C α + PowerSeries.C c * PowerSeries.X ^ e) =
      PowerSeries.C (c * e) * PowerSeries.X ^ (e - 1) := by
    rw [Derivation.map_add, PowerSeries.derivative_C, zero_add, Derivation.leibniz, PowerSeries.derivative_C,
      smul_zero, add_zero, Derivation.leibniz_pow, PowerSeries.derivative_X]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  rw [hd, PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
    exact mul_ne_zero hc (by exact_mod_cast (show e ≠ 0 by omega))
  · rw [PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]

/-- **Lemma [2] and its inequality at every prime of `O`** (valuation form; D-C3-2). -/
theorem val_deriv_core (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (P : HeightOneSpectrum (Risch.GC.K.OC C))
    (z : FF C) (hz : z ≠ 0) :
    HeightOneSpectrum.valuation (FF C) P (z′) ≤
        HeightOneSpectrum.valuation (FF C) P z * WithZero.exp ((P.asIdeal.ramificationIdx ℚ[X] : ℕ) : ℤ) ∧
      (HeightOneSpectrum.valuation (FF C) P z ≠ 1 →
        HeightOneSpectrum.valuation (FF C) P (z′) =
          HeightOneSpectrum.valuation (FF C) P z * WithZero.exp ((P.asIdeal.ramificationIdx ℚ[X] : ℕ) : ℤ)) := by
  classical
  obtain ⟨π, hπm, hπi, hLO⟩ := exists_under P
  obtain ⟨B, mc, -, hB⟩ := Risch.GC.R2.round2_total hn hl
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C hC.out hn hl)
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  set S := Risch.GC.K.irrQZ
  set F := Risch.AlgC.F2.factorSystemNF
  set fw := Risch.GC.C2.fibreC2 F S C B mc π
  have hfw := Risch.GC.C2.checkFibre_fibreC2 F S hB hmax hspan π hπm hπi
  have hfπ : fw.π = π := Risch.GC.C2.fibreC2_π F S C B mc π
  obtain ⟨Pf, -, hexp, hfacts, hcover⟩ := Risch.GC.K.fibre_complete (S := S) C B mc hB fw hfw
  obtain ⟨i, hi⟩ := hcover P.asIdeal P.isPrime (by rw [hfπ]; exact hLO)
  obtain ⟨ε, hIE, hPV⟩ := hexp i
  rw [← hi] at hPV
  have heP : P.asIdeal.ramificationIdx ℚ[X] = (fw.places.get i).e := by rw [hi]; exact (hfacts i).2.2.1
  obtain ⟨he, hμ, hc0⟩ := place_facts S B fw hfw (fw.places.get i) (List.get_mem _ _)
  haveI : Fact (Irreducible (tp (fw.places.get i).μ)) := ⟨hμ⟩
  haveI : CharZero (AdjoinRoot (tp (fw.places.get i).μ)) := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  set Xs : PowerSeries (AdjoinRoot (tp (fw.places.get i).μ)) :=
    PowerSeries.C (AdjoinRoot.mk _ (tp (fw.places.get i).α)) + PowerSeries.C (AdjoinRoot.mk _ (tp (fw.places.get i).c)) * PowerSeries.X ^ (fw.places.get i).e
  obtain ⟨hx, -, -, hK⟩ := hIE
  have hεx : ε (xF C) = ofPS _ Xs := by rw [hx]; rfl
  have hεK : ∀ a : ℚ, ε (algebraMap ℚ (FF C) a) = HahnSeries.C (algebraMap ℚ (AdjoinRoot (tp (fw.places.get i).μ)) a) :=
    fun a => by simpa only [eq_ratCast, RingEquiv.refl_apply] using hK a
  have hρ : ∀ a, ε (algebraMap ℚ[X] (FF C) a) = ofPS _ ((Polynomial.aeval Xs).toRingHom a) := fun a =>
    Risch.GC.C2.eps_poly ε Xs hεx (fun b => by simpa only [eq_ratCast, RingEquiv.refl_apply] using hK b) a
  obtain ⟨Ys, hεy⟩ := Risch.GC.K.exists_ps_of_integral ε _ hρ (Risch.GC.K.isIntegral_yF C)
  have hint : ∀ r : Risch.GC.K.OC C, 0 ≤ (ε r.1).order := fun r => by
    obtain ⟨s, hs⟩ := Risch.GC.K.exists_ps_of_integral ε _ hρ r.2
    rw [hs]; exact ord_ofPS_nonneg s
  have hXo := order_dXs (AdjoinRoot.mk _ (tp (fw.places.get i).α)) (AdjoinRoot.mk _ (tp (fw.places.get i).c)) hc0
    (fw.places.get i).e he
  have hv := valuation_eq ε P hPV hint
  rw [heP]
  have hz' : ε (z′) = 0 ↔ z′ = 0 := map_eq_zero_iff ε ε.injective
  refine ⟨?_, fun h1 => ?_⟩
  · by_cases hzd : z′ = 0
    · rw [hzd, map_zero]; exact zero_le'
    rcases order_eps_deriv_ge ε Xs Ys hεx hεK hεy (fw.places.get i).e hXo he z hz with h0 | hge
    · exact absurd (hz'.1 h0) hzd
    · rw [hv z hz, hv (z′) hzd, ← WithZero.exp_add, WithZero.exp_le_exp]
      omega
  · have hne : (ε z).order ≠ 0 := fun h0 => h1 (by rw [hv z hz, h0, neg_zero]; rfl)
    obtain ⟨hne', heq⟩ := order_eps_deriv ε Xs Ys hεx hεK hεy (fw.places.get i).e hXo he z hz hne
    rw [hv z hz, hv (z′) (fun h => hne' (by rw [h, map_zero])), ← WithZero.exp_add, heq]
    congr 1; ring

/-- **C3-S3 (Trager, Lemma [2], pp. 46–47)**, v2: as signed off, with the curve valid (`2 ≤ n`, `low.length = n`). -/
theorem val_deriv (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (P : HeightOneSpectrum (Risch.GC.K.OC C)) {z : FF C}
    (hz : HeightOneSpectrum.valuation (FF C) P z ≠ 1) (hz0 : z ≠ 0) :
    HeightOneSpectrum.valuation (FF C) P z′ =
      HeightOneSpectrum.valuation (FF C) P z *
        WithZero.coe (Multiplicative.ofAdd (P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ)) :=
  (val_deriv_core hn hl P z hz0).2 hz

end Risch.GC.C3
