import Risch.GC.C3.Val
import Risch.GK.C3.Order

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C3: valuations at the primes of `O` through C2's expansions (D-C3-2)

Ported from `Risch/GC/C3/Val.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's run
`integrateMCc` and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

* `exists_under`: every height-one prime `P` of `O` lies over `(π)`, `π ∈ K[x]` monic irreducible;
* `exists_place`: at `P`, an expansion `ε` (C2's `fibreC2` at `π`, then `fibre_complete`) with its valuation identity,
  `x ↦ α + c·tᵉ` (`c ≠ 0`) and `e = e_P`;
* `valuation_eq`: `v_P(z) = exp(−ord ε(z))` for `z ≠ 0`;
* **`val_deriv`** (C3-S3, Trager's Lemma [2]).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding exists_under intValuation_eq place_facts valuation_eq

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC.K CompPoly IsDedekindDomain
open Risch.GC hiding fibre_complete hk intValuation_eq ord
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {C : Curve K} [hC : Fact (Irreducible C.toPolyK)]

omit [Fact (∀ c : K, c′ = 0)] in
/-- Every height-one prime of `O` lies over a monic irreducible `π`. -/
lemma exists_under (P : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∃ π : (Poly K), π.leadingCoeff = 1 ∧ Irreducible (tp π) ∧ P.asIdeal.LiesOver (Ideal.span {tp π}) := by
  classical
  set p := Ideal.under K[X] P.asIdeal
  have hp0 : p ≠ ⊥ := Ideal.under_ne_bot K[X] P.ne_bot
  have hpP : p.IsPrime := Ideal.IsPrime.under K[X] P.asIdeal
  set g := Submodule.IsPrincipal.generator p
  have hpg : p = Ideal.span {g} := (Ideal.span_singleton_generator p).symm
  have hg0 : g ≠ 0 := fun h => hp0 (by rw [hpg, h, Ideal.span_singleton_eq_bot.2 rfl])
  have hgP : Prime g := (Ideal.span_singleton_prime hg0).1 (hpg ▸ hpP)
  set g' := g * Polynomial.C g.leadingCoeff⁻¹
  have hu : IsUnit (Polynomial.C g.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hg0)))
  have hspan : Ideal.span {g'} = p := by rw [hpg, Ideal.span_singleton_mul_right_unit hu]
  have hirr : Irreducible g' := (irreducible_mul_isUnit hu).2 hgP.irreducible
  set π : (Poly K) := CPolynomial.ringEquiv.symm g'
  have hπ : tp π = g' := by
    rw [← CPolynomial.ringEquiv_apply]; exact RingEquiv.apply_symm_apply _ _
  refine ⟨π, ?_, hπ ▸ hirr, ?_⟩
  · rw [CPolynomial.leadingCoeff_toPoly, hπ]; exact Polynomial.monic_mul_leadingCoeff_inv hg0
  · exact ⟨by rw [hπ, hspan]⟩

section ValEq

variable {L : Type} [Field L] (ε : FF C →+* LaurentSeries L) (P : HeightOneSpectrum (Risch.GC.K.OC C))
  (hPV : Risch.GC.K.IsPlaceValuation C ε P.asIdeal) (hint : ∀ r : Risch.GC.K.OC C, 0 ≤ (ε r.1).order)
include hPV hint

omit [Fact (∀ c : K, c′ = 0)] in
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

omit [Fact (∀ c : K, c′ = 0)] in
/-- A place of a checked fibre passes `checkPlaceK`; its `e ≥ 1`, `μ` is irreducible, `c` is a unit. -/
lemma place_facts {W : Type} [Inhabited W] (S : Risch.AlgC.IrrCertSystem K W) (B : OrderBasis K)
    (fw : Risch.GC.K.FibreWK K W) (h : Risch.GC.K.checkFibreK S C B fw = true)
    (w : Risch.GC.K.PlaceWK K W) (hw : w ∈ fw.places) :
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
local instance instFactMonicC3v (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

end Risch.GK.C3
