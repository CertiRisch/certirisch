import Risch.GK.C3.Val
import Risch.GK.C2.FibreProdNF

/-!
# ADR 0065 GK group 3 (over a constant field `K`): C3-S3, Trager's Lemma [2] at every prime of `O`

Ported from `Risch/GC/C3/Val.lean` (`val_deriv_core`, `val_deriv`; ADR 0065 §28.49–§28.52, route R), over `K` with
`ClassCBase K` and `PresComplete K`: the expansion at a prime `P` over `(π)` comes from the generic `fibreC2` (the run's
services: `F = ClassCBase.fs`, its certificate system `F.toIrrCert`, `FD = factorSystemNF`), `checkFibre_fibreC2`
and `fibre_complete`; Round 2's basis from `round2_total` (already generic). Same proof otherwise; the expansion's
`K`-part is the 4th field of `IsExpansion`. Reused generic twins: `order_dXs`, `order_eps_deriv(_ge)` (GK),
`exists_ps_of_integral`, `eps_poly`, `ord_ofPS_nonneg`. The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding exists_under intValuation_eq place_facts valuation_eq val_deriv_core val_deriv
  order_eps_deriv order_eps_deriv_ge

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.AlgCK.ClassCBase K] [Risch.AlgCK.PresComplete K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial Risch.GC.K CompPoly IsDedekindDomain
open Risch.GC hiding fibre_complete hk intValuation_eq ord
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {C : Curve K} [hC : Fact (Irreducible C.toPolyK)]

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3vd (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-- **Lemma [2] and its inequality at every prime of `O`** (valuation form; D-C3-2). -/
theorem val_deriv_core (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (P : HeightOneSpectrum (Risch.GC.K.OC C))
    (z : FF C) (hz : z ≠ 0) :
    HeightOneSpectrum.valuation (FF C) P (z′) ≤
        HeightOneSpectrum.valuation (FF C) P z * WithZero.exp ((P.asIdeal.ramificationIdx K[X] : ℕ) : ℤ) ∧
      (HeightOneSpectrum.valuation (FF C) P z ≠ 1 →
        HeightOneSpectrum.valuation (FF C) P (z′) =
          HeightOneSpectrum.valuation (FF C) P z * WithZero.exp ((P.asIdeal.ramificationIdx K[X] : ℕ) : ℤ)) := by
  classical
  obtain ⟨π, hπm, hπi, hLO⟩ := exists_under P
  obtain ⟨B, mc, -, hB⟩ := Risch.GC.R2.round2_total hn hl
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C hC.out hn hl)
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  set F := Risch.AlgCK.ClassCBase.fs (K₀ := K)
  set S := F.toIrrCert
  set FD := Risch.AlgC.F2.factorSystemNF
  set fw := Risch.GK.C2.fibreC2 F FD S C B mc π
  have hfw := Risch.GK.C2.checkFibre_fibreC2 F FD S hB hmax hspan π hπm hπi
  have hfπ : fw.π = π := Risch.GK.C2.fibreC2_π F FD S C B mc π
  obtain ⟨Pf, -, hexp, hfacts, hcover⟩ := Risch.GC.K.fibre_complete (S := S) C B mc hB fw hfw
  obtain ⟨i, hi⟩ := hcover P.asIdeal P.isPrime (by rw [hfπ]; exact hLO)
  obtain ⟨ε, hIE, hPV⟩ := hexp i
  rw [← hi] at hPV
  have heP : P.asIdeal.ramificationIdx K[X] = (fw.places.get i).e := by rw [hi]; exact (hfacts i).2.2.1
  obtain ⟨he, hμ, hc0⟩ := place_facts S B fw hfw (fw.places.get i) (List.get_mem _ _)
  haveI : Fact (Irreducible (tp (fw.places.get i).μ)) := ⟨hμ⟩
  haveI : CharZero (AdjoinRoot (tp (fw.places.get i).μ)) := charZero_of_injective_algebraMap (algebraMap K _).injective
  set Xs : PowerSeries (AdjoinRoot (tp (fw.places.get i).μ)) :=
    PowerSeries.C (AdjoinRoot.mk _ (tp (fw.places.get i).α)) + PowerSeries.C (AdjoinRoot.mk _ (tp (fw.places.get i).c)) * PowerSeries.X ^ (fw.places.get i).e
  obtain ⟨hx, -, -, hK⟩ := hIE
  have hεx : ε (xF C) = ofPS _ Xs := by rw [hx]; rfl
  have hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K (AdjoinRoot (tp (fw.places.get i).μ)) a) :=
    fun a => by simpa only [RingEquiv.refl_apply] using hK a
  have hρ : ∀ a, ε (algebraMap K[X] (FF C) a) = ofPS _ ((Polynomial.aeval Xs).toRingHom a) := fun a =>
    Risch.GC.C2.eps_poly ε Xs hεx hεK a
  obtain ⟨Ys, hεy⟩ := Risch.GC.K.exists_ps_of_integral ε _ hρ (Risch.GC.K.isIntegral_yF C)
  have hint : ∀ r : Risch.GC.K.OC C, 0 ≤ (ε r.1).order := fun r => by
    obtain ⟨s, hs⟩ := Risch.GC.K.exists_ps_of_integral ε _ hρ r.2
    rw [hs]; exact Risch.GC.C3.ord_ofPS_nonneg s
  have hXo := Risch.GC.C3.order_dXs (AdjoinRoot.mk _ (tp (fw.places.get i).α))
    (AdjoinRoot.mk _ (tp (fw.places.get i).c)) hc0 (fw.places.get i).e he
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
        WithZero.coe (Multiplicative.ofAdd (P.asIdeal.ramificationIdx (Polynomial K) : ℤ)) :=
  (val_deriv_core hn hl P z hz0).2 hz

end Risch.GK.C3
