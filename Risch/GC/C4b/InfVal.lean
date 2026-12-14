import Risch.GC.C4b.InfBound
import Risch.GC.C4.ResDiv

/-!
# ADR 0065 C4b-S2 at infinity: the valuations through expansions

* `inf_place_series`: at every infinite place `p` there is `ψ = ε ∘ φ : FF C → L((s))` (C2's witness on `C.atInf`)
  with `v_p(z) = exp(−ord ψ(z))` for `z ≠ 0`, and `ord ψ(x) = −e` (`e ≥ 1`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4b

open Polynomial CompPoly Risch.GC Risch.GC.C2 Risch.GC.C4 IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- **The places at infinity as Laurent maps.** -/
theorem inf_place_series (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (p : Risch.GC.K.InfPlace C) :
    ∃ (μ : PQ) (_ : Fact (Irreducible (tp μ))) (e : ℕ) (ψ : FF C →+* LaurentSeries (AdjoinRoot (tp μ))),
      1 ≤ e ∧ (ψ (xF C)).order = -(e : ℤ) ∧
      ∀ z : FF C, z ≠ 0 → Risch.GC.K.Place.val C (.inr p) z = WithZero.exp (-(ψ z).order) := by
  classical
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf C hl (Fact.out)⟩
  obtain ⟨B, mc, -, hB⟩ := Risch.GC.R2.round2_total hn hl
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C (Fact.out) hn hl)
  obtain ⟨Bi, mci, -, hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf (Fact.out) hn (Risch.GC.R2.atInf_low_length C))
  have hmax : Risch.GC.K.BasisFacts C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  set fw := fibreC2 F S C.atInf Bi mci pX
  have hfw : Risch.GC.K.checkFibreK S C.atInf Bi fw = true := checkFibre_fibreC2 F S hBi hmaxI hspanI pX
    (by simp [pX])
    (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  have hπ : fw.π = Risch.GC.pXK := fibreC2_π F S C.atInf Bi mci pX
  have hs : Risch.GC.K.SuppFacts S C B mc Bi mci ⟨[], fw⟩ :=
    ⟨hmax, Risch.GC.K.span_eq_integralClosure C B mc hB, hmaxI, fun _ h => absurd h (List.not_mem_nil),
      hfw, hπ, fun i j hi => absurd hi (by simp)⟩
  obtain ⟨i, hi, hPl⟩ := Risch.GC.K.inf_listed_of C hs p
  set wi := fw.places.get ⟨i, hi⟩ with hwi
  obtain ⟨w, ε, hε, hv, huniq, hbr⟩ := Risch.GC.K.val_bridge_inf_of C Bi mci hmaxI fw hπ hfw ⟨i, hi⟩
  have hpw : p = w := (huniq p).1 hPl
  subst hpw
  have pc : Risch.GC.K.PlaceCheck S C.atInf Bi fw.π wi :=
    Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfw).1 _ (List.get_mem _ _))
  have hirr : Irreducible (tp wi.μ) := Risch.GC.irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  haveI : Fact (Irreducible (tp wi.μ)) := ⟨hirr⟩
  rw [hπ] at pc
  set ψ : FF C →+* LaurentSeries (AdjoinRoot (tp wi.μ)) := ε.comp (Risch.GC.K.phiInf C : FF C →+* FF C.atInf)
  have ht := Risch.GC.K.orderTop_t hε pc
  have hεt : ε (xF C.atInf) ≠ 0 := (map_ne_zero ε).2 (Risch.GC.K.xF_ne_zero C.atInf)
  have hord_t : (ε (xF C.atInf)).order = wi.e := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hεt
    rw [ht] at this; exact_mod_cast this
  refine ⟨wi.μ, ⟨hirr⟩, wi.e, ψ, pc.e_pos, ?_, fun z hz => ?_⟩
  · have hψx : ψ (xF C) = (ε (xF C.atInf))⁻¹ := by
      simp only [ψ, RingHom.comp_apply, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_xF, map_inv₀]
    have hinv : (ε (xF C.atInf))⁻¹ ≠ 0 := inv_ne_zero hεt
    have hmul := HahnSeries.order_mul hεt hinv
    rw [mul_inv_cancel₀ hεt, HahnSeries.order_one, hord_t] at hmul
    rw [hψx]; omega
  · have hψz : ψ z ≠ 0 := (map_ne_zero ψ).2 hz
    refine Risch.GC.K.val_eq_of_bridge fun k => ?_
    rw [hbr z k]
    have h1 : (ε (Risch.GC.K.phiInf C z)).orderTop = ((ψ z).order : WithTop ℤ) :=
      (HahnSeries.order_eq_orderTop_of_ne_zero hψz).symm
    rw [h1]

end Risch.GC.C4b
