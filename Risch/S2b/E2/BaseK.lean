import Risch.S2b.E2.ModelSpec
import Risch.S2b.E2.WeakNormModel
import Risch.P11b.Spec.BaseLevel

/-!
# ADR 0051 (S2b), stage E2-d1: the base level `K₀(x)` over `K₀` (`belowBaseK`)

`belowBaseK_spec`, the `K₀` copy of `Risch.P11b.belowBase_spec`: `belowBaseK ops0` meets
`BelowSpecK` at the base, in the model `C(x)` along `κ`. It uses
* `baseParamXK_spans` (`baseParamX_spans` generalized in place over `Frac K₀`; ℚ's statement is
  unchanged and now its instance), for a reader complete on rationals (the integer bound of
  p.228 is read);
* `wn_model_baseK` (E2-c) for lawful `ops0`.
-/

namespace Risch.S2b

open Polynomial Risch Risch.S2 Risch.Exp Risch.Run Risch.Rde Risch.P11b
open CompPoly (CPolynomial)
open scoped Differential

universe u

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

set_option maxHeartbeats 1600000 in
/-- **The base level over `K₀`** (`belowBase_spec`): `belowBaseK ops0` meets `BelowSpecK` for
lawful `ops0` and a reader of `K₀` complete on rationals. -/
theorem belowBaseK_spec (ops0 : ExpOps K₀ K₀)
    (hl : letI : Differential K₀ := ⟨0⟩; WN.OpsLawful ops0 (RingHom.id K₀))
    (hrat : ∀ q : ℚ, ToRat.toRat? (q : K₀) = some q)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) :
    BelowSpecK (TowerK.base : TowerK K₀ 0) C κ (belowBaseK ops0) := by
  classical
  intro f M g a qs h
  letI : Differential C := ⟨0⟩
  letI : Differential K₀ := ⟨0⟩
  letI : Differential (Frac K₀) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  letI : Differential (RatFunc C) :=
    ⟨monomialDerivation (algebraMap C[X] (RatFunc C) (Polynomial.C 1))⟩
  have hD : ∀ x : K₀, κ x′ = (κ x)′ := fun x => by
    show κ 0 = 0; exact map_zero _
  have hψD : ∀ z : Frac K₀, psiF κ (z′) = (psiF κ z)′ :=
    fun z => by rw [show z′ = Frac.derivation (CPolynomial.C 1) z from rfl,
      psiF_derivG _ hD _ z, pm_C, map_one]; rfl
  suffices H : (ParamRdeAns.map (psiF κ) a).Check (psiF κ f) (fun i => psiF κ (g i)) ∧
      ((∀ q ∈ qs, ¬ q.HoldsK) →
        (ParamRdeAns.map (psiF κ) a).Spans (psiF κ f) (fun i => psiF κ (g i))) by
    have hMD : MDK C κ (TowerK.base : TowerK K₀ 0) =
        monomialDerivation (algebraMap C[X] (RatFunc C) (Polynomial.C 1)) := by
      show monomialDerivation (1 : RatFunc C) = _
      rw [map_one, map_one]
    rw [hMD]
    exact H
  have hP : baseParamWK ops0 f g = some a := by
    obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hae
    rw [← hae.1]; exact ha'
  unfold baseParamWK at hP
  obtain ⟨⟨a', u⟩, hv, ha'⟩ := Option.map_eq_some_iff.mp hP
  simp only at ha'
  subst ha'
  set q := (weakNormWitGK ops0 (CPolynomial.C (1 : K₀)) (splitWit (CPolynomial.C 1)) f).1
    with hqdef
  have hpsiP : ∀ p : Poly K₀, psiF κ (ofP p) = algebraMap C[X] (RatFunc C) (pm κ p) :=
    fun p => by rw [ofP, psiF_mk, rm_ofPoly]
  have hwnq : IsWeaklyNormalized (Polynomial.C 1)
      (psiF κ (ofL0K f - ofP (Poly.polyDM (CPolynomial.C 1) q) / ofP q)) :=
    wn_model_baseK C κ ops0 hl f
  have hx := viaWeak_some (K := K₀) (Q := Unit) (CPolynomial.C 1) q
    (fun f' _ g' => (baseParamXK f' g').map fun a => (a, [])) f g a' u hv
  dsimp only at hx
  obtain ⟨hq0, hcase⟩ := hx
  rcases hcase with ⟨hq1, hP1⟩ | ⟨hq1, a₀, hinner, ha, hchk⟩
  · obtain ⟨a1, hb1, hae⟩ := Option.map_eq_some_iff.mp hP1
    simp only [Prod.mk.injEq] at hae
    obtain ⟨rfl, -⟩ := hae
    have hwn : IsWeaklyNormalized (Polynomial.C 1) (psiF κ f) := by
      have hz : ofP (0 : Poly K₀) / ofP 1 = (0 : Frac K₀) := by
        apply Frac.toRF_injective
        rw [Frac.toRF_div, toRF_ofP, toRF_ofP]
        simp
      rw [hq1, polyDM_one, hz, sub_zero] at hwnq
      exact hwnq
    obtain ⟨-, -, -, hc1⟩ := baseParamXK_eq_some f g _ hb1
    exact ⟨(ParamRdeAns.check_map_iff _ hψD _ _ _).mpr ((ansCheckX_iff _ _ _).mp hc1),
      fun _ => baseParamXK_spans (k := C) hrat κ f g _ hb1 hwn⟩
  · have hb1 : baseParamXK (ofL0K f - Frac.derivation (CPolynomial.C 1) (Run.ofP q) / Run.ofP q)
        (fun i => (Run.ofP q : Frac K₀) * ofL0K (g i)) = some a₀ := by
      obtain ⟨a1, hb1, hae⟩ := Option.map_eq_some_iff.mp hinner
      simp only [Prod.mk.injEq] at hae
      exact hae.1 ▸ hb1
    refine ⟨(ParamRdeAns.check_map_iff _ hψD _ _ _).mpr ((ansCheckX_iff _ _ _).mp hchk),
      fun _ => ?_⟩
    subst ha
    have hqf : psiF κ (Run.ofP q : Frac K₀) ≠ 0 := (_root_.map_ne_zero _).mpr hq0
    have hwn : IsWeaklyNormalized (Polynomial.C 1) (psiF κ
        (ofL0K f - Frac.derivation (CPolynomial.C 1) (Run.ofP q) / (Run.ofP q : Frac K₀))) := by
      have e : psiF κ (ofL0K f - Frac.derivation (CPolynomial.C 1) (Run.ofP q) /
          (Run.ofP q : Frac K₀)) = psiF κ (ofL0K f - ofP (Poly.polyDM (CPolynomial.C 1) q) / ofP q) := by
        rw [map_sub, map_sub, map_div₀, map_div₀]
        congr 2
        rw [show Frac.derivation (CPolynomial.C 1) (ofP q) = (ofP q : Frac K₀)′ from rfl, hψD,
          hpsiP, hpsiP, pm_polyDM _ hD, ← monomialDerivation_algebraMap_eq_implicitDeriv, pm_C,
          map_one]
        rfl
      rw [e]; exact hwnq
    have hsp := baseParamXK_spans (k := C) hrat κ _ _ a₀ hb1 hwn
    have e1 : psiF κ (ofL0K f - Frac.derivation (CPolynomial.C 1) (Run.ofP q) /
        (Run.ofP q : Frac K₀)) = psiF κ f -
          (psiF κ (Run.ofP q : Frac K₀))′ / psiF κ (Run.ofP q) := by
      rw [map_sub, map_div₀]
      congr 2
      exact hψD _
    have e2 : (fun i => psiF κ ((Run.ofP q : Frac K₀) * ofL0K (g i))) =
        fun i => psiF κ (Run.ofP q : Frac K₀) * psiF κ (g i) :=
      funext fun i => by rw [map_mul]; rfl
    rw [e1, e2] at hsp
    have hdq := spans_divQ (psiF κ f) (fun i => psiF κ (g i))
      (psiF κ (Run.ofP q : Frac K₀)) hqf _ hsp
    have hmap : ParamRdeAns.map (psiF κ) ⟨a₀.r, fun j => a₀.f j /
        (Run.ofP q : Frac K₀), a₀.s, a₀.A, fun l => a₀.W l / (Run.ofP q : Frac K₀)⟩ =
        divQ (psiF κ (Run.ofP q : Frac K₀)) (ParamRdeAns.map (psiF κ) a₀) := by
      simp only [ParamRdeAns.map, divQ, map_div₀]
    rw [hmap]
    exact hdq

end Risch.S2b
