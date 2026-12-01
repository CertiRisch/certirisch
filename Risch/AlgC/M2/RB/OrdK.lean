import Risch.AlgC.M1.OrdRedRed
import Risch.G5.K.RiemTaylor
import Risch.G5.K.RedDefs

/-!
# ADR 0058 part B, B3: M2-D13 `ordRedK`, the order search over `Kᵢ`

`ordRedK R C s m fuel` is milestone 1's lazy search `ordSearch` (`OrdRedComp.lean`) run on the
`𝔽_p`-reduction of the `K`-support through the degree-1 prime `R` (`R.res : K → ZMod p`): every
coefficient `a` the search reads is replaced by the integer lift `liftQ R a` of `R.res a`, which
`ordSearch` reduces back to `R.res a` (`oRedQ_liftQ`). So `ordSearch`'s `𝔽_p` linear algebra is exactly
that of `ordRedK`, and milestone 1's `𝔽_p`-level lemmas (rows, series, kernel) apply unchanged.
(B2's timing proxy had this design.)

* `oRedP_liftP`: the reduced coefficients are `R.res`'s;
* `redP_specK`: on `R`-integral input they agree with part A's `redPolyσ σ₀` (`R.Realizes σ₀`),
  milestone 1's `redP_spec` over `K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.AlgC.M1 Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type}

/-- The integer lift of `R.res a`, as a rational. -/
def liftQ (R : Risch.GC.K.DegOnePrime K) (a : K) : ℚ := ((R.res a).val : ℚ)

/-- Coefficientwise `liftQ`. -/
def liftP (R : Risch.GC.K.DegOnePrime K) (a : Poly K) : PQ :=
  Risch.JacK.ofList ((List.range (a.natDegree + 1)).map fun i => liftQ R (a.coeff i))

/-- The lifted place: the fields `ordSearch` reads (`μ`, `α`, `e`, `ys`). -/
def liftW (R : Risch.GC.K.DegOnePrime K) (w : Risch.GC.K.PlaceWK K W) : PlaceW :=
  { (default : PlaceW) with μ := liftP R w.μ, α := liftP R w.α, e := w.e, ys := w.ys.map (liftP R) }

/-- The lifted fibre. -/
def liftF (R : Risch.GC.K.DegOnePrime K) (fw : Risch.GC.K.FibreWK K W) : FibreW :=
  ⟨liftP R fw.π, fw.places.map (liftW R), []⟩

/-- The lifted support. -/
def liftS (R : Risch.GC.K.DegOnePrime K) (s : Risch.GC.K.WSuppK K W) : WSupp :=
  ⟨s.fins.map (liftF R), liftF R s.inf⟩

/-- **M2-D13 (B3 body; the lead's sign-off with the stage). The order search over `Kᵢ`**:
milestone 1's `ordSearch` from `N = 1` with `fuel` steps on the `R`-reduced data. -/
def ordRedK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (R : Risch.GC.K.DegOnePrime K) (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (fuel : ℕ) : Option ℕ :=
  if h : R.p.Prime then
    haveI : Fact R.p.Prime := ⟨h⟩
    match Risch.GC.K.superF C with
    | none => none
    | some f => ordSearch R.p ⟨C.n, []⟩ (liftP R f) (liftS R s) m 1 fuel
  else none

section Bridge

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

lemma oRedQ_liftQ (a : K) : oRedQ R.p (liftQ R a) = R.res a := by
  have h1 : (liftQ R a).num = ((R.res a).val : ℤ) := by
    rw [liftQ]; exact_mod_cast Rat.num_natCast _
  have h2 : (liftQ R a).den = 1 := by rw [liftQ]; exact Rat.den_natCast _
  rw [oRedQ, h1, h2]
  simp

/-- A realized prime reduces `0` to `0`. -/
lemma res_zero_of_realizes {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀) : R.res 0 = 0 := by
  have h1 : ‖σ₀ 0‖ ≤ 1 := by rw [map_zero, norm_zero]; exact zero_le_one
  have h := hR.res_eq 0 h1
  have hz : (⟨σ₀ 0, h1⟩ : ℤ_[R.p]) = 0 := PadicInt.ext (by simp)
  rw [hz] at h
  rw [← h]
  exact (PadicInt.toZMod (p := R.p)).map_zero

lemma oRedP_liftP_coeff (hR0 : R.res 0 = 0) (a : Poly K) (k : ℕ) :
    (CPolynomial.toPoly (oRedP R.p (liftP R a))).coeff k = R.res (a.coeff k) := by
  have h1 : (CPolynomial.toPoly (oRedP R.p (liftP R a))).coeff k =
      ((List.range ((liftP R a).natDegree + 1)).map fun i => oRedQ R.p ((liftP R a).coeff i)).getD k 0 := by
    unfold oRedP; exact Risch.JacK.tp_ofList _ k
  have hl : ∀ j, (liftP R a).coeff j = liftQ R (a.coeff j) := fun j => by
    rw [CPolynomial.coeff_toPoly]; unfold liftP; rw [Risch.JacK.tp_ofList]
    by_cases hj : j ≤ a.natDegree
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      have : a.coeff j = 0 := by
        rw [CPolynomial.coeff_toPoly]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
      rw [this, liftQ, hR0, ZMod.val_zero, Nat.cast_zero]
  rw [h1]
  by_cases hk : k ≤ (liftP R a).natDegree
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, hl, oRedQ_liftQ]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    have h0 : (liftP R a).coeff k = 0 := by
      rw [CPolynomial.coeff_toPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
    rw [hl, liftQ] at h0
    rw [show a.coeff k = a.coeff k from rfl]
    have : (R.res (a.coeff k)).val = 0 := by exact_mod_cast h0
    rw [ZMod.val_eq_zero] at this
    exact this.symm

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgOK : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

/-- **`redP_spec` over `K`.** -/
lemma redP_specK {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀) (a : Poly K)
    (ha : Risch.GC.K.polyIntK R a = true) :
    (CPolynomial.toPoly (oRedP R.p (liftP R a))).map (algebraMap (ZMod R.p) 𝓀[𝕂]) =
      redPolyσ σ₀ (CPolynomial.toPoly a) := by
  ext k
  rw [coeff_map, oRedP_liftP_coeff R (res_zero_of_realizes R hR), redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map,
    ← CPolynomial.coeff_toPoly]
  by_cases hk : k ≤ a.natDegree
  · have hi : Risch.GC.K.pIntK R (a.coeff k) = true := by
      unfold Risch.GC.K.polyIntK at ha
      simp only [List.all_eq_true, List.mem_range] at ha
      exact ha k (by omega)
    have h1 := (hR.isInt_iff _).1 hi
    rw [rd_algebraMap_of_coeσ σ₀ _ (⟨σ₀ (a.coeff k), h1⟩ : ℤ_[R.p]) rfl, ← hR.res_eq _ h1,
      algebraMap_zmod_eq_zmodK]
    rfl
  · have : a.coeff k = 0 := by
      rw [CPolynomial.coeff_toPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
    rw [this, res_zero_of_realizes R hR, map_zero, map_zero, Risch.G5.rd_zero]

end Bridge

end Risch.AlgC.M2
