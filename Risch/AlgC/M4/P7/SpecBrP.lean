import Risch.G5.RedSheets
import Risch.G5.RedRecentre
import Risch.AlgC.M4.P6.Ord
import Risch.AlgC.M4.P6.BranchH

/-!
# ADR 0062 P7 (A3, step 1): the one-sided bound at a point of a branch over `𝒪_r`

Over a complete `IntSub S` (K6's `𝒪_r`), let `Y ∈ S⟦t⟧` be a branch of `F(c + t, Y) = 0` with `F_y(c, Y(0))` a unit,
`g = a(c + t, Y)`, and `Z` distinguished dividing `g`. If `(X − β)^μ ∣ Z` (`μ ≥ 1`), then at the point
`(c + β, Y(β))` of `F = 0` over `𝕂` the order of `a` is at least `μ` (`ordAff_ge_of_dvd`).

This is milestone 2's `ordK_ge_of_dvd` on a plane curve: evaluate at `β + t` in `𝕂⟦t⟧⧸(t^μ)` (`evS`); the image of `Y`
and the branch `brY` at the point are simple roots of `F(c + β + t, ·)` with the same constant term, so they agree
modulo `t^μ` (`root_unique_mod`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Risch.JacK Risch.JacK.Unram Risch.G5 Risch.AlgC.M4

/-- **Simple roots are unique modulo any ideal**: two roots of `f` modulo `I` with the same constant term `η`, at which
`f'` has a nonzero constant term, agree modulo `I`. -/
lemma root_unique_mod {E : Type*} [Field E] (I : Ideal (PowerSeries E)) (f : (PowerSeries E)[X])
    (u v : PowerSeries E) (hu : Ideal.Quotient.mk I (f.eval u) = 0) (hv : Ideal.Quotient.mk I (f.eval v) = 0)
    (h0 : PowerSeries.constantCoeff u = PowerSeries.constantCoeff v)
    (hd : PowerSeries.constantCoeff (f.derivative.eval v) ≠ 0) :
    Ideal.Quotient.mk I u = Ideal.Quotient.mk I v := by
  obtain ⟨k, hk⟩ := f.binomExpansion v (u - v)
  rw [add_sub_cancel] at hk
  have hfac : f.eval u - f.eval v = (u - v) * (f.derivative.eval v + k * (u - v)) := by rw [hk]; ring
  have hc : PowerSeries.constantCoeff (f.derivative.eval v + k * (u - v)) ≠ 0 := by
    rw [map_add, map_mul, map_sub, h0, sub_self, mul_zero, add_zero]; exact hd
  have hunit : IsUnit (Ideal.Quotient.mk I (f.derivative.eval v + k * (u - v))) :=
    (PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit hc)).map _
  have h2 : Ideal.Quotient.mk I (u - v) * Ideal.Quotient.mk I (f.derivative.eval v + k * (u - v)) = 0 := by
    rw [← map_mul, ← hfac, map_sub, hu, hv, sub_self]
  rw [← sub_eq_zero, ← map_sub]
  exact (hunit.mul_left_eq_zero).1 h2

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- A polynomial composed with `X + ξ`, as a power series. -/
lemma coe_comp_X_add_C (q : 𝕂[X]) (ξ : 𝕂) :
    ((q.comp (X + C ξ) : 𝕂[X]) : PowerSeries 𝕂) = q.eval₂ PowerSeries.C (PowerSeries.C ξ + PowerSeries.X) := by
  rw [comp, ← Polynomial.coeToPowerSeries.ringHom_apply, hom_eval₂]
  congr 1
  · ext a; simp
  · simp [add_comm]

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

/-- A ring map out of `S⟦t⟧` applied to `Q(c + t, Y)`. -/
lemma hom_eval_shS {B : Type*} [CommRing B] (φ : PowerSeries S →+* B) (c : S) (Q : S[X][X]) (Y : PowerSeries S) :
    φ ((Q.map (shSRH c)).eval Y) = (Q.map (φ.comp (shSRH c))).eval (φ Y) := by
  rw [eval_map, eval_map, hom_eval₂]

variable (hS : IntSub S)

/-- `evAtS` on `q(c + t)`. -/
lemma evAtS_shS (Z : S[X]) (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) (β : 𝕂) (hβ : aeval β Z = 0)
    (c : S) (q : S[X]) : evAtS Z hZ β hβ (shSRH c q) = (q.map S.subtype).eval (β + c) := by
  rw [shSRH_apply, shS, evAtS_coe, aeval_def, eval₂_eq_eval_map, map_comp, eval_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C]
  rfl

/-- `evAtS` on `Q(c + t, Y)`: the value of `Q` at the point `(β + c, Y(β))`. -/
lemma evAtS_eval_shS (Z : S[X]) (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) (β : 𝕂)
    (hβ : aeval β Z = 0) (c : S) (Q : S[X][X]) (Y : PowerSeries S) :
    evAtS Z hZ β hβ ((Q.map (shSRH c)).eval Y) =
      evalAt (Q.map (mapRingHom S.subtype)) (β + c) (evAtS Z hZ β hβ Y) := by
  have h := hom_eval_shS (evAtS Z hZ β hβ : PowerSeries S →+* 𝕂) c Q Y
  rw [RingHom.coe_coe] at h
  rw [h, evalAt, Polynomial.map_map]
  congr 2
  ext q
  · simp only [RingHom.comp_apply, RingHom.coe_coe, evAtS_shS, coe_mapRingHom, coe_evalRingHom]
  · simp only [RingHom.comp_apply, RingHom.coe_coe, evAtS_shS, coe_mapRingHom, coe_evalRingHom]

include hS in
/-- **The point of the branch at a root `β`** is on the curve, with `F_y ≠ 0`, integral and reducing like `(c, Y(0))`. -/
theorem branch_pt (F : S[X][X]) (c : S) (Y : PowerSeries S) (hY : (F.map (shSRH c)).IsRoot Y)
    (hYu : IsUnit (PowerSeries.constantCoeff ((F.derivative.map (shSRH c)).eval Y)))
    (Z : S[X]) (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) (β : 𝕂) (hβ : aeval β Z = 0)
    (hβ1 : ‖β‖ < 1) (hdeg : 1 ≤ Z.natDegree) :
    evalAt (F.map (mapRingHom S.subtype)) (β + c) (evAtS Z hZ β hβ Y) = 0 ∧
      evalAt (derivative (F.map (mapRingHom S.subtype))) (β + c) (evAtS Z hZ β hβ Y) ≠ 0 ∧
      ‖evAtS Z hZ β hβ Y‖ ≤ 1 ∧ rd (evAtS Z hZ β hβ Y) = rd ((PowerSeries.constantCoeff Y : S) : 𝕂) := by
  obtain ⟨h1, h2⟩ := evAtS_integral hZ hβ hS hβ1 hdeg Y
  refine ⟨?_, ?_, h1, h2⟩
  · rw [← evAtS_eval_shS, hY.eq_zero, map_zero]
  · rw [derivative_map, ← evAtS_eval_shS]
    obtain ⟨h3, h4⟩ := evAtS_integral hZ hβ hS hβ1 hdeg ((F.derivative.map (shSRH c)).eval Y)
    intro h0
    have hn := (hS.isUnit_iff _).1 hYu
    have hz : rd (((PowerSeries.constantCoeff ((F.derivative.map (shSRH c)).eval Y)) : S) : 𝕂) = 0 := by
      rw [← h4, h0]; exact (rd_eq_zero_iff (by rw [norm_zero]; exact zero_le_one)).2 (by rw [norm_zero]; exact zero_lt_one)
    rw [rd_eq_zero_iff hn.le, hn] at hz
    exact lt_irrefl _ hz

include hS in
/-- **The one-sided bound at a point of the branch.** -/
theorem ordAff_ge_of_dvd (F a : S[X][X]) (c : S) (Y : PowerSeries S) (hY : (F.map (shSRH c)).IsRoot Y)
    (hYu : IsUnit (PowerSeries.constantCoeff ((F.derivative.map (shSRH c)).eval Y)))
    (Z : S[X]) (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    (hdvd : (Z : PowerSeries S) ∣ (a.map (shSRH c)).eval Y)
    (β : 𝕂) (μ : ℕ) (hμ1 : 1 ≤ μ) (hμ : (X - C β) ^ μ ∣ Z.map S.subtype) (hβ : aeval β Z = 0) :
    (μ : ℕ∞) ≤ P6.ordAff (F.map (mapRingHom S.subtype)) (a.map (mapRingHom S.subtype)) (β + c)
      (evAtS Z hZ β hβ Y) := by
  set I := tPow (p := p) μ
  set F' := F.map (mapRingHom S.subtype)
  set a' := a.map (mapRingHom S.subtype)
  set ξ : 𝕂 := β + c
  set η := evAtS Z hZ β hβ Y
  set G : 𝕂[X] := C β + X
  set aI : PowerSeries 𝕂 ⧸ I := Ideal.Quotient.mk I (G : PowerSeries 𝕂)
  have hXG : (X - C β).comp G = X := by simp [G]
  have ha : aeval aI Z = 0 := by
    rw [aeval_mk_coe_S, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨q, hq⟩ := hμ
    rw [hq, mul_comp, pow_comp, hXG, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    exact dvd_mul_right _ _
  set E := evS Z hZ aI ha
  have hβ1 : ‖β‖ < 1 := norm_lt_one_of_root_dist_gen (fun x hx => (hS.mem_max x).1 hx) hZ
    (by rw [← eval₂_eq_eval_map]; exact hβ)
  have hdeg : 1 ≤ Z.natDegree := by
    have hne : Z.map S.subtype ≠ 0 := (hZ.monic.map _).ne_zero
    have := natDegree_le_of_dvd hμ hne
    rw [natDegree_pow, natDegree_X_sub_C, mul_one, hZ.monic.natDegree_map] at this
    omega
  obtain ⟨hon, hFy, -, -⟩ := branch_pt hS F c Y hY hYu Z hZ β hβ hβ1 hdeg
  -- `E` on `q(c + t)`
  set ψ : S[X] →+* PowerSeries 𝕂 :=
    (eval₂RingHom PowerSeries.C (PowerSeries.C ξ + PowerSeries.X)).comp (mapRingHom S.subtype)
  have hEsh : (E : PowerSeries S →+* PowerSeries 𝕂 ⧸ I).comp (shSRH c) = (Ideal.Quotient.mk I).comp ψ := by
    refine RingHom.ext fun q => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, shSRH_apply, shS, evS_coe, aeval_mk_coe_S, map_comp,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, comp_X_add_C_comp, coe_comp_X_add_C]
    rfl
  have hEQ : ∀ Q : S[X][X], ∀ Yt : PowerSeries 𝕂, E Y = Ideal.Quotient.mk I Yt →
      E ((Q.map (shSRH c)).eval Y) =
        Ideal.Quotient.mk I ((P6.shiftX (Q.map (mapRingHom S.subtype)) ξ).eval Yt) := fun Q Yt hYt => by
    have h := hom_eval_shS (E : PowerSeries S →+* PowerSeries 𝕂 ⧸ I) c Q Y
    rw [RingHom.coe_coe] at h
    rw [h, hEsh, ← Polynomial.map_map, hYt, eval_map, eval₂_hom, P6.shiftX, Polynomial.map_map]
  obtain ⟨Yt, hYt⟩ := Ideal.Quotient.mk_surjective (E Y)
  -- the constant term of `Yt` is `η`
  have hcc : ccT (S := S) μ hμ1 (E Y) = η := by
    rw [evS_comp Z hZ (ccT μ hμ1) aI ha Y]
    exact congrFun (congrArg DFunLike.coe (evS_congr Z hZ (by
      show PowerSeries.constantCoeff (G : PowerSeries 𝕂) = β
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
      simp [G]) _ hβ)) Y
  have hYt0 : PowerSeries.constantCoeff Yt = η := by rw [← hcc, ← hYt]; rfl
  -- `Yt` is a root modulo `t^μ`, and so is the branch at the point
  have hroot : Ideal.Quotient.mk I ((P6.shiftX F' ξ).eval Yt) = 0 := by
    rw [← hEQ F Yt hYt.symm, hY.eq_zero, map_zero]
  obtain ⟨hbr, hbr0⟩ := P6.brY_spec F' ξ η hon hFy
  have hd : PowerSeries.constantCoeff ((P6.shiftX F' ξ).derivative.eval (P6.brY F' ξ η)) ≠ 0 := by
    rw [P6.cc_evalP, ← derivative_map, P6.shiftX_cc, hbr0, derivative_map]
    exact hFy
  have huniq := root_unique_mod I (P6.shiftX F' ξ) Yt (P6.brY F' ξ η) hroot
    (by rw [hbr.eq_zero, map_zero]) (by rw [hYt0, hbr0]) hd
  -- `g` vanishes there
  have hg0 : E ((a.map (shSRH c)).eval Y) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, evS_coe, ha, zero_mul]
  rw [hEQ a Yt hYt.symm, ← eval₂_hom, ← eval_map, huniq, eval_map, eval₂_hom, mk_tPow_eq_zero_iff] at hg0
  have hpar : P6.parP F' ξ η = (PowerSeries.C ξ + PowerSeries.X, P6.brY F' ξ η) := by
    rw [P6.parP, if_pos hFy]
  rw [P6.ordAff, hpar]
  exact PowerSeries.nat_le_order _ μ hg0

end Risch.AlgC.M4.P7
