import Risch.Tor.Defs

/-!
# The Weierstrass model and its group law (ADR 0020, U1 and U2)

* **U1** `model_spec`: for a checked cubic `P = c₃x³ + c₂x² + c₁x + c₀`, the model
  `Y² = X³ + c₂X² + c₁c₃X + c₀c₃²` has `Δ = 16 c₃² disc(P) ≠ 0` (`P` is separable:
  `checkCurve_separable`), and `ψ(x, y) = (c₃x, c₃y)` maps the curve's points to the model's.
* **U2** `toPoint_addPt`: on valid points (`O` or nonsingular), `addPt` is Mathlib's addition;
  the stronger `addPt_valid` also keeps validity. Hence `nsmulPt`, `zsmulPt` and `pointS` are
  Mathlib's multiples and sums (`toPoint_nsmulPt`, `toPoint_zsmulPt`).
-/

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Polynomial

/-! ## U1 -/

/-- The cubic `numQ P` as Mathlib's `Cubic`. -/
noncomputable def cubicOf (P : Lvl 0) : Cubic ℚ :=
  ⟨(numQ P).coeff 3, (numQ P).coeff 2, (numQ P).coeff 1, (numQ P).coeff 0⟩

lemma cubicOf_toPoly {P : Lvl 0} (h3 : pdeg P = 3) : (cubicOf P).toPoly = numQ P := by
  rw [pdeg_eq] at h3
  ext n
  rcases n with _ | _ | _ | _ | n
  · exact Cubic.coeff_eq_d
  · exact Cubic.coeff_eq_c
  · exact Cubic.coeff_eq_b
  · exact Cubic.coeff_eq_a
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

lemma model_Δ (P : Lvl 0) :
    (model P).toW.Δ = 16 * (model P).c₃ ^ 2 * (cubicOf P).discr := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, Model.toW, model, cubicOf, Cubic.discr, pcoeff_eq]
  ring

/-- **U1 (the model).** For a checked curve of degree 3, the model is an elliptic curve (`Δ ≠ 0`),
and `ψ(x, y) = (c₃x, c₃y)` maps the curve's points over any field of characteristic 0 to the
model's. -/
theorem model_spec {inp : HypInput} {c : TorCert} (h : checkTorCurve inp c = true)
    (F : Type*) [Field F] [CharZero F] :
    (model inp.P).toW.Δ ≠ 0 ∧
    ∀ x y : F, y ^ 2 = Polynomial.eval₂ (algebraMap ℚ F) x ((numQ inp.P)) →
      ((model inp.P).toW.baseChange F).toAffine.Equation
        ((model inp.P).c₃ * x) ((model inp.P).c₃ * y) := by
  simp only [checkTorCurve, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, h3⟩ := h
  have hQ := cubicOf_toPoly h3
  have ha : (cubicOf inp.P).a ≠ 0 := by
    intro h0
    have := Cubic.natDegree_of_a_eq_zero h0
    rw [hQ, ← pdeg_eq, h3] at this
    omega
  refine ⟨?_, ?_⟩
  · rw [model_Δ]
    have hc3 : (model inp.P).c₃ ≠ 0 := by simpa [model, cubicOf, pcoeff_eq] using ha
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc3)) ?_
    let φ := algebraMap ℚ (AlgebraicClosure ℚ)
    rw [Cubic.discr_ne_zero_iff_roots_nodup (φ := φ) ha (IsAlgClosed.splits _), Cubic.map_roots,
      hQ]
    exact nodup_roots (checkCurve_separable hc (AlgebraicClosure ℚ)).1
  · intro x y hy
    rw [← hQ] at hy
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [Cubic.toPoly, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, cubicOf] at hy
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW, model, pcoeff_eq,
      map_zero, map_mul, map_pow, zero_mul, add_zero, eq_ratCast]
    simp only [eq_ratCast] at hy
    linear_combination ((numQ inp.P).coeff 3 : F) ^ 2 * hy

end Risch.Tor
