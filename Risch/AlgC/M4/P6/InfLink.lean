import Risch.AlgC.M4.P6.PointsP
import Risch.AlgC.M4.P6.OrdMul
import Risch.AlgC.M4.P6.AtInf
import Risch.G5.K.InfBound

/-!
# ADR 0062 P6 (C, the link): the points over a place at infinity

On a curve with `infExp = 1`, a `T`-point over a place `w` at infinity of `C` is the same thing as a `T`-point over
the finite place `w` of `C.atInf` at `t = 0` (`overPlσP_inf_iff`):

`OverPlσP τ C (.inr w) (.inr u) ↔ OverPlσP τ C.atInf (.inl w.1) (.inl (0, u))`.

- The curve conditions agree: `F*(0, ·) = F_n(1, ·)` (`evalAt_Fst_zero`).
- `phiInf` sends `y/x` to `w` (`phiInf_aeval_yx`), so the clause at infinity reads `w(P(w)) < 1 → P^τ(u) = 0`.
- An element `Σ bₖ(t)wᵏ` of `C.atInf`'s prime differs from `Σ bₖ(0)wᵏ` by `t·(integral)`, and `t` lies in `w`'s
  prime (`InfPlace`). A polynomial `P(w)` reduces mod `F*` to such an element with the same value at `(0, u)`, as
  `F*(0, u) = 0`.

So the points over a witnessed place at infinity come from `overPlσP_iff_root` on `C.atInf`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4

namespace Risch.AlgC.M4.P6

section Forms

variable {L : Type} [Field L]

/-- `F*(0, ·) = F_n(1, ·)`. -/
theorem Fst_map_eval_zero (n : ℕ) (F : L[X][X]) : (Fst n F).map (evalRingHom 0) = topF n F := by
  ext j
  rw [coeff_map, Fst, finsetSum_coeff, topF, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  split_ifs
  · rw [coe_evalRingHom, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
  · simp

theorem evalAt_Fst_zero (n : ℕ) (F : L[X][X]) (u : L) : evalAt (Fst n F) 0 u = (topF n F).eval u := by
  rw [evalAt, Fst_map_eval_zero]

end Forms

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {T : Type} [Field T] (τ : K →+* T)

/-- `toFFK` on a polynomial in `y` alone. -/
lemma toFFK_mapC (C : Curve K) [Fact (Irreducible C.toPolyK)] (P : K[X]) :
    toFFK C (AdjoinRoot.mk C.toPoly (P.map Polynomial.C)) = aeval (yF C) P := by
  rw [toFFK, AdjoinRoot.lift_mk, eval₂_map, aeval_def]
  congr 1

/-- `phiInf (P(y/x)) = P(w)` when `infExp = 1`. -/
lemma phiInf_aeval_yx (C : Curve K) [Fact (Irreducible C.toPolyK)] (hE : C.infExp = 1) (P : K[X]) :
    Risch.GC.K.phiInf C (aeval (yF C / xF C) P) = aeval (yF C.atInf) P := by
  have hx : xF C.atInf ≠ 0 := by
    rw [xF]; exact (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF C.atInf)).injective).2 RatFunc.X_ne_zero
  have hyx : Risch.GC.K.phiInf C (yF C / xF C) = yF C.atInf := by
    rw [map_div₀, Risch.GC.K.phiInf_yF, Risch.GC.K.phiInf_xF, hE, pow_one, div_eq_mul_inv, inv_inv, mul_assoc,
      inv_mul_cancel₀ hx, mul_one]
  rw [aeval_def, ← RingEquiv.coe_toRingHom, hom_eval₂, RingEquiv.coe_toRingHom, hyx, aeval_def]
  congr 1
  ext c
  exact Risch.GC.K.phiInf_const C c

omit [DecidableEq K] [CharZero K] in
/-- The value of `Σ bₖ wᵏ` at `(0, u)` is that of `Σ bₖ(0) wᵏ` at `u`. -/
lemma evKσ_zero {n : ℕ} (b : Fin n → K[X]) (u : T) :
    evKσ τ b 0 u = ((bivOfVec b).map (evalRingHom 0)).eval₂ τ u := by
  rw [evKσ, bivOfVec, Polynomial.map_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_monomial, eval₂_monomial, coe_evalRingHom, eval₂_at_zero, ← coeff_zero_eq_eval_zero]

section Link

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The infinity clause of P6-D11 at a place `w`, read on `C.atInf`. -/
lemma inf_clause_iff (hE : C.infExp = 1) (w : Risch.GC.K.InfPlace C) (u : T) :
    (∀ P : K[X], Risch.GC.K.Place.val C (.inr w) (aeval (yF C / xF C) P) < 1 → P.eval₂ τ u = 0) ↔
      ∀ P : K[X], w.1.valuation (FF C.atInf) (aeval (yF C.atInf) P) < 1 → P.eval₂ τ u = 0 := by
  refine forall_congr' fun P => ?_
  rw [Risch.GC.K.Place.val, phiInf_aeval_yx C hE]

/-- `w`'s valuation of an element of `toFFK`'s image is at most `1`. -/
lemma val_toFFK_le_one (w : Risch.GC.K.InfPlace C) (Q : K[X][X]) :
    w.1.valuation (FF C.atInf) (toFFK C.atInf (AdjoinRoot.mk C.atInf.toPoly Q)) ≤ 1 := by
  rw [← psiD_spec]; exact w.1.valuation_le_one _

/-- `w`'s valuation of `t·(integral)` is below `1`. -/
lemma val_toFFK_X_mul_lt_one (w : Risch.GC.K.InfPlace C) (Q : K[X][X]) :
    w.1.valuation (FF C.atInf)
      (toFFK C.atInf (AdjoinRoot.mk C.atInf.toPoly (Polynomial.C Polynomial.X * Q))) < 1 := by
  rw [← psiD_spec, (w.1.valuation_lt_one_iff_mem _)]
  rw [map_mul, map_mul]
  refine w.1.asIdeal.mul_mem_right _ ?_
  have : psiD C.atInf (AdjoinRoot.mk C.atInf.toPoly (Polynomial.C Polynomial.X)) =
      algebraMap K[X] (OC C.atInf) Polynomial.X := by
    rw [psiD, AdjoinRoot.lift_mk, eval₂_C]
  rw [this]; exact w.2

/-- **The link at infinity.** On a curve with `infExp = 1`, the `T`-points over a place `w` at infinity are the
points over `w` as a finite place of `C.atInf` with `t = 0`. -/
theorem overPlσP_inf_iff (hn : 1 ≤ C.n) (hE : C.infExp = 1) (hF : C.atInf.toPoly = Fst C.n C.toPoly)
    (w : Risch.GC.K.InfPlace C) (u : T) :
    OverPlσP τ C (.inr w) (.inr u) ↔ OverPlσP τ C.atInf (.inl w.1) (.inl (0, u)) := by
  have hcurve : evalAt (C.atInf.toPoly.map (mapRingHom τ)) 0 u =
      (topF C.n (C.toPoly.map (mapRingHom τ))).eval u := by
    rw [hF, Fst_map, evalAt_Fst_zero]
  simp only [OverPlσP]
  rw [inf_clause_iff τ C hE w u, hcurve, IsRoot.def]
  refine and_congr_right fun h0 => ⟨fun hP z b hz hlt => ?_, fun hR P hlt => ?_⟩
  · -- `z = Σ bₖ(t)wᵏ`; its constant-term part `P(w)` lies in `w`'s prime too.
    set B := bivOfVec b
    set P : K[X] := B.map (evalRingHom 0)
    obtain ⟨Q, hQ⟩ : Polynomial.C Polynomial.X ∣ B - P.map Polynomial.C := by
      refine Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2 fun i => ?_
      rw [coeff_sub, coeff_map, coeff_map, coe_evalRingHom, ← coeff_zero_eq_eval_zero]
      exact X_dvd_sub_C
    have hz' : toFFK C.atInf (AdjoinRoot.mk C.atInf.toPoly B) = z := toFFK_bivOfVec C.atInf z b hz
    have hsplit : aeval (yF C.atInf) P =
        z - toFFK C.atInf (AdjoinRoot.mk C.atInf.toPoly (Polynomial.C Polynomial.X * Q)) := by
      rw [← hQ, map_sub, map_sub, hz', toFFK_mapC, sub_sub_cancel]
    have hlt' : w.1.valuation (FF C.atInf) (aeval (yF C.atInf) P) < 1 := by
      rw [hsplit, sub_eq_add_neg]
      exact Valuation.map_add_lt _ hlt (by rw [Valuation.map_neg]; exact val_toFFK_X_mul_lt_one C w Q)
    rw [evKσ_zero]
    exact hP P hlt'
  · -- reduce `P(w)` mod `F*`: the same element, and the same value at `(0, u)`.
    set Q : K[X][X] := P.map Polynomial.C
    have h := hR _ _ (inRK_mod C.atInf Q) (by rw [toFFK_mapC]; exact hlt)
    rw [← evalAt_bivOfVecτ C.atInf τ] at h
    have hb : bivOfVec (fun k : Fin C.atInf.n => (Q %ₘ C.atInf.toPoly).coeff k) = Q %ₘ C.atInf.toPoly :=
      bivOfVec_modF C.atInf.n hn C.atInf.toPoly Q (Risch.GC.K.toPoly_monic _) (natDegree_toPolyK C.atInf)
    rw [hb, evalAt_map_eqτ] at h
    have h0' : eval₂ (eval₂RingHom τ 0) u C.atInf.toPoly = 0 := by
      rw [← evalAt_map_eqτ, hcurve]; exact h0
    have hmod := modByMonic_add_div Q C.atInf.toPoly
    have : eval₂ (eval₂RingHom τ 0) u Q = 0 := by
      rw [← hmod, eval₂_add, eval₂_mul, h, h0', zero_mul, add_zero]
    rw [eval₂_map] at this
    rwa [show (eval₂RingHom τ 0).comp Polynomial.C = τ from RingHom.ext fun c => by simp] at this

/-- **The link at infinity on class P.** -/
theorem overPlσP_inf_iff_P (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (w : Risch.GC.K.InfPlace C) (u : T) :
    OverPlσP τ C (.inr w) (.inr u) ↔ OverPlσP τ C.atInf (.inl w.1) (.inl (0, u)) :=
  have hE := Risch.AlgC.M4.infExp_eq_one C hC hsq
  overPlσP_inf_iff τ C (by have := hC.1; omega) hE (atInf_toPoly C hC hE) w u

end Link

end Risch.AlgC.M4.P6
