import Risch.AlgC.M4.ReducedTube
import Risch.AlgC.M4.LocalDVR
import Risch.AlgC.M4.P6.Ord

/-!
# ADR 0062 P6 (C, item (d)): the resultant of a tube counts the order at its point

`A = k⟦t⟧`, `R̄ ∈ A[y]` monic with `Ā = A[y]/(R̄)` local, its maximal ideal `(π)`. If `ord_t Res(R̄, π) = 1` and a
ring hom `ρ : Ā → k⟦s⟧` has `ord_s ρ(π) = 1`, then `ord_t Res(R̄, g) = ord_s ρ(g)` for every `g` (`tube_order_eq`):
both sides are `v` when `g = πᵛ·unit` (Lemma 6's `res_mul`, `res_pow`, `order_res_unit`; `LocalDVR`'s
`exists_pow_mul_unit`). Applied with `ρ` the branch map at a point, this is the order at the point.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.AlgC.M4

variable {k : Type} [Field k]

/-- **A tube's resultant counts the order.** -/
theorem tube_order_eq (R : (PowerSeries k)[X]) (hR : R.Monic) (hdeg : 0 < R.natDegree)
    [IsLocalRing (AdjoinRoot R)] [IsNoetherianRing (AdjoinRoot R)] (πt : (PowerSeries k)[X])
    (hmax : IsLocalRing.maximalIdeal (AdjoinRoot R) = Ideal.span {AdjoinRoot.mk R πt})
    (hres : (resultant R πt).order = 1) (ρ : AdjoinRoot R →+* PowerSeries k)
    (hρ : (ρ (AdjoinRoot.mk R πt)).order = 1) (g : (PowerSeries k)[X]) :
    (resultant R g).order = (ρ (AdjoinRoot.mk R g)).order := by
  by_cases hg0 : AdjoinRoot.mk R g = 0
  · rw [res_zero_of_dvd R hR hdeg g hg0, hg0, map_zero]
  obtain ⟨v, u, hu, hgu⟩ := exists_pow_mul_unit (AdjoinRoot.mk R πt) hmax _ hg0
  obtain ⟨ut, rfl⟩ := AdjoinRoot.mk_surjective u
  have hres_g : resultant R g = resultant R πt ^ v * resultant R ut := by
    rw [res_mk_eq R hR g (πt ^ v * ut) (by rw [hgu, map_mul, map_pow]), res_mul R hR, res_pow R hR]
  rw [hres_g, PowerSeries.order_mul, order_pow_PS, hres, order_res_unit R hR ut hu, hgu, map_mul, map_pow,
    PowerSeries.order_mul, order_pow_PS, hρ, PowerSeries.order_zero_of_isUnit (hu.map ρ)]

section Ram

/-- The shift `x ↦ ξ + t` on coefficients. -/
noncomputable abbrev φsh (ξ : k) : k[X] →+* PowerSeries k :=
  coeToPowerSeries.ringHom.comp (compRingHom (X + C ξ))

local notation "cc" => (PowerSeries.constantCoeff (R := k))

variable (F : k[X][X]) (ξ η : k) (h0 : evalAt F ξ η = 0) (hx : evalAt (dXL F) ξ η ≠ 0)

include h0 hx

lemma hasSubst_brX : PowerSeries.HasSubst (brX F ξ η - PowerSeries.C ξ) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by
    show cc (brX F ξ η - PowerSeries.C ξ) = 0
    rw [map_sub, (brX_spec F ξ η h0 hx).2, PowerSeries.constantCoeff_C, sub_self])

/-- `t ↦ brX − ξ`. -/
noncomputable def subX : PowerSeries k →+* PowerSeries k :=
  (PowerSeries.substAlgHom (hasSubst_brX F ξ η h0 hx)).toRingHom

lemma subX_apply (f : PowerSeries k) :
    subX F ξ η h0 hx f = PowerSeries.subst (R := k) (S := k) (brX F ξ η - PowerSeries.C ξ) f := by
  rw [subX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom]

lemma subX_C (a : k) : subX F ξ η h0 hx (PowerSeries.C a) = PowerSeries.C a :=
  (PowerSeries.substAlgHom (hasSubst_brX F ξ η h0 hx)).commutes a

lemma cc_subX (f : PowerSeries k) : cc (subX F ξ η h0 hx f) = cc f := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (R := k) (S := k)
    (a := brX F ξ η - PowerSeries.C ξ) (by
      show cc (brX F ξ η - PowerSeries.C ξ) = 0
      rw [map_sub, (brX_spec F ξ η h0 hx).2, PowerSeries.constantCoeff_C, sub_self]) f
  rw [subX_apply]
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact h

lemma subX_φsh (c : k[X]) : subX F ξ η h0 hx (φsh ξ c) = c.eval₂ PowerSeries.C (brX F ξ η) := by
  rw [subX_apply]
  show PowerSeries.subst (R := k) (S := k) (brX F ξ η - PowerSeries.C ξ)
    ((c.comp (X + C ξ) : k[X]) : PowerSeries k) = _
  rw [PowerSeries.subst_coe (hasSubst_brX F ξ η h0 hx), aeval_comp, map_add, aeval_X, aeval_C,
    show (algebraMap k (MvPowerSeries Unit k)) ξ = PowerSeries.C ξ from rfl, sub_add_cancel, aeval_def]
  rfl

lemma eval₂_subX (b : k[X][X]) (Y : PowerSeries k) :
    (b.map (φsh ξ)).eval₂ (subX F ξ η h0 hx) Y = evalSerL b (brX F ξ η) Y := by
  have hcomp : (subX F ξ η h0 hx).comp (φsh ξ) = eval₂RingHom PowerSeries.C (brX F ξ η) :=
    RingHom.ext fun c => subX_φsh F ξ η h0 hx c
  rw [eval₂_map, evalSerL, eval_map, hcomp]

/-- **The ramified tube.** At a point `(ξ, η)` of `F` with `F_x ≠ 0 = F_y`, for the tube `R̄` of `F(ξ + t, y)` over
`(y − η)ᵉ` (`F(ξ + t, y) = R̄·T` with `T(0, η) ≠ 0`), the resultant counts the order: `ord_t Res(R̄, b(ξ + t, ·)) =
ordAff F b ξ η`. -/
theorem tube_order_ram (hy : evalAt (derivative F) ξ η = 0) (R T : (PowerSeries k)[X]) (hR : R.Monic)
    (hfac : F.map (φsh ξ) = R * T) (e : ℕ) (he : 1 ≤ e)
    (hRq : R.map cc = (X - C η) ^ e) (hTη : (T.map cc).eval η ≠ 0) (b : k[X][X]) :
    (resultant R (b.map (φsh ξ))).order = ordAff F b ξ η := by
  classical
  set q : k[X] := X - C η with hqdef
  have hq : Irreducible q := irreducible_X_sub_C η
  haveI := isLocalRing_adjoinRoot R hR q hq e he hRq
  haveI : IsNoetherianRing (AdjoinRoot R) := inferInstance
  have hdeg := natDegree_R_pos R hR q hq e he hRq
  have hcc : (PowerSeries.constantCoeff : PowerSeries k →+* k).comp PowerSeries.C = RingHom.id k :=
    RingHom.ext fun a => by simp
  obtain ⟨G, hG, hGc⟩ := taylor_t F ξ
  have hF0 : F.map (evalRingHom ξ) = q ^ e * T.map cc := by
    rw [← shift_map_cc, show coeToPowerSeries.ringHom.comp (compRingHom (X + C ξ)) = φsh ξ from rfl, hfac,
      Polynomial.map_mul, hRq]
  -- the maximal ideal is `(y − η)`
  set Tt := (T.map cc).map (PowerSeries.C : k →+* PowerSeries k)
  have hTt : IsUnit (AdjoinRoot.mk R Tt) := by
    rw [isUnit_mk_iff R hR q hq e he hRq, Polynomial.map_map, hcc, Polynomial.map_id, hqdef, dvd_iff_isRoot]
    exact hTη
  have hGu : IsUnit (AdjoinRoot.mk R G) := by
    rw [isUnit_mk_iff R hR q hq e he hRq, hGc, hqdef, dvd_iff_isRoot, IsRoot]
    exact hx
  have hrel : AdjoinRoot.mk R (Polynomial.C PowerSeries.X) * AdjoinRoot.mk R G =
      -(AdjoinRoot.mk R (q.map PowerSeries.C)) ^ e * AdjoinRoot.mk R Tt := by
    have h0' := congrArg (AdjoinRoot.mk R) hfac
    rw [show φsh ξ = coeToPowerSeries.ringHom.comp (compRingHom (X + C ξ)) from rfl, map_mul,
      AdjoinRoot.mk_self, zero_mul, hG, hF0, Polynomial.map_mul, Polynomial.map_pow, map_add, map_mul,
      map_mul, map_pow] at h0'
    have hneg : (-(AdjoinRoot.mk R (q.map PowerSeries.C)) ^ e) = -(AdjoinRoot.mk R (q.map PowerSeries.C) ^ e) := by
      ring
    rw [hneg]
    linear_combination h0'
  have hmax := maximalIdeal_eq_q R hR q hq e he hRq G Tt hGu hTt hrel
  -- `ord Res(R̄, y − η) = 1`
  have hqC : q.map (PowerSeries.C : k →+* PowerSeries k) = X - C (PowerSeries.C η) := by
    rw [hqdef, Polynomial.map_sub, map_X, map_C]
  have hFη : (F.map (φsh ξ)).eval (PowerSeries.C η) = R.eval (PowerSeries.C η) * T.eval (PowerSeries.C η) := by
    rw [hfac, eval_mul]
  have hTo : (T.eval (PowerSeries.C η)).order = 0 := by
    refine PowerSeries.order_zero_of_isUnit (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_))
    rw [cc_eval, PowerSeries.constantCoeff_C]; exact hTη
  have hFo : ((F.map (φsh ξ)).eval (PowerSeries.C η)).order = 1 := by
    have hG' : (F.map (φsh ξ)).eval (PowerSeries.C η) = PowerSeries.X * G.eval (PowerSeries.C η) := by
      rw [show φsh ξ = coeToPowerSeries.ringHom.comp (compRingHom (X + C ξ)) from rfl, hG, eval_add, eval_mul,
        eval_C, eval_map, eval₂_at_apply, show (F.map (evalRingHom ξ)).eval η = evalAt F ξ η from rfl,
        h0, map_zero, zero_add]
    have hGo : (G.eval (PowerSeries.C η)).order = 0 := by
      refine PowerSeries.order_zero_of_isUnit (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_))
      rw [cc_eval, PowerSeries.constantCoeff_C, hGc]; exact hx
    rw [hG', PowerSeries.order_mul, PowerSeries.order_X, hGo, add_zero]
  have hRo : (R.eval (PowerSeries.C η)).order = 1 := by
    have := hFo
    rw [hFη, PowerSeries.order_mul, hTo, add_zero] at this
    exact this
  have hres : (resultant R (q.map PowerSeries.C)).order = 1 := by
    have h1 := resultant_X_sub_C_pow_right R (PowerSeries.C η) R.natDegree 1 le_rfl
    rw [pow_one, pow_one] at h1
    rw [hqC, show resultant R (X - C (PowerSeries.C η)) = resultant R (X - C (PowerSeries.C η)) R.natDegree 1 by
      rw [natDegree_X_sub_C], h1, PowerSeries.order_mul,
      PowerSeries.order_zero_of_isUnit ((isUnit_neg_one (α := PowerSeries k)).pow _), zero_add, hRo]
  -- the branch map
  set Y : PowerSeries k := PowerSeries.C η + PowerSeries.X
  have hRY : R.eval₂ (subX F ξ η h0 hx) Y = 0 := by
    have h := congrArg (fun P => P.eval₂ (subX F ξ η h0 hx) Y) hfac
    rw [eval₂_subX, eval₂_mul, ← shiftY_eval, (brX_spec F ξ η h0 hx).1.eq_zero] at h
    refine (mul_eq_zero.1 h.symm).resolve_right fun hT0 => hTη ?_
    have := congrArg cc hT0
    rw [map_zero, Polynomial.hom_eval₂, show (PowerSeries.constantCoeff (R := k)).comp (subX F ξ η h0 hx) = PowerSeries.constantCoeff from
      RingHom.ext (cc_subX F ξ η h0 hx), show cc Y = η by simp [Y]] at this
    rw [eval_map]; exact this
  set ρ := AdjoinRoot.lift (subX F ξ η h0 hx) Y hRY
  have hρq : (ρ (AdjoinRoot.mk R (q.map PowerSeries.C))).order = 1 := by
    rw [AdjoinRoot.lift_mk, hqC, eval₂_sub, eval₂_X, eval₂_C, subX_C, show Y - PowerSeries.C η = PowerSeries.X by
      simp [Y], PowerSeries.order_X]
  rw [tube_order_eq R hR hdeg (q.map PowerSeries.C) hmax hres ρ hρq, AdjoinRoot.lift_mk, eval₂_subX, ordAff,
    parP, if_neg (not_not.2 hy)]

end Ram

section Unram

local notation "cc" => (PowerSeries.constantCoeff (R := k))

lemma φsh_eq (ξ : k) : φsh ξ = eval₂RingHom PowerSeries.C (PowerSeries.C ξ + PowerSeries.X) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [φsh]
  · simp [φsh, add_comm]

lemma eval_φsh (b : k[X][X]) (ξ : k) (Y : PowerSeries k) :
    (b.map (φsh ξ)).eval Y = evalSerL b (PowerSeries.C ξ + PowerSeries.X) Y := by
  rw [evalSerL, φsh_eq]

/-- **The unramified tube.** At a point `(ξ, η)` of `F` with `F_y ≠ 0`, for the tube `R̄` of `F(ξ + t, y)` over
`y − η`, the resultant counts the order. -/
theorem tube_order_unram (F : k[X][X]) (ξ η : k) (h0 : evalAt F ξ η = 0) (hy : evalAt (derivative F) ξ η ≠ 0)
    (R T : (PowerSeries k)[X]) (hR : R.Monic) (hfac : F.map (φsh ξ) = R * T)
    (hRq : R.map cc = (X - C η) ^ 1) (hTη : (T.map cc).eval η ≠ 0) (b : k[X][X]) :
    (resultant R (b.map (φsh ξ))).order = ordAff F b ξ η := by
  classical
  have hq : Irreducible (X - C η : k[X]) := irreducible_X_sub_C η
  haveI := isLocalRing_adjoinRoot R hR _ hq 1 le_rfl hRq
  haveI : IsNoetherianRing (AdjoinRoot R) := inferInstance
  have hdeg := natDegree_R_pos R hR _ hq 1 le_rfl hRq
  have hdeg1 : R.natDegree = 1 := by
    have := congrArg natDegree hRq
    rwa [hR.natDegree_map, pow_one, natDegree_X_sub_C] at this
  have hmax := maximalIdeal_eq_t R hR _ hq 1 le_rfl hRq rfl
  have hres : (resultant R (Polynomial.C PowerSeries.X)).order = 1 := by
    rw [res_C, hdeg1, pow_one, PowerSeries.order_X]
  obtain ⟨hroot, hcc⟩ := brY_spec F ξ η h0 hy
  have hRY : R.eval₂ (RingHom.id _) (brY F ξ η) = 0 := by
    have h : (F.map (φsh ξ)).eval (brY F ξ η) = (R * T).eval (brY F ξ η) := by rw [hfac]
    rw [eval_φsh, ← shiftX_eval, hroot.eq_zero, eval_mul] at h
    rw [eval₂_id]
    refine (mul_eq_zero.1 h.symm).resolve_right fun hT0 => hTη ?_
    have := congrArg cc hT0
    rw [map_zero, cc_eval, hcc] at this
    exact this
  set ρ := AdjoinRoot.lift (RingHom.id (PowerSeries k)) (brY F ξ η) hRY
  have hρ : (ρ (AdjoinRoot.mk R (Polynomial.C PowerSeries.X))).order = 1 := by
    rw [AdjoinRoot.lift_mk, eval₂_C, RingHom.id_apply, PowerSeries.order_X]
  rw [tube_order_eq R hR hdeg _ hmax hres ρ hρ, AdjoinRoot.lift_mk, eval₂_id, eval_φsh, ordAff, parP, if_pos hy]

end Unram

end Risch.AlgC.M4.P6
