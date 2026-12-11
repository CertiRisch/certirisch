import Risch.AlgC.M4.P7.ResDivFinThm

/-!
# ADR 0062 P7-S5 (D): the residue divisor's identity at infinite places

`resDivP_inf`: at a `DPlace` `p` over an infinite place `w` with index `k`, `m · res_p(g dx) = k · mD(w)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P4 Risch.AlgC.M4.P3

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {W : Type} [Inhabited W]

/-- `ρ(y₀_w)` at a root `θ` is `ρ(y₀_w(θ))`. -/
lemma eval_rhoList (inp : AlgInput) {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (α y : PQ) (θ : Ck) :
    (tp (evalPtK (rhoListP inp) α y)).eval₂ (algebraMap ℚ Ck) θ =
      rhoEvP inp ((tp y).eval₂ (algebraMap ℚ Ck) θ) := by
  rw [eval₂_evalPtK, evalAt_bivL_map]
  unfold rhoEvP P4.evB
  conv_rhs => rw [eval₂_eq_sum_range, ← CPolynomial.natDegree_toPoly]
  have hlen : (rhoListP inp).length = (rhoP inp.C (hermP inp.C (gP inp)).r).natDegree + 1 := by simp [rhoListP]
  rw [hlen]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show (rhoListP inp).getD i 0 = pC ((rhoP inp.C (hermP inp.C (gP inp)).r).coeff i) by
      simp [rhoListP, List.getD_eq_getElem?_getD, List.mem_range.1 hi],
    pC, CPolynomial.C_toPoly, eval₂_C, CPolynomial.coeff_toPoly]

lemma resDivP_inf_entry (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ) (j : ℕ)
    (hj : j < (supportP F S inp N).inf.places.length) :
    (((resDivP F S inp N).2.2.inf.getD j 0 : ℤ) : ℚ) =
      resReadInfP inp ((supportP F S inp N).inf.places[j]) * (resDivP F S inp N).1 := by
  have hmem : resReadInfP inp ((supportP F S inp N).inf.places[j]) ∈
      (((supportP F S inp N).fins.map fun fw => fw.places.map fun w => (w.e : ℚ) * resReadFinP inp w).flatten ++
        (supportP F S inp N).inf.places.map (resReadInfP inp)) :=
    List.mem_append_right _ (List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩)
  have hdvd := den_dvd_denLcmL _ hmem
  have hm1 : (resDivP F S inp N).1 = denLcmL
      (((supportP F S inp N).fins.map fun fw => fw.places.map fun w => (w.e : ℚ) * resReadFinP inp w).flatten ++
        (supportP F S inp N).inf.places.map (resReadInfP inp)) := rfl
  rw [hm1, ← num_mul_of_den_dvd _ _ hdvd]
  simp [resDivP, List.getD_eq_getElem?_getD, hj]

/-- **A place at infinity is listed** in `supportP`'s fibre at infinity. -/
lemma listed_inf (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)]
    (hC : ClassP inp.C) (N : ℕ) (w : Risch.GC.K.InfPlace inp.C) :
    ∃ j, ∃ hj : j < (supportP F S inp N).inf.places.length,
      Risch.GC.K.PlaceIs inp.C.atInf ((supportP F S inp N).inf.places[j]) w.1.asIdeal := by
  obtain ⟨hCs, hsq, hsm⟩ := hC
  have hsF := suppFacts_supportP F S inp hCs hsq hsm N
  obtain ⟨P, -, hP, -, hall⟩ := Risch.GC.K.fibre_complete_of_basis _ _ hsF.inf _ hsF.fibInf
  have hX : tp (supportP F S inp N).inf.π = X := by rw [hsF.piInf, pXK, CPolynomial.X_toPoly]
  have hmax : (Ideal.span {tp (supportP F S inp N).inf.π} : Ideal ℚ[X]).IsMaximal := by
    rw [hX]; exact PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  have hle : (Ideal.span {tp (supportP F S inp N).inf.π} : Ideal ℚ[X]) ≤ w.1.asIdeal.under ℚ[X] := by
    rw [Ideal.span_le, Set.singleton_subset_iff, hX]; exact w.2
  have hne : w.1.asIdeal.under ℚ[X] ≠ ⊤ := (Ideal.IsPrime.under ℚ[X] w.1.asIdeal).ne_top
  obtain ⟨j, hj⟩ := hall w.1.asIdeal w.1.isPrime ⟨hmax.eq_of_le hne hle⟩
  obtain ⟨ε, hε, hval⟩ := hP j
  exact ⟨j, j.2, ε, hε, hj ▸ hval⟩

section Main

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- `res_root_P` at infinity, with the center: `β = (φ(y)/φ(x))₀`. -/
lemma res_inf_center (hC : ClassP inp.C) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (p : DPlace Ck L) {e : ℤ}
    (he : 0 < e) (hx : (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ)) :
    ∃ β : Ck, ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot β ∧
      (0 : WithTop ℤ) ≤ (p.φ R.y * (p.φ R.x)⁻¹).orderTop ∧ β = (p.φ R.y * (p.φ R.x)⁻¹).coeff 0 ∧
      p.res R.gVal = (e : Ck) * rhoEvP inp β := by
  obtain ⟨β, hβ, hY, hc, p₀, hp₀x, hp₀y, hres⟩ := res_inf R hC p he hx
  exact ⟨β, hβ, hY, hc, by rw [hres, rho_res R hC hd p₀ hp₀x, hp₀y]; rfl⟩

/-- `φ(P(a))` for any `ℚ →+* FF C` (independent of the `ℚ`-algebra instance). -/
lemma phi_eval₂_any (R : AlgReal inp Ck L) (p : DPlace Ck L) (f : ℚ →+* FF inp.C) (a : FF inp.C) (P : ℚ[X]) :
    p.φ (embR R (P.eval₂ f a)) = P.eval₂ (algebraMap ℚ (LaurentSeries Ck)) (p.φ (embR R a)) := by
  rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

/-- **At an infinite place, the center `(φ(y)/φ(x))₀` lies over `w`** (no residue; any class P input). -/
theorem center_inf_over (hC : ClassP inp.C) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    {w : Risch.GC.K.InfPlace inp.C} {k : ℕ} (hP : DOver R p (.inr w) k) :
    (0 : WithTop ℤ) ≤ (p.φ R.y * (p.φ R.x)⁻¹).orderTop ∧
      OverPlσP (algebraMap ℚ Ck) inp.C (.inr w) (.inr ((p.φ R.y * (p.φ R.x)⁻¹).coeff 0)) := by
  classical
  obtain ⟨hCs, hsq, -⟩ := id hC
  have hk1 := hP.1
  have hxv := val_xF_inf inp.C hCs hsq w
  rw [Risch.K0.Wrap.placeVal_eq, show WithZero.exp (1 : ℤ) = WithZero.exp (-(-1 : ℤ)) by norm_num] at hxv
  have hx0 : xF inp.C ≠ 0 := Risch.GC.xF_ne_zero inp.C
  have hord := hP.2 _ _ hx0 hxv
  rw [embR_x] at hord
  have hX0 : p.φ R.x ≠ 0 := by
    intro h0; rw [← embR_x] at h0
    exact hx0 ((map_eq_zero_iff _ (p.φ.comp (embR R)).injective).1 h0)
  have hx : (p.φ R.x).orderTop = ((-(k : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hX0, hord]; simp
  obtain ⟨β, hβ, hY, hc, -⟩ := res_inf R hC p (e := k) (by exact_mod_cast hk1) hx
  rw [← hc]
  refine ⟨hY, ?_, fun P hPv => ?_⟩
  · rw [topF_mapP]; exact hβ
  · rw [Risch.K0.Wrap.placeVal_eq] at hPv
    have h0 := coeff0_of_val_lt R p hP _ hPv
    change (p.φ (embR R (P.eval₂ _ (yF inp.C / xF inp.C)))).coeff 0 = 0 at h0
    rw [phi_eval₂_any, map_div₀, map_div₀, embR_x, embR_y, div_eq_mul_inv, ← aeval_def,
      (coeff0_aevalQ hY P).2, ← hc] at h0
    exact h0

/-- **At an infinite place:** `ord φ(x) = −k`, and the center `β = (φ(y)/φ(x))₀` lies over `w`, with `res = k·ρ(β)`. -/
theorem center_inf (hC : ClassP inp.C) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    {w : Risch.GC.K.InfPlace inp.C} {k : ℕ} (hP : DOver R p (.inr w) k) :
    ∃ β : Ck, OverPlσP (algebraMap ℚ Ck) inp.C (.inr w) (.inr β) ∧ p.res R.gVal = (k : Ck) * rhoEvP inp β := by
  classical
  obtain ⟨hCs, hsq, -⟩ := id hC
  have hk1 := hP.1
  have hxv := val_xF_inf inp.C hCs hsq w
  rw [Risch.K0.Wrap.placeVal_eq, show WithZero.exp (1 : ℤ) = WithZero.exp (-(-1 : ℤ)) by norm_num] at hxv
  have hx0 : xF inp.C ≠ 0 := fun h => by
    rw [h] at hxv
    cases w with | mk v hv =>
      simp [Place.val] at hxv
      exact WithZero.exp_ne_zero hxv.symm
  have hord := hP.2 _ _ hx0 hxv
  rw [embR_x] at hord
  have hX0 : p.φ R.x ≠ 0 := by
    intro h0; rw [← embR_x] at h0
    exact hx0 ((map_eq_zero_iff _ (p.φ.comp (embR R)).injective).1 h0)
  have hx : (p.φ R.x).orderTop = ((-(k : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hX0, hord]; simp
  obtain ⟨β, hβ, hY, hc, hres⟩ := res_inf_center hC hd R p (e := k) (by exact_mod_cast hk1) hx
  refine ⟨β, ⟨?_, fun P hPv => ?_⟩, by exact_mod_cast hres⟩
  · rw [topF_mapP]; exact hβ
  · rw [Risch.K0.Wrap.placeVal_eq] at hPv
    have h0 := coeff0_of_val_lt R p hP _ hPv
    change (p.φ (embR R (P.eval₂ _ (yF inp.C / xF inp.C)))).coeff 0 = 0 at h0
    rw [phi_eval₂_any, map_div₀, map_div₀, embR_x, embR_y, div_eq_mul_inv, ← aeval_def,
      (coeff0_aevalQ hY P).2, ← hc] at h0
    exact h0

/-- **P7-S5 at infinite places.** -/
theorem resDivP_inf (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (hC : ClassP inp.C) (hd : inp.den ≠ 0)
    (hrat : RationalResidues inp) (N : ℕ) (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (w : Risch.GC.K.InfPlace inp.C) (k : ℕ) (hP : DOver R p (.inr w) k) :
    ((resDivP F S inp N).1 : Ck) * p.res R.gVal =
      (k : Ck) * (Risch.GC.K.wdivFun inp.C (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 (.inr w) : Ck) := by
  classical
  obtain ⟨hCs, hsq, hsm⟩ := id hC
  have hsF := suppFacts_supportP F S inp hCs hsq hsm N
  haveI : Fact (Irreducible inp.C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf inp.C⟩
  have hsmI := smoothProjP_atInf inp.C hCs hsq hsm
  set τ := algebraMap ℚ Ck with hτ
  obtain ⟨β, hover, hres⟩ := center_inf hC hd R p hP
  obtain ⟨j, hj, hpl⟩ := listed_inf F S inp hC N w
  have hwmem : (supportP F S inp N).inf.places[j] ∈ (supportP F S inp N).inf.places := List.getElem_mem hj
  have pc : Risch.GC.K.PlaceCheck S inp.C.atInf (powBK inp.C.atInf.n) (supportP F S inp N).inf.π
      ((supportP F S inp N).inf.places[j]) :=
    Risch.GC.K.placeCheck_of (S := S) (C := inp.C.atInf) (B := powBK inp.C.atInf.n) (π := (supportP F S inp N).inf.π)
      (w := (supportP F S inp N).inf.places[j]) ((Risch.GC.K.checkFibre_spec hsF.fibInf).1 _ hwmem)
  have hover' := (overPlσP_inf_iff_P τ inp.C hCs hsq w β).1 hover
  obtain ⟨θ, hθ, -, hβθ⟩ := (overPlσP_iff_root τ inp.C.atInf hsmI (powBK inp.C.atInf.n) (mcPowP inp.C.atInf) hsF.inf
    (supportP F S inp N).inf.π _ pc w.1 hpl 0 β).1 hover'
  obtain ⟨q0, hq0⟩ := hrat Ck L R p
  have hk0 : (k : Ck) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := hP.1; omega)
  have hρ : rhoEvP inp β = τ (q0 / k) := by
    rw [map_div₀, map_natCast, hq0, hres]; field_simp
  obtain ⟨hμm, hμirr⟩ : ((supportP F S inp N).inf.places[j]).μ.leadingCoeff = 1 ∧
      Irreducible (tp ((supportP F S inp N).inf.places[j]).μ) := ⟨pc.μlc, S.sound _ _ pc.μIrr⟩
  have hread := reading_eq (rhoListP inp) _ hμm hμirr θ hθ (q0 / k) (by rw [eval_rhoList, ← hβθ, hρ])
  have hwd := Risch.GC.K.wdivFun_inr_of inp.C hsF (checkMults_resDivP F S inp N) j hj w hpl
  rw [resDivP_s F S inp N, hwd]
  have hent : ((((resDivP F S inp N).2.2.inf.getD j 0 : ℤ) : Ck)) = τ ((q0 / k) * (resDivP F S inp N).1) := by
    rw [← map_intCast τ, resDivP_inf_entry F S inp N j hj]
    unfold resReadInfP
    rw [hread]
  rw [hent, hres, hρ]
  simp only [map_mul, map_div₀, map_natCast]
  field_simp

end Main

/-- **P7-S5 `resDivP_spec`** (signed §2.28.22, amended §2.28.25: no degree conjunct). -/
theorem resDivP_spec (F : FactorDeliverable) (S : IrrCertSystem ℚ W) {inp : AlgInput}
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (hd : inp.den ≠ 0) (hrat : RationalResidues inp) (N : ℕ) :
    1 ≤ (resDivP F S inp N).1 ∧
    Risch.GC.K.checkMults (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 = true ∧
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) (P : Place inp.C) (k : ℕ), DOver R p P k →
      ((resDivP F S inp N).1 : Ck) * p.res R.gVal =
        (k : Ck) * (Risch.GC.K.wdivFun inp.C (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 P : Ck) := by
  refine ⟨resDivP_m F S inp N, checkMults_resDivP F S inp N, fun Ck L _ _ _ _ _ _ _ R p P k hP => ?_⟩
  rcases P with v | w
  · exact resDivP_fin F S hC hd hrat N R p v k hP
  · exact resDivP_inf F S hC hd hrat N R p w k hP

end Risch.AlgC.M4.P7
