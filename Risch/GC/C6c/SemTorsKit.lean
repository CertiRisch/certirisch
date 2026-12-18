import Risch.GC.C6c.SemTorsDesc

/-!
# ADR 0065 C6c-6 (§28.17 F5): class C's inputs to the generic descent, part 1

* `kconst_of_accept`: on a curve over `K` with a passing acceptance certificate, an element of `FF C` without poles
  is a constant (C5c's `LSpace_xInf_coords` at `m = 0`: `z = Σ cⱼ·wⱼ` with `deg cⱼ + δⱼ ≤ 0`, `δ₀ = 0`, `δⱼ ≥ 1`
  otherwise, `w₀ = 1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 IsDedekindDomain
open scoped Differential

section KConst

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- **The constants of `FF C`**: no poles means `K` (on an accepted curve). -/
theorem kconst_of_accept {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (a : FF C) (h : ∀ P, Risch.GC.K.Place.val C P a ≤ 1) :
    ∃ c : K, a = algebraMap K (FF C) c := by
  classical
  have hz : a ∈ Risch.GC.K.LSpace C ((0 : ℕ) • C5c.xInf C) := fun P => by
    rw [zero_smul, Finsupp.coe_zero, Pi.zero_apply, WithZero.exp_zero]; exact h P
  obtain ⟨c, hc, hdeg⟩ := C5c.LSpace_xInf_coords hA 0 hz
  obtain ⟨hlen, h0, hpos⟩ := C5c.accept_delta_facts hA
  have hn := C5c.n_pos_of_acceptF hA
  have hcj : ∀ j : Fin C.n, j ≠ ⟨0, hn⟩ → c j = 0 := by
    intro j hj
    by_contra hne
    have h1 := hdeg j hne
    rcases hpos j j.2 with h2 | h2
    · exact hj (Fin.ext h2)
    · push_cast at h1; omega
  have hc0 : (c ⟨0, hn⟩).natDegree = 0 := by
    by_contra hne
    have hc0 : c ⟨0, hn⟩ ≠ 0 := fun h0 => hne (by rw [h0, natDegree_zero])
    have h1 := hdeg ⟨0, hn⟩ hc0
    have h0' : δ.getD 0 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)] at h0 ⊢; exact h0
    simp only at h1
    rw [h0'] at h1
    omega
  refine ⟨(c ⟨0, hn⟩).coeff 0, ?_⟩
  rw [hc, Finset.sum_eq_single ⟨0, hn⟩ (fun j _ hj => by rw [hcj j hj, zero_smul]) (by simp),
    C5c.elemR_zero_of_accept hA, eq_C_of_natDegree_eq_zero hc0, Algebra.smul_def, mul_one,
    ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, Polynomial.algebraMap_eq, coeff_C_zero]

end KConst

section Fibre

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)] {W : Type}
  [Inhabited W]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings from an expansion**: a place `v` of a chart with a witnessed expansion `ε` (C2's fibres) is read, for
each residue embedding `σ`, by the `DPlace` `lmap ρ ∘ ε` (`ρ` extending `σ` to `K(θ)`), with index `1`. -/
theorem reads_of_exp {D : Curve K} [Fact (Irreducible D.toPolyK)] (E : FF C →+* L) (ψ : FF C ≃+* FF D)
    (τ : K →+* Ck)
    (hplace : ∀ g : FF D →+* LaurentSeries Ck, (∀ r : Ck, g (xF D) ≠ algebraMap Ck (LaurentSeries Ck) r) →
      ∃ q : DPlace Ck L, ∀ a, q.φ (E a) = g (ψ a))
    {w : Risch.GC.K.PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    {ε : FF D →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))}
    (hε : Risch.GC.K.IsExpansion D w (RingEquiv.refl _) ε) (hc : Risch.GC.K.ev w.μ w.c ≠ 0) (he : 1 ≤ w.e)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) (hv : Risch.GC.K.IsPlaceValuation D ε v.asIdeal) :
    ReadsAt E ψ τ v := by
  classical
  intro σ hστ
  set Kμ := AdjoinRoot (CPolynomial.toPoly w.μ)
  set sg := Risch.GC.K.sigma ε (Risch.GC.K.rhoW w) (Risch.GC.K.eps_algebraMap hε) with hsg
  have hofps : ∀ c : Risch.GC.K.OC D, ε c.1 = HahnSeries.ofPowerSeries ℤ Kμ (sg c) := fun c =>
    (Risch.GC.K.ofPS_sigma _ _ _ c).symm
  set ψ0 : Risch.GC.K.OC D →+* Kμ := PowerSeries.constantCoeff.comp sg with hψ0
  have hψ0c : ∀ c, ψ0 c = (ε c.1).coeff 0 := fun c => by
    rw [hofps c, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]; rfl
  have hker : ∀ c ∈ v.asIdeal, ψ0 c = 0 := by
    intro c hcv
    rw [hψ0c]
    rcases (hv c 1).1 (by rw [pow_one]; exact hcv) with h0 | h1
    · rw [h0]; rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by push_cast at h1; omega)
  have := v.isMaximal
  let _ : Field (Risch.GC.K.OC D ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  set ψ1 : (Risch.GC.K.OC D ⧸ v.asIdeal) →+* Kμ := Ideal.Quotient.lift v.asIdeal ψ0 hker with hψ1
  let _ : Algebra (Risch.GC.K.OC D ⧸ v.asIdeal) Kμ := ψ1.toAlgebra
  let _ : Algebra (Risch.GC.K.OC D ⧸ v.asIdeal) Ck := σ.toAlgebra
  have hμ0 : CPolynomial.toPoly w.μ ≠ 0 := (Fact.out : Irreducible (CPolynomial.toPoly w.μ)).ne_zero
  have : Module.Finite K Kμ := (AdjoinRoot.powerBasis hμ0).finite
  have : Algebra.IsAlgebraic K Kμ := Algebra.IsAlgebraic.of_finite K Kμ
  have : IsScalarTower K (Risch.GC.K.OC D ⧸ v.asIdeal) Kμ := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    show algebraMap K Kμ c = ψ1 (algebraMap K (Risch.GC.K.OC D ⧸ v.asIdeal) c)
    rw [← Ideal.Quotient.mk_algebraMap, hψ1, Ideal.Quotient.lift_mk, hψ0, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply K K[X] (Risch.GC.K.OC D), Polynomial.algebraMap_eq, hsg,
      Risch.GC.K.sigma_algebraMap, Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
      PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
  have : Algebra.IsAlgebraic (Risch.GC.K.OC D ⧸ v.asIdeal) Kμ := Algebra.IsAlgebraic.tower_top (K := K) _
  let ρ : Kμ →ₐ[Risch.GC.K.OC D ⧸ v.asIdeal] Ck := IsAlgClosed.lift
  have hρ : ∀ c : Risch.GC.K.OC D, ρ (ψ0 c) = σ (Ideal.Quotient.mk v.asIdeal c) := fun c => by
    have := ρ.commutes (Ideal.Quotient.mk v.asIdeal c)
    rw [show algebraMap (Risch.GC.K.OC D ⧸ v.asIdeal) Kμ (Ideal.Quotient.mk v.asIdeal c) = ψ0 c from
      Ideal.Quotient.lift_mk _ _ _] at this
    exact this
  set g : FF D →+* LaurentSeries Ck := (lmap (ρ : Kμ →+* Ck)).comp ε with hg
  have hgx : ∀ r : Ck, g (xF D) ≠ algebraMap Ck (LaurentSeries Ck) r := by
    intro r hr
    have h1 := congrArg (fun s : LaurentSeries Ck => s.coeff (w.e : ℤ)) hr
    simp only [hg, RingHom.comp_apply, Risch.GC.K.eps_xF hε, lmap_coeff] at h1
    rw [← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
      HahnSeries.ofPowerSeries_apply_coeff, Risch.GC.K.xPS, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul_X_pow, if_neg (by omega), if_pos rfl, zero_add] at h1
    exact hc ((map_eq_zero_iff _ (ρ : Kμ →+* Ck).injective).1 h1)
  obtain ⟨q, hq⟩ := hplace g hgx
  refine ⟨q, 1, ⟨le_rfl, fun a j ha hval => ?_⟩, fun c => ?_⟩
  · have hψa : ψ a ≠ 0 := (_root_.map_ne_zero _).2 ha
    have hεa : ε (ψ a) ≠ 0 := (_root_.map_ne_zero _).2 hψa
    have hlog := Risch.GC.K.orderTop_eq_log hε v hv (ψ a) hψa
    rw [hval, WithZero.log_exp, neg_neg] at hlog
    rw [hq, hg, RingHom.comp_apply, (order_lmap _ hεa).2, Nat.cast_one, one_mul]
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hεa] at hlog
    exact_mod_cast hlog
  · rw [hq, RingEquiv.apply_symm_apply]
    refine ⟨by simpa [hg] using Risch.G5.K.spec_nonnegK hv (ρ : Kμ →+* Ck) c, ?_⟩
    rw [hg, RingHom.comp_apply, lmap_coeff, ← hψ0c]
    exact hρ c

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every place over a checked fibre** (`fibre_complete` and `reads_of_exp`). -/
theorem reads_of_fibre {D : Curve K} [Fact (Irreducible D.toPolyK)] (E : FF C →+* L) (ψ : FF C ≃+* FF D)
    (τ : K →+* Ck)
    (hplace : ∀ g : FF D →+* LaurentSeries Ck, (∀ r : Ck, g (xF D) ≠ algebraMap Ck (LaurentSeries Ck) r) →
      ∃ q : DPlace Ck L, ∀ a, q.φ (E a) = g (ψ a))
    (S : IrrCertSystem K W) {Bd : OrderBasis K} {mcd : MaxCert K} (hB : checkMax D Bd mcd = true)
    {fw : Risch.GC.K.FibreWK K W} (hfib : Risch.GC.K.checkFibreK S D Bd fw = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) (hlo : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly fw.π})) :
    ReadsAt E ψ τ v := by
  obtain ⟨P, -, hexp, -, hcomp⟩ := Risch.GC.K.fibre_complete S D Bd mcd hB fw hfib
  obtain ⟨i, hi⟩ := hcomp v.asIdeal v.isPrime hlo
  obtain ⟨ε, hε, hv⟩ := hexp i
  have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfib).1 (fw.places.get i) (List.get_mem _ _))
  haveI : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  rw [← hi] at hv
  exact reads_of_exp E ψ τ hplace hε (Risch.GC.K.ev_c_ne (Risch.GC.K.monic_of_lc pc.μlc) pc.c_unit) pc.e_pos v hv

/-- A place containing an irreducible `π(x)` lies over `(π)`. -/
lemma liesOver_of_mem {D : Curve K} [Fact (Irreducible D.toPolyK)] (v : HeightOneSpectrum (Risch.GC.K.OC D))
    {π : K[X]} (hπ : Irreducible π) (hmem : algebraMap K[X] (Risch.GC.K.OC D) π ∈ v.asIdeal) :
    v.asIdeal.LiesOver (Ideal.span {π}) := by
  constructor
  haveI : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  refine (Ideal.IsMaximal.eq_of_le inferInstance ?_ ?_)
  · exact Ideal.comap_ne_top _ v.isPrime.ne_top
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmem

end Fibre

section ReadQ

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] [Fact (Irreducible inp.C.toPolyK)]

/-- C6-3's `phiC` is `embR`. -/
lemma phiC_eq_embR (R : AlgReal inp Ck L) (hC : CHyp inp.C) : phiC R hC = M1.embR R := by
  refine Risch.GCInt.ffHom_ext ?_ ?_
  · have h1 := phiC_alg R hC Polynomial.X
    rw [aeval_X] at h1
    rw [M1.embR_x, ← h1]; rfl
  · rw [phiC_yF, M1.embR_y]

/-- A `DPlace` from a ring hom of `FF C` with non-constant `x` (GI's `exists_place_of_hom`). -/
lemma place_of_homQ (R : AlgReal inp Ck L) (hC : CHyp inp.C) (g : FF inp.C →+* LaurentSeries Ck)
    (hs : ∀ r : Ck, g (xF inp.C) ≠ algebraMap Ck (LaurentSeries Ck) r) :
    ∃ q : DPlace Ck L, ∀ a, q.φ (M1.embR R a) = g a := by
  obtain ⟨q, hq⟩ := (toGC R hC).exists_place_of_hom g hs
  refine ⟨q, fun a => ?_⟩
  have h := RingHom.congr_fun hq a
  rw [← phiC_eq_embR R hC]
  exact h

/-- `fibreC2` is over `π`. -/
lemma fibreC2_π {W : Type} [Inhabited W] (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ)
    (B : OrderBasis ℚ) (mc : MaxCert ℚ) (π : PQ) : (C2.fibreC2 F S C B mc π).π = π := by
  unfold C2.fibreC2
  split
  · rfl
  · simp only [C2.fibreTr, Risch.AlgC.M4.P6.fibreP, Risch.AlgC.M4.P6.fibreQP, Risch.AlgC.M4.P6.fibreNFP]
    split_ifs <;> rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every finite place of `C`** (C2's fibre over the place's prime, `checkFibre_fibreC2`). -/
theorem readsQ_fin (R : AlgReal inp Ck L) (hC : CHyp inp.C) {B Bi : OrderBasis} {mc mci : MaxCert}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (v : HeightOneSpectrum (Risch.GC.K.OC inp.C)) :
    ReadsAt (M1.embR R) (RingEquiv.refl (FF inp.C)) (algebraMap ℚ Ck) v := by
  classical
  have hB := C5c.accept_checkMax hA
  have hmax := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure inp.C B mc hB
  obtain ⟨π, hπm, hπi, hπv⟩ := M4.P7.exists_irr_mem inp.C v
  set πc : PQ := CPolynomial.ringEquiv.symm π with hπc
  have htp : CPolynomial.toPoly πc = π := by
    rw [hπc, ← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
  have hlc : πc.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly, htp]; exact hπm
  have hfib := C2.checkFibre_fibreC2 F2.factorSystemNF Risch.GC.K.irrQZ hB hmax hspan πc hlc (htp ▸ hπi)
  refine reads_of_fibre _ _ _ (fun g hg => ?_) Risch.GC.K.irrQZ hB hfib v ?_
  · obtain ⟨q, hq⟩ := place_of_homQ R hC g hg; exact ⟨q, fun a => hq a⟩
  · rw [fibreC2_π, htp]; exact liesOver_of_mem v hπi hπv

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every infinite place of `C`** (C2's fibre over `t` on `C.atInf`, through `phiInf`). -/
theorem readsQ_inf (R : AlgReal inp Ck L) (hC : CHyp inp.C) (w : Risch.GC.K.InfPlace inp.C) :
    ReadsAt (M1.embR R) (Risch.GC.K.phiInf inp.C) (algebraMap ℚ Ck) w.1 := by
  classical
  have hirrI : Irreducible inp.C.atInf.toPolyK := Fact.out
  have hnI : 2 ≤ inp.C.atInf.n := hC.hn
  have hlI : inp.C.atInf.low.length = inp.C.atInf.n := Risch.GC.R2.atInf_low_length inp.C
  obtain ⟨Bi, mci, -, hBi⟩ := Risch.GC.R2.round2_total hnI hlI
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr inp.C.atInf hirrI hnI hlI)
  have hmax := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspan := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi mci hBi
  have htp : CPolynomial.toPoly (pX : PQ) = Polynomial.X := by rw [pX, CPolynomial.X_toPoly]
  have hlc : (pX : PQ).leadingCoeff = 1 := by
    rw [CPolynomial.leadingCoeff_toPoly, htp]; exact Polynomial.monic_X
  have hfib := C2.checkFibre_fibreC2 F2.factorSystemNF Risch.GC.K.irrQZ hBi hmax hspan pX hlc
    (htp ▸ Polynomial.irreducible_X)
  refine reads_of_fibre _ _ _ (fun g hg => ?_) Risch.GC.K.irrQZ hBi hfib w.1 ?_
  · have hg' : ∀ r : Ck, (g.comp (Risch.GC.K.phiInf inp.C : FF inp.C →+* FF inp.C.atInf)) (xF inp.C) ≠
        algebraMap Ck (LaurentSeries Ck) r := by
      intro r hr
      rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_xF, map_inv₀] at hr
      apply hg r⁻¹
      rw [map_inv₀, ← hr, inv_inv]
    obtain ⟨q, hq⟩ := place_of_homQ R hC _ hg'
    exact ⟨q, fun a => hq a⟩
  · rw [fibreC2_π, htp]; exact liesOver_of_mem w.1 Polynomial.irreducible_X w.2

end ReadQ

end Risch.GC.C6c
