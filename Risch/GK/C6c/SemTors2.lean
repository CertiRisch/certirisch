import Risch.GK.C6c.SemTors

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the structure argument by coordinates, part 2

See `Risch/GK/C6c/SemTors.lean` for the provenance. This file: the descent's inputs for `E = phiK`
(`coordK`, `reads_of_expK`, `reads_of_fibreK`, `readsK_fin`, `readsK_inf`), `res_unseen_K`, Trager's span step over
`AlgRealK` (`trager_span_anyK`), the coordinate functional `lamK`, and **`torsion_of_elementary_K`** (S9 by
coordinates). Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Module Risch Risch.GC Risch.AlgCK Risch.GK.GCInt IsDedekindDomain Risch.Hyp
  Risch.Hyp.Laurent
open Risch.GCInt (DPlace lmap NN)
open Risch.GC.C6c (ReadsAt DOverV DOverG principal_descent_gen kconst_of_accept liesOver_of_mem)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local instance instFactMonicSTo2 (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-! ## Readings from an expansion, for embeddings fixing `K` -/

section Reads

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L] {C : Curve K} [Fact (Irreducible C.toPolyK)] {W : Type} [Inhabited W]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings from an expansion** (C6c's `reads_of_exp`, asking `hplace` only for ring homs fixing `K` through
`τ`). -/
theorem reads_of_expK {D : Curve K} [Fact (Irreducible D.toPolyK)] (E : FF C →+* L) (ψ : FF C ≃+* FF D)
    (τ : K →+* Ck)
    (hplace : ∀ g : FF D →+* LaurentSeries Ck, (∀ a : K, g (algebraMap K (FF D) a) = HahnSeries.C (τ a)) →
      (∀ r : Ck, g (xF D) ≠ algebraMap Ck (LaurentSeries Ck) r) →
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
  have hKμ : ∀ c : K, algebraMap K Kμ c = ψ1 (algebraMap K (Risch.GC.K.OC D ⧸ v.asIdeal) c) := fun c => by
    rw [← Ideal.Quotient.mk_algebraMap, hψ1, Ideal.Quotient.lift_mk, hψ0, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply K K[X] (Risch.GC.K.OC D), Polynomial.algebraMap_eq, hsg,
      Risch.GC.K.sigma_algebraMap, Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
      PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
  have : IsScalarTower K (Risch.GC.K.OC D ⧸ v.asIdeal) Kμ := IsScalarTower.of_algebraMap_eq hKμ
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
    simp only [hg, RingHom.comp_apply, Risch.GC.K.eps_xF hε, Risch.GCInt.lmap_coeff] at h1
    rw [← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
      HahnSeries.ofPowerSeries_apply_coeff, Risch.GC.K.xPS, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul_X_pow, if_neg (by omega), if_pos rfl, zero_add] at h1
    exact hc ((map_eq_zero_iff _ (ρ : Kμ →+* Ck).injective).1 h1)
  have hgK : ∀ a : K, g (algebraMap K (FF D) a) = HahnSeries.C (τ a) := fun a => by
    have h1 := hε.2.2.2 a
    simp only [RingEquiv.refl_apply] at h1
    rw [hg, RingHom.comp_apply, h1]
    ext n
    rw [Risch.GCInt.lmap_coeff, HahnSeries.C_apply, HahnSeries.C_apply]
    by_cases hn : n = 0
    · subst hn
      rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same, hKμ]
      show ρ (algebraMap (Risch.GC.K.OC D ⧸ v.asIdeal) Kμ _) = _
      rw [ρ.commutes]
      show σ (algebraMap K (Risch.GC.K.OC D ⧸ v.asIdeal) a) = τ a
      rw [← hστ a]
      rfl
    · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne hn, map_zero]
  obtain ⟨q, hq⟩ := hplace g hgK hgx
  refine ⟨q, 1, ⟨le_rfl, fun a j ha hval => ?_⟩, fun c => ?_⟩
  · have hψa : ψ a ≠ 0 := (_root_.map_ne_zero _).2 ha
    have hεa : ε (ψ a) ≠ 0 := (_root_.map_ne_zero _).2 hψa
    have hlog := Risch.GC.K.orderTop_eq_log hε v hv (ψ a) hψa
    rw [hval, WithZero.log_exp, neg_neg] at hlog
    rw [hq, hg, RingHom.comp_apply, (Risch.GCInt.order_lmap _ hεa).2, Nat.cast_one, one_mul]
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hεa] at hlog
    exact_mod_cast hlog
  · rw [hq, RingEquiv.apply_symm_apply]
    refine ⟨by simpa [hg] using Risch.G5.K.spec_nonnegK hv (ρ : Kμ →+* Ck) c, ?_⟩
    rw [hg, RingHom.comp_apply, Risch.GCInt.lmap_coeff, ← hψ0c]
    exact hρ c

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every place over a checked fibre** (C6c's `reads_of_fibre`, `hplace` only for `g` fixing `K`). -/
theorem reads_of_fibreK {D : Curve K} [Fact (Irreducible D.toPolyK)] (E : FF C →+* L) (ψ : FF C ≃+* FF D)
    (τ : K →+* Ck)
    (hplace : ∀ g : FF D →+* LaurentSeries Ck, (∀ a : K, g (algebraMap K (FF D) a) = HahnSeries.C (τ a)) →
      (∀ r : Ck, g (xF D) ≠ algebraMap Ck (LaurentSeries Ck) r) →
      ∃ q : DPlace Ck L, ∀ a, q.φ (E a) = g (ψ a))
    (S : Risch.AlgC.IrrCertSystem K W) {Bd : OrderBasis K} {mcd : MaxCert K} (hB : checkMax D Bd mcd = true)
    {fw : Risch.GC.K.FibreWK K W} (hfib : Risch.GC.K.checkFibreK S D Bd fw = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) (hlo : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly fw.π})) :
    ReadsAt E ψ τ v := by
  obtain ⟨P, -, hexp, -, hcomp⟩ := Risch.GC.K.fibre_complete S D Bd mcd hB fw hfib
  obtain ⟨i, hi⟩ := hcomp v.asIdeal v.isPrime hlo
  obtain ⟨ε, hε, hv⟩ := hexp i
  have pc := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfib).1 (fw.places.get i) (List.get_mem _ _))
  haveI : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  rw [← hi] at hv
  exact reads_of_expK E ψ τ hplace hε (Risch.GC.K.ev_c_ne (Risch.GC.K.monic_of_lc pc.μlc) pc.c_unit) pc.e_pos v hv

end Reads

/-! ## The descent's inputs for `E = phiK` -/

section Inputs

variable [ClassCBase K] [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

open Risch.GK.C4 (Fk Sk FDk)

/-- **Coordinates over `K`** (the descent's `hcoord` for `E = phiK`). -/
theorem coordK (hC : CHypK inp.C) {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (z : L)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :
    ∃ (H : K[X]) (m : ℕ) (bb : Fin m → FF inp.C) (P : Fin m → Ck[X]), H ≠ 0 ∧
      phiK R hC (algebraMap K[X] (FF inp.C) H) * z = ∑ k, aeval R.x (P k) * phiK R hC (bb k) := by
  classical
  obtain ⟨A, Bc, H, hH, hab⟩ := exists_bezoutK inp.C
  have hB := checkMax_of_acceptK hA
  have hx0 : R.x ≠ 0 := fun h => by
    have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
  have hv : ∀ p : DPlace Ck L, NN (p.φ (toGK R hC).x) → NN (p.φ z) := by
    intro p hp
    have hφx : p.φ R.x ≠ 0 := (_root_.map_ne_zero _).2 hx0
    rcases hp with h | h
    · exact absurd h hφx
    · by_cases hz0 : p.φ z = 0
      · exact Or.inl hz0
      · exact Or.inr (hz p h)
  obtain ⟨N, P, hP⟩ := poly_coords_of_bezoutK (toGK R hC) hB hab z hv
  refine ⟨H ^ N, inp.C.n, fun k => Risch.GC.K.bE inp.C B k, P, pow_ne_zero _ hH, ?_⟩
  rw [phiK_alg]
  have e : ∀ k : Fin inp.C.n, phiK R hC (Risch.GC.K.bE inp.C B k) = (toGK R hC).bL B k := fun k =>
    (toGK R hC).toFF_bE B k
  simp only [e]
  exact hP

/-- A `DPlace` from a ring hom of `FF C` fixing `K`, with non-constant `x` (GK's `exists_place_of_hom`). -/
lemma place_of_homK (hC : CHypK inp.C) (g : FF inp.C →+* LaurentSeries Ck)
    (hgK : ∀ a : K, g (algebraMap K (FF inp.C) a) = HahnSeries.C (algebraMap K Ck a))
    (hs : ∀ r : Ck, g (xF inp.C) ≠ algebraMap Ck (LaurentSeries Ck) r) :
    ∃ q : DPlace Ck L, ∀ a, q.φ (phiK R hC a) = g a := by
  obtain ⟨q, hq⟩ := (toGK R hC).exists_place_of_hom g
    (fun a => by rw [hgK, laurent_algebraMap_K]) hs
  exact ⟨q, fun a => RingHom.congr_fun hq a⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every finite place of `C`** (C2's fibre over the place's prime, over `K`). -/
theorem readsK_fin (hC : CHypK inp.C) {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (v : HeightOneSpectrum (Risch.GC.K.OC inp.C)) :
    ReadsAt (phiK R hC) (RingEquiv.refl (FF inp.C)) (algebraMap K Ck) v := by
  classical
  have hB := checkMax_of_acceptK hA
  have hmax := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure inp.C B mc hB
  obtain ⟨π, hπm, hπi, hπv⟩ := Risch.AlgC.M4.P7.exists_irr_mem inp.C v
  set πc : Poly K := CPolynomial.ringEquiv.symm π with hπc
  have htp : CPolynomial.toPoly πc = π := by
    rw [hπc, ← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
  have hlc : πc.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly, htp]; exact hπm
  have hfib := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hB hmax hspan πc hlc (htp ▸ hπi)
  refine reads_of_fibreK _ _ _ (fun g hgK hg => ?_) (Sk K) hB hfib v ?_
  · obtain ⟨q, hq⟩ := place_of_homK R hC g hgK hg; exact ⟨q, fun a => hq a⟩
  · rw [Risch.GK.C2.fibreC2_π, htp]; exact liesOver_of_mem v hπi hπv

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every infinite place of `C`** (C2's fibre over `t` on `C.atInf`, over `K`). -/
theorem readsK_inf (hC : CHypK inp.C) (w : Risch.GC.K.InfPlace inp.C) :
    ReadsAt (phiK R hC) (Risch.GC.K.phiInf inp.C) (algebraMap K Ck) w.1 := by
  classical
  have hirrI : Irreducible inp.C.atInf.toPolyK := Fact.out
  have hnI : 2 ≤ inp.C.atInf.n := hC.hn
  have hlI : inp.C.atInf.low.length = inp.C.atInf.n := Risch.GC.R2.atInf_low_length inp.C
  obtain ⟨Bi, mci, -, hBi⟩ := Risch.GC.R2.round2_total hnI hlI
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr inp.C.atInf hirrI hnI hlI)
  have hmax := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspan := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi mci hBi
  have htp : CPolynomial.toPoly (pXK : Poly K) = Polynomial.X := by rw [pXK, CPolynomial.X_toPoly]
  have hlc : (pXK : Poly K).leadingCoeff = 1 := by
    rw [CPolynomial.leadingCoeff_toPoly, htp]; exact Polynomial.monic_X
  have hfib := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hBi hmax hspan pXK hlc
    (htp ▸ Polynomial.irreducible_X)
  refine reads_of_fibreK _ _ _ (fun g hgK hg => ?_) (Sk K) hBi hfib w.1 ?_
  · obtain ⟨q, hq⟩ := (toGK R hC).exists_place_of_homInf g (fun a => by rw [hgK, laurent_algebraMap_K]) hg
    exact ⟨q, fun a => RingHom.congr_fun hq a⟩
  · rw [Risch.GK.C2.fibreC2_π, htp]; exact liesOver_of_mem w.1 Polynomial.irreducible_X w.2

/-- **Residues vanish where nothing is seen** (C6c's `res_unseen_C` over `K`). -/
theorem res_unseen_K (hC : CHypK inp.C) (q : DPlace Ck L)
    (hq : ∀ a : FF inp.C, a ≠ 0 → (q.φ (phiK R hC a)).order = 0) : q.res R.gVal = 0 := by
  have hx0 : R.x ≠ 0 := fun h => by
    have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
  have hxe : phiK R hC (xF inp.C) = R.x := by rw [Risch.GC.K.xF_eq_algebraMap, phiK_alg, aeval_X]
  have hxF0 : xF inp.C ≠ 0 := fun h => hx0 (by rw [← hxe, h, map_zero])
  have hNNx : NN (q.φ R.x) := Or.inr (by rw [← hxe, hq _ hxF0])
  have hw : q.w = ld (q.φ R.x) := DPlace_w_eqK R q
  have hNNw : NN q.w := by
    rw [hw]
    by_cases h : ld (q.φ R.x) = 0
    · exact Or.inl h
    · exact Or.inr (Risch.GCInt.order_ld_nonneg hNNx h)
  have hNNg : NN (q.φ R.gVal) := by
    rw [← phiK_gF R hC]
    by_cases h : gFK inp = 0
    · left; rw [h, map_zero, map_zero]
    · right; rw [hq _ h]
  rw [DPlace.res]
  exact Risch.GCInt.res_eq_zero_of_NN (Risch.GCInt.NN_mul hNNg hNNw)

end Inputs

/-! ## Trager's span step and the coordinate functional -/

section Trager

universe u

set_option linter.unusedVariables false in
/-- **Trager's span step** over `AlgRealK` (`M4.P8.trager_span_any`, which reads only the realization's constants). -/
theorem trager_span_anyK {inp : AlgInputK K} {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    (L : Type) [Field L] [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] (R : AlgRealK inp Ck L) (r : L)
    (hel : HasElementaryIntegralAnyConstants L r) (lam : Ck →ₗ[ℚ] ℚ) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L, ((p.φ u).order : ℚ) = (m : ℚ) * lam (p.res r) := by
  classical
  obtain ⟨ι, _, cc, hcc, u, v, hf⟩ :=
    Risch.liouville_anyConstants (Risch.GCInt.constantsAlgClosed_of R.const R.constants) hel
  choose γ hγ using fun i => R.constants (cc i) (hcc i)
  set u' : ι → L := fun i => if u i = 0 then 1 else u i with hu'def
  have hu' : ∀ i, u' i ≠ 0 := fun i => by
    simp only [hu'def]; split_ifs with h
    · exact one_ne_zero
    · exact h
  have hlu : ∀ i, Differential.logDeriv (u' i) = Differential.logDeriv (u i) := fun i => by
    simp only [hu'def]; split_ifs with h
    · rw [h, Differential.logDeriv_one, Differential.logDeriv_zero]
    · rfl
  have hfF : r = ∑ i, algebraMap Ck L (γ i) * Differential.logDeriv (u' i) + v′ := by
    rw [hf]; congr 1; apply Finset.sum_congr rfl; intro i _
    rw [hlu i, hγ i]
  have hres : ∀ q : DPlace Ck L, q.res r = ∑ i, γ i * (((q.φ (u' i)).order : ℤ) : Ck) := fun q => by
    rw [hfF, DPlace.res_add, DPlace.res_deriv, add_zero, DPlace.res_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [DPlace.res_const_mul]
    congr 1
    show q.res ((u' i)′ / u' i) = _
    rw [q.res_logDeriv (hu' i)]
  have hlint : ∀ n : ℤ, ∀ z : Ck, lam (z * (n : Ck)) = n * lam z := fun n z => by
    rw [show (z * (n : Ck)) = (n : ℚ) • z by rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
  obtain ⟨D, hD, hn⟩ := Risch.Hyp.exists_common_den Finset.univ fun i => lam (γ i)
  choose nn hnn using fun i => hn i (Finset.mem_univ i)
  refine ⟨D, ∏ i, u' i ^ nn i, hD, Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu' i), fun p => ?_⟩
  have hord : (p.φ (∏ i, u' i ^ nn i)).order = ∑ i, nn i * (p.φ (u' i)).order := by
    rw [map_prod, Risch.Hyp.order_prod' _ _ fun i _ => by
      rw [map_zpow₀]; exact zpow_ne_zero _ ((_root_.map_ne_zero _).2 (hu' i))]
    apply Finset.sum_congr rfl; intro i _
    rw [map_zpow₀, Risch.Hyp.order_zpow' ((_root_.map_ne_zero _).2 (hu' i))]
  rw [hord, hres p, map_sum]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [hlint, mul_comm ((D : ℕ) : ℚ), mul_assoc, ← hnn i, mul_comm]

variable [ClassCBase K]

/-- `coordQ(·)ⱼ` as a ℚ-linear map. -/
def coordLin (j : Fin (ClassCBase.d K)) : K →ₗ[ℚ] ℚ where
  toFun k := ClassCBase.coordQ k j
  map_add' a b := by rw [ClassCBase.coordQ_add]; rfl
  map_smul' q a := by
    rw [Rat.smul_def, ClassCBase.coordQ_ratMul]; rfl

/-- **The coordinate functional** `λⱼ : Ck → ℚ`, ℚ-linear, with `λⱼ(k) = coordQ(k)ⱼ` on `K` (an extension of
`coordQ(·)ⱼ` along the injective `K →ₗ[ℚ] Ck`). -/
lemma exists_lamK (Ck : Type) [Field Ck] [CharZero Ck] [Algebra K Ck] (j : Fin (ClassCBase.d K)) :
    ∃ lam : Ck →ₗ[ℚ] ℚ, ∀ k : K, lam (algebraMap K Ck k) = ClassCBase.coordQ k j := by
  let ι : K →ₗ[ℚ] Ck := (Algebra.linearMap K Ck).restrictScalars ℚ
  have hinj : LinearMap.ker ι = ⊥ :=
    LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective K Ck)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ι hinj
  refine ⟨(coordLin j).comp g, fun k => ?_⟩
  have := LinearMap.congr_fun hg k
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
  show coordLin j (g (ι k)) = _
  rw [this]; rfl

end Trager

/-! ## S9 by coordinates -/

section Torsion

variable [ClassCBase K] [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

/-- **S9 over `K`, by coordinates (`torsion_of_elementary_K`).** If `g` has an elementary integral and, at every
`DPlace` over a place `Q` with index `e`, `res_p(g) = e·q` with `m·coordQ(q)ⱼ = D(Q)` (S1's conclusion for the
coordinate divisor `D`, `resDivK_res`), then a positive multiple of `D` is principal on `C`. -/
theorem torsion_of_elementary_K (hC : CHypK inp.C) {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (j : Fin (ClassCBase.d K)) (m : ℕ)
    (hel : HasElementaryIntegralAnyConstants L R.gVal) (D : Risch.GC.K.Divisor inp.C)
    (hS1 : ∀ (p : DPlace Ck L) (Q : Risch.GC.K.Place inp.C) (e : ℕ), DOverK R hC p Q e →
      ∃ q : K, p.res R.gVal = (e : Ck) * algebraMap K Ck q ∧ (D Q : ℚ) = m * ClassCBase.coordQ q j) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel inp.C (N • D) 0 a := by
  classical
  obtain ⟨lam, hlam⟩ := exists_lamK Ck j
  obtain ⟨m', u, hm', hu, hordu⟩ := trager_span_anyK L R R.gVal hel lam
  have hlamN : ∀ (n : ℕ) (z : Ck), lam ((n : Ck) * z) = n * lam z := fun n z => by
    rw [show (n : Ck) * z = (n : ℚ) • z by rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ m)).order = (m : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have hord : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place inp.C) (e : ℕ), DOverG (phiK R hC) q Q e →
      (q.φ (u ^ m)).order = (e : ℤ) * (m' • D) Q := by
    intro q Q e hqQ
    obtain ⟨qq, hres, hD⟩ := hS1 q Q e hqQ
    have h2 := hordu q
    have h3 : lam (q.res R.gVal) = (e : ℚ) * ClassCBase.coordQ qq j := by
      rw [hres, hlamN, hlam]
    rw [hφpow, Finsupp.smul_apply, nsmul_eq_mul]
    have h4 : (((m : ℤ) * (q.φ u).order : ℤ) : ℚ) = (((e : ℤ) * ((m' : ℤ) * D Q) : ℤ) : ℚ) := by
      push_cast
      rw [h2, h3, hD]
      ring
    exact_mod_cast h4
  have hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (phiK R hC a)).order = 0) →
      (q.φ (u ^ m)).order = 0 := by
    intro q hq
    have h2 := hordu q
    rw [res_unseen_K R hC q hq, map_zero, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]
  have hxe : phiK R hC (xF inp.C) = R.x := by rw [Risch.GC.K.xF_eq_algebraMap, phiK_alg, aeval_X]
  obtain ⟨a, ha⟩ := principal_descent_gen (phiK R hC) (algebraMap K Ck) R.x (phiK_const R hC) hxe
    (readsK_fin R hC hA) (readsK_inf R hC) (coordK R hC hA) (kconst_of_accept hA) (m' • D) (u ^ m)
    (pow_ne_zero _ hu) hord hunseen
  exact ⟨m', hm', a, ha⟩

end Torsion

end Risch.GK.C6c
