import Risch.GC.C6c3b.InfIncl
import Risch.GC.C6c3b.InfExp
import Risch.GC.C6c3b.FinPull

/-!
# ADR 0065 C6c-3b D2–D4 and the infinite case of S10 (gate facts as hypotheses)

`redSuppC_pullback_inf'`: S10's infinite case, `redDivK D Q' = D₀ Q` for an infinite place `Q'` of `C̄` over an
infinite place `Q` of `C₀`, with the gate's facts as explicit hypotheses (as `redSuppC_pullback_fin'`; A2 will
discharge them once the amended `redGateC`/`redAll` land).

* **Generic** (any perfect field): `val_xF_inr`, `eInf_eq_e` (a checked witness over `t` names a place with
  `eInf = e`), `val_poly_inr`/`divOf_poly_inr` (`ord_w p(x) = −deg p · e_w`, no characteristic hypothesis).
* **Transport (D4)**: `ιInf` (`φ_C̄ ∘ ιF ∘ φ_{C₀}⁻¹`), `relMap_atInf`, `val_ιInf`; `atInf_rcC_of_infExp` (with G1,
  `C₀.atInf = rcC (C.atInf)`); `latKKi_eq_map`; **`redIdealInfK_le_of_val`** (B4 at infinity, through `incl_two`:
  the generators read `Bi`, the witnesses were checked against `Bs`).
* **Counting**: `sum_xInf_le`, `redPlace_inf_eq_one_of` (S6, `redDiv_xInf`, gives the identity at infinity),
  `redPlace_fin_inf_eq_zero` (D2: a finite place over `π` contributes `0` at an infinite `Q'`, from
  `redDiv_divOf_poly` and S6).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.C5c Polynomial IsDedekindDomain
open Risch.GC.C6 (RedData PI rc rcL IL rcC rcB rcMC IC IB IMC)
open Risch.GC.C6c.Ord (redP0 redPlaceAt redFibre redSuppC facZp intPlace intP RelMap0 irrZp RabW)
open Risch.GC.C6c.Gate.GateD (plOf)
open Risch.GC.C6c.Gate (ModRed)
open Risch.GC.C5c.OverK (redCurveK redBasisK redK IntK IntP redPlaceK redDivK redIdealInfK latQKi latKKi)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

/-! ## Generic facts at infinity -/

section Generic

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {W' : Type} [Inhabited W'] {S : IrrCertSystem F W'}
  {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]

/-- `x` at an infinite place: `v(x) = exp(e)`. -/
lemma val_xF_inr (w : Risch.GC.K.InfPlace D) :
    Risch.GC.K.Place.val D (.inr w) (xF D) = WithZero.exp (eInf D w : ℤ) := by
  show w.1.valuation (FF D.atInf) (Risch.GC.K.phiInf D (xF D)) = _
  rw [Risch.GC.K.phiInf_xF, map_inv₀, val_xF_atInf, ← WithZero.exp_neg, neg_neg]

/-- **A checked witness over `t` names a place with `eInf = e`.** -/
theorem eInf_eq_e {B : OrderBasis F} {w : Risch.GC.K.PlaceWK F W'}
    (hw : Risch.GC.K.checkPlaceK S D.atInf B pXK w = true) (w0 : Risch.GC.K.InfPlace D)
    (hP : Risch.GC.K.PlaceIs D.atInf w w0.1.asIdeal) : eInf D w0 = w.e := by
  have pc := Risch.GC.K.placeCheck_of hw
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hP
  have hX : tp (pXK : Poly F) = Polynomial.X := by rw [pXK, CPolynomial.X_toPoly]
  have key : ∀ k, algebraMap F[X] (Risch.GC.K.OC D.atInf) Polynomial.X ∈ w0.1.asIdeal ^ k ↔ k ≤ w.e := fun k => by
    rw [X_pow_dvd_of_mem_pow hε hv, Risch.GC.K.sigma_algebraMap, ← hX, Risch.GC.K.X_pow_dvd_rho_pi pc]
  have hr : algebraMap F[X] (Risch.GC.K.OC D.atInf) Polynomial.X ≠ 0 := tInf_ne_zero D
  have h1 := intValuation_eq_of_mem w0.1 hr w.e ((key _).2 le_rfl) (fun h => by have := (key _).1 h; omega)
  have h2 := val_xF_atInf D w0
  rw [xF_atInf_eq, IsScalarTower.algebraMap_apply F[X] (Risch.GC.K.OC D.atInf) (FF D.atInf),
    HeightOneSpectrum.valuation_of_algebraMap, h1, WithZero.exp_inj, neg_inj] at h2
  exact_mod_cast h2.symm

/-- **A nonzero polynomial at an infinite place**: `v(p(x)) = exp(deg p · e)` (any characteristic). -/
theorem val_poly_inr (w : Risch.GC.K.InfPlace D) {g : F[X]} (hg : g ≠ 0) :
    Risch.GC.K.Place.val D (.inr w) (algebraMap F[X] (FF D) g) = WithZero.exp ((g.natDegree : ℤ) * eInf D w) := by
  show w.1.valuation (FF D.atInf) (Risch.GC.K.phiInf D (algebraMap F[X] (FF D) g)) = _
  set r := reflect g.natDegree g
  have hre := Risch.GC.C5c.OverK.alg_reflect_eq (D := D) g (le_refl g.natDegree)
  -- `r(t)` is a unit at `w`: its constant term is `g`'s leading coefficient
  have hr0 : r.coeff 0 = g.leadingCoeff := by
    rw [coeff_reflect, revAt_zero]; rfl
  have hnot : algebraMap F[X] (Risch.GC.K.OC D.atInf) r ∉ w.1.asIdeal := by
    intro hmem
    obtain ⟨h, hh⟩ := Polynomial.X_dvd_sub_C (p := r)
    have hX : algebraMap F[X] (Risch.GC.K.OC D.atInf) (r - Polynomial.C (r.coeff 0)) ∈ w.1.asIdeal := by
      rw [hh, map_mul]; exact Ideal.mul_mem_right _ _ w.2
    have hC : algebraMap F[X] (Risch.GC.K.OC D.atInf) (Polynomial.C (r.coeff 0)) ∈ w.1.asIdeal := by
      have := w.1.asIdeal.sub_mem hmem hX
      rwa [← map_sub, sub_sub_cancel] at this
    have hu : IsUnit (algebraMap F[X] (Risch.GC.K.OC D.atInf) (Polynomial.C (r.coeff 0))) := by
      refine IsUnit.map _ (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 ?_))
      rw [hr0]; exact leadingCoeff_ne_zero.2 hg
    exact w.1.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hC hu)
  have h1 : w.1.valuation (FF D.atInf) (algebraMap F[X] (FF D.atInf) r) = 1 := by
    rw [IsScalarTower.algebraMap_apply F[X] (Risch.GC.K.OC D.atInf) (FF D.atInf),
      HeightOneSpectrum.valuation_of_algebraMap]
    exact (w.1.intValuation_eq_one_iff).2 hnot
  rw [hre, map_mul, map_pow, val_xF_atInf] at h1
  rw [eq_inv_of_mul_eq_one_right h1, ← WithZero.exp_nsmul, ← WithZero.exp_neg]
  congr 1
  simp

/-- `ord_w(p(x)) = −deg p · e_w`. -/
theorem divOf_poly_inr (w : Risch.GC.K.InfPlace D) {g : F[X]} (hg : g ≠ 0) :
    divOf D (algebraMap F[X] (FF D) g) (algebraMap_poly_ne_zero hg) (.inr w) = -((g.natDegree : ℤ) * eInf D w) := by
  rw [divOf_eq_iff, val_poly_inr w hg, neg_neg]

end Generic

/-! ## D4: transport between the charts at infinity -/

section Transport

variable {F F' : Type} [Field F] [DecidableEq F] [PerfectField F] [Field F'] [DecidableEq F'] [PerfectField F']
  {ι : F →+* F'} {C : Curve F} {C' : Curve F'} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C'.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)] [Algebra.IsSeparable (RatFunc F') (FF C')]

/-- `ιF` on the charts at infinity: `φ_{C'} ∘ ιF ∘ φ_C⁻¹`. -/
noncomputable def ιInf (C : Curve F) (C' : Curve F') [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C'.toPolyK)]
    [Algebra.IsSeparable (RatFunc F) (FF C)] [Algebra.IsSeparable (RatFunc F') (FF C')] (ιF : FF C →+* FF C') :
    FF C.atInf →+* FF C'.atInf :=
  (Risch.GC.K.phiInf C').toRingHom.comp (ιF.comp (Risch.GC.K.phiInf C).symm.toRingHom)

lemma phiInf_symm_x : (Risch.GC.K.phiInf C).symm (xF C.atInf) = (xF C)⁻¹ := by
  rw [RingEquiv.symm_apply_eq, map_inv₀, Risch.GC.K.phiInf_xF, inv_inv]

lemma phiInf_symm_y : (Risch.GC.K.phiInf C).symm (yF C.atInf) = yF C * ((xF C) ^ C.infExp)⁻¹ := by
  rw [RingEquiv.symm_apply_eq, map_mul, map_inv₀, map_pow, Risch.GC.K.phiInf_xF, Risch.GC.K.phiInf_yF]
  have h0 : xF C.atInf ≠ 0 := xF_atInf_ne_zero C
  field_simp
  rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), mul_one]

/-- **`ιInf` is a `RelMap0`** when the two curves have the same `infExp`. -/
theorem relMap_atInf {ιF : FF C →+* FF C'} (h : RelMap0 ι C C' ιF) (hE : C'.infExp = C.infExp) :
    RelMap0 ι C.atInf C'.atInf (ιInf C C' ιF) := by
  refine ⟨?_, ?_, fun c => ?_⟩
  · simp only [ιInf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_symm_x,
      map_inv₀, h.1, Risch.GC.K.phiInf_xF, inv_inv]
  · simp only [ιInf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_symm_y,
      map_mul, map_inv₀, map_pow, h.1, h.2.1, Risch.GC.K.phiInf_yF, Risch.GC.K.phiInf_xF, hE]
    have h0 : xF C'.atInf ≠ 0 := xF_atInf_ne_zero C'
    field_simp
    rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), mul_one]
  · simp only [ιInf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [show (Risch.GC.K.phiInf C).symm (algebraMap F (FF C.atInf) c) = algebraMap F (FF C) c by
      rw [RingEquiv.symm_apply_eq, Risch.GC.K.phiInf_const], h.2.2, Risch.GC.K.phiInf_const]

/-- The valuation condition at infinity, read on the charts. -/
lemma val_ιInf {ιF : FF C →+* FF C'} {Q' : Risch.GC.K.InfPlace C'} {Q : Risch.GC.K.InfPlace C}
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inr Q') (ιF z) = Risch.GC.K.Place.val C (.inr Q) z) (z : FF C.atInf) :
    Q'.1.valuation (FF C'.atInf) (ιInf C C' ιF z) = Q.1.valuation (FF C.atInf) z := by
  have := hv ((Risch.GC.K.phiInf C).symm z)
  change Q'.1.valuation _ (Risch.GC.K.phiInf C' (ιF ((Risch.GC.K.phiInf C).symm z))) =
    Q.1.valuation _ (Risch.GC.K.phiInf C ((Risch.GC.K.phiInf C).symm z)) at this
  rw [RingEquiv.apply_symm_apply] at this
  exact this

/-- `eInf` is kept along the valuation condition (test at `x`). -/
lemma eInf_eq_of_val {ιF : FF C →+* FF C'} (h : RelMap0 ι C C' ιF) {Q' : Risch.GC.K.InfPlace C'}
    {Q : Risch.GC.K.InfPlace C}
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inr Q') (ιF z) = Risch.GC.K.Place.val C (.inr Q) z) :
    eInf C' Q' = eInf C Q := by
  have := hv (xF C)
  rw [h.1, val_xF_inr, val_xF_inr, WithZero.exp_inj] at this
  exact_mod_cast this

end Transport

/-! ## B4 at infinity -/

section Red

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

/-- With `infExp` kept (G1), the reduced curve's chart at infinity is the reduction of the chart at infinity. -/
lemma atInf_rcC_of_infExp {C : Curve K} (hE : (rcC q C).infExp = C.infExp) : (rcC q C).atInf = rcC q C.atInf := by
  unfold Curve.atInf
  rw [hE]
  simp only [rcC, rcL, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Risch.GC.C6.getD_rcL0, Risch.GC.C6.recip_rc]

end Red

section Prime

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

/-- **The generator at infinity is the image of the reduced element** (`latKK_eq_map` on the charts at infinity,
through `ιInf`). -/
theorem latKKi_eq_map {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)]
    {Bi : OrderBasis K} {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)]
    [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)] {Bi0 : OrderBasis (ZMod R.p)} {mci0 : MaxCert (ZMod R.p)}
    (hmax0 : Risch.GC.K.BasisFacts C0.atInf Bi0 mci0) (hC0 : Risch.GC.C6.redCK R C = some C0)
    (hBi0 : Risch.GC.C6.redBK R Bi = some Bi0) (hE : C0.infExp = C.infExp)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (ιF : FF C0 →+* FF (redCurveK R C)) (hι : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF)
    (c : Fin C.atInf.n → K[X]) :
    ιInf C0 (redCurveK R C) ιF (Risch.GC.K.zOC hmax0 (rcL (RedData.ofPrime R hR) (coordsOf c)) : FF C0.atInf) =
      latKKi R C Bi c := by
  have hB' : redBasisK R Bi = CM.mapB (algebraMap (ZMod R.p) (Kbar R.p)) Bi0 := by
    unfold redBasisK; rw [hBi0]
  have hmap := Risch.GC.C6c.Ord.redCurveK_eq_mapC R hC0
  have hEb : (redCurveK R C).infExp = C0.infExp := by rw [hmap, CM.infExp_map]
  have hιi := relMap_atInf hι hEb
  obtain ⟨-, rfl⟩ := Risch.GC.C6c.Gate.PlaceA.redCK_spec R hR hC0
  have hn : (redCurveK R C).atInf.n = (rcC (RedData.ofPrime R hR) C).atInf.n := by rw [hmap]; rfl
  show ιInf _ _ ιF (Risch.GC.K.vecL Bi0 _ _) = _
  rw [Risch.GC.K.vecL, Risch.GC.K.bv_eq_elem hmax0, ← Risch.GC.KR.elemR_eq_elem, map_sum, latKKi]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < (redCurveK R C).atInf.n := lt_of_lt_of_eq i.2 hn.symm
  rw [dite_eq_left_of_eq_true (eq_true hi), Algebra.smul_def, map_mul, relMap_algPoly hιi,
    relMap_elemR hιi hn Bi0 i, hB', Risch.GC.C6.lget_rcL, ← CM.toPoly_pm,
    Risch.GC.C5c.OverK.tp_pm_rc (hR := hR)]
  have hc : tp (lget (coordsOf c) (i : ℕ)) = c (i : Fin C.atInf.n) := lget_coordsOf c i
  rw [hc]
  rfl

/-- **B4 at infinity `redIdealInfK_le_of_val`.** If `Q'` satisfies the valuation condition over the infinite place
`Q` of `C₀` that the reduced witness `redPlaceAt R w μk t` names (checked against `Bs₀`), and `w₀` is the infinite
`K`-place of the witness `w` (checked against `Bs`), then `redIdealInfK w₀ ≤ Q'`: the generators read the accepted
`Bi`, and `incl_two` needs no relation between `Bi` and `Bs`. -/
theorem redIdealInfK_le_of_val {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (S : IrrCertSystem K W) {C : Curve K}
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {Bi : OrderBasis K} {mci : MaxCert K}
    (hmaxi : Risch.GC.K.BasisFacts C.atInf Bi mci) {Bs : OrderBasis K}
    {w : Risch.GC.K.PlaceWK K W} (hw : Risch.GC.K.checkPlaceK S C.atInf Bs pXK w = true)
    (hint : intPlace R w = true)
    {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hE : C0.infExp = C.infExp)
    {Bi0 : OrderBasis (ZMod R.p)} {mci0 : MaxCert (ZMod R.p)} (hBi0 : Risch.GC.C6.redBK R Bi = some Bi0)
    (hmci0 : Risch.GC.C6.redMCK R mci = some mci0) (hmaxi0 : Risch.GC.K.BasisFacts C0.atInf Bi0 mci0)
    {μk : Poly (ZMod R.p)} (hm : ModRed (RedData.ofPrime R hR) w.μ μk) [Fact (Irreducible (tp μk))]
    (w0 : Risch.GC.K.InfPlace C) (hP : Risch.GC.K.PlaceIs C.atInf w w0.1.asIdeal)
    (Q : Risch.GC.K.InfPlace C0) (hQ : Risch.GC.K.PlaceIs C0.atInf (redPlaceAt R w μk pXK) Q.1.asIdeal)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (ιF : FF C0 →+* FF (redCurveK R C)) (hι : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF)
    (Q' : Risch.GC.K.InfPlace (redCurveK R C))
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inr Q') (ιF z) = Risch.GC.K.Place.val C0 (.inr Q) z) :
    redIdealInfK R C Bi (.inr w0) ≤ Q'.1.asIdeal := by
  rw [redIdealInfK, Ideal.span_le]
  rintro y ⟨c, hcI, hval, hy⟩
  have hu := IL_coordsOf R hR c hcI
  have hmem : Risch.GC.K.zOC hmaxi (coordsOf c) ∈ w0.1.asIdeal := by
    change w0.1.valuation _ (Risch.GC.K.phiInf C ((Risch.GC.K.phiInf C).symm (latQKi C Bi c))) < 1 at hval
    rw [RingEquiv.apply_symm_apply] at hval
    refine (HeightOneSpectrum.valuation_lt_one_iff_mem (K := FF C.atInf) w0.1 _).1 ?_
    change w0.1.valuation _ ((Risch.GC.K.zOC hmaxi (coordsOf c) : FF C.atInf)) < 1
    rw [zOC_coordsOf hmaxi c]
    exact hval
  -- the reduced witness's facts
  obtain ⟨hμ, hα, hc, -, hz0, hdi, hys, -, -⟩ := Risch.GC.C6c.Gate.PlaceA.intPlace_spec R hR hint
  have hRW : RedWit (RedData.ofPrime R hR) w (redPlaceAt R w μk pXK) :=
    { mod := hm, iα := hα, ic := hc, iz0 := hz0, idinv := hdi, iys := hys
      α := Risch.GC.C6c.Gate.redP0_eq R hR hα
      c := Risch.GC.C6c.Gate.redP0_eq R hR hc
      e := rfl
      ys := Risch.GC.C6c.Gate.PlaceA.map_redP0 R hR hys
      z0 := Risch.GC.C6c.Gate.redP0_eq R hR hz0 }
  have : Fact (Irreducible (tp (redPlaceAt R w μk pXK).μ)) := ‹Fact (Irreducible (tp μk))›
  have himg := latKKi_eq_map R hR hmaxi0 hC0 hBi0 hE ιF hι c
  obtain ⟨hIC, rfl⟩ := Risch.GC.C6c.Gate.PlaceA.redCK_spec R hR hC0
  obtain ⟨hIBi, rfl⟩ := Risch.GC.C6c.Gate.PlaceA.redBK_spec R hR hBi0
  obtain ⟨hmcI, rfl⟩ := redMCK_spec R hR hmci0
  have hD0 := atInf_rcC_of_infExp (RedData.ofPrime R hR) hE
  have h0 : Risch.GC.K.zOC hmaxi0 (rcL (RedData.ofPrime R hR) (coordsOf c)) ∈ Q.1.asIdeal :=
    incl_two (q := RedData.ofPrime R hR) (D := C.atInf) (D0 := (rcC (RedData.ofPrime R hR) C).atInf)
      (wb := redPlaceAt R w μk pXK) S (Risch.GC.C6.IC_atInf _ hIC) hw hRW hD0 hmaxi hIBi hmcI.2.1 hmaxi0 hP hQ
      (coordsOf c) hu hmem
  have e : algebraMap (Risch.GC.K.OC (redCurveK R C).atInf) (FF (redCurveK R C).atInf) y =
      ιInf (rcC (RedData.ofPrime R hR) C) (redCurveK R C) ιF
        (algebraMap (Risch.GC.K.OC (rcC (RedData.ofPrime R hR) C).atInf) (FF (rcC (RedData.ofPrime R hR) C).atInf)
          (Risch.GC.K.zOC hmaxi0 (rcL (RedData.ofPrime R hR) (coordsOf c)))) := by
    exact hy.trans himg.symm
  refine (HeightOneSpectrum.valuation_lt_one_iff_mem (K := FF (redCurveK R C).atInf) Q'.1 y).1 ?_
  change Q'.1.valuation _ (algebraMap (Risch.GC.K.OC (redCurveK R C).atInf) (FF (redCurveK R C).atInf) y) < 1
  rw [e, val_ιInf hv]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := FF (rcC (RedData.ofPrime R hR) C).atInf) _ _).2 h0

end Prime

end Risch.GC.C6c3b
