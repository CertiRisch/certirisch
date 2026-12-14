import Risch.GC.C4.Defs
import Risch.GCInt5.ResRead

/-!
# ADR 0065 C4-S3: the reading is the residue (algebraic form of ADR 0035's `res_fin_read`)
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

/-- **The algebraic core of GCInt5's `res_fin_read_of`** (ADR 0035): the reading is the residue of `ε(r)·dX` in
`Kμ`, before any realization. -/
theorem res_fin_alg {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts C B mc) {r : BElt} (hd : r.d ≠ 0) {π : PQ}
    {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))] (pc : PlaceCheck C B π w)
    {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resFinAt C B r w q = some v) :
    res (ε (vecL B C r.c / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly r.d)) *
      ld (algebraMap _ (LaurentSeries (Kμ w.μ)) (ev w.μ w.α) + HahnSeries.single (w.e : ℤ) (ev w.μ w.c))) =
      ev w.μ v := by
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hc1 : ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hδ : tp r.d ≠ 0 := fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  set Qd := r.d * denExcept B C.n C.n with hQddef
  have hQd : tp Qd ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  set b := vecL B C r.c / algebraMap (Polynomial ℚ) (FF C) (tp r.d) with hbdef
  set NumS := ∑ i ∈ Finset.range C.n, rhoW w (tp (lget (numPolyL B C.n r.c) i)) *
    sigmaW hε (yOC C) ^ i with hNumS
  set DenS := rhoW w (tp Qd) with hDenS
  -- `ε(b)·DenS = NumS`
  have hrd : ε (algebraMap (Polynomial ℚ) (FF C) (tp r.d)) ≠ 0 :=
    (map_ne_zero ε).2 (fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm)))
  have hmul : ε b * HahnSeries.ofPowerSeries ℤ _ DenS = HahnSeries.ofPowerSeries ℤ _ NumS := by
    have h1 := congrArg (HahnSeries.ofPowerSeries ℤ (Kμ w.μ)) (sigma_zOC_mul hε hmax r.c)
    rw [map_mul, ofPS_sigma, ← eps_algebraMap hε] at h1
    rw [← h1, hDenS, CPolynomial.toPoly_mul, map_mul, map_mul, ← eps_algebraMap hε,
      ← eps_algebraMap hε, hbdef, map_div₀, ← mul_assoc, div_mul_cancel₀ _ hrd]
    rfl
  simp only [resFinAt] at hq
  set N := w.ys.length with hN
  set T := w.e * Qd.natDegree + N + 1 with hT
  set num := (w.elemSeries C B T r.c).1 with hnum
  set den := sevalQ w.μ T Qd (w.xs T) with hden
  set o := sord w.μ T den with ho
  have hoT : o < T := by
    by_contra h
    simp [h] at hq
  simp only [hoT, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at hq
  -- `den` approximates `DenS`; its order `o` is at most `e·deg Qd`
  have hdenA : Approx w.μ T den DenS := approx_sevalQ hμm le_rfl _ (approx_xs w T)
  obtain ⟨hd0, hdo⟩ := sord_approx (T := T) hμm hdenA
  have hDo : PowerSeries.coeff o DenS ≠ 0 := hdo hoT hoT
  have hole : o ≤ w.e * Qd.natDegree := by
    by_contra h
    exact hDo (coeff_rhoW_high w (tp Qd) o (by rw [← CPolynomial.natDegree_toPoly]; omega))
  -- `DenS = tᵒ·D̃`, `D̃` a unit
  set Dt := PowerSeries.mk fun j => PowerSeries.coeff (j + o) DenS with hDt
  have hDsplit : DenS = PowerSeries.X ^ o * Dt := by
    ext j
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hj
    · rw [hDt, PowerSeries.coeff_mk, Nat.sub_add_cancel hj]
    · exact hd0 j (by omega) (by omega)
  have hDt0 : PowerSeries.constantCoeff Dt ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hDt, PowerSeries.coeff_mk, zero_add]
    exact hDo
  have hZ : ε b * HahnSeries.single (o : ℤ) 1 * HahnSeries.ofPowerSeries ℤ _ Dt =
      HahnSeries.ofPowerSeries ℤ _ NumS := by
    rw [← hmul, hDsplit, map_mul, HahnSeries.ofPowerSeries_X_pow, mul_assoc]
  have hres := res_at_fin (ε b) (ev w.μ w.α) (ev w.μ w.c) w.e o hDt0 hZ
  -- the approximations the check reads
  have hdsh : Approx w.μ (T - o) (den.drop o) Dt := by
    intro j hj
    rw [hDt, PowerSeries.coeff_mk, ← hdenA (j + o) (by omega)]
    congr 1
    simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [add_comm]
  have hnumA : Approx w.μ N num NumS := (elem_approx hε hμm T (by omega) r.c).1
  -- the value the run read
  have hval : (w.e : Kμ w.μ) * ev w.μ w.c * (if (o : ℤ) - w.e < 0 then 0 else
      PowerSeries.coeff ((o : ℤ) - w.e).toNat (NumS * Dt⁻¹)) = ev w.μ v := by
    split_ifs at hq with hK hall
    · cases hq
      simp [hK]
    · cases hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        beq_iff_eq] at hall
      obtain ⟨hKN, hall⟩ := hall
      simp only [hK, ite_false]
      have hco : PowerSeries.coeff ((o : ℤ) - w.e).toNat (NumS * Dt⁻¹) =
          ev w.μ (lget q ((o : ℤ) - w.e).toNat) :=
        coeff_quot_eq hμm (N := N) (T' := T - o) (T := T) (by omega) (by omega) (by omega) hnumA
          hdsh hDt0 hall
      rw [hco, ev_nred hμm, map_mul, map_mul, ev_pC]
      push_cast
      ring
  rw [hres, hval]

end Risch.GCInt

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C2 Risch.Hyp Risch.Hyp.Laurent
open scoped Differential

local notation "tp" => CPolynomial.toPoly

/-- `toK ∘ ofK = id`. -/
lemma toK_ofK (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)) :
    Risch.GC.K.PlaceW.toK (ofK w) = w := rfl

/-- A place of a checked fibre gives ℚ's `PlaceCheck` through `ofK`. -/
lemma placeCheck_ofK {C : Curve} {B : OrderBasis} {π : PQ}
    {fw : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (h : Risch.GC.K.checkFibreK Risch.GC.K.irrQZ C B fw = true) (hπ : fw.π = π)
    {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)} (hw : w ∈ fw.places) :
    PlaceCheck C B π (ofK w) := by
  apply placeCheck_of
  rw [Risch.GC.K.checkPlace_toK, toK_ofK, ← hπ]
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.1.1.1 w hw).1


lemma ofPS_C_mul_X_pow {K : Type} [Field K] (k : K) (m : ℕ) :
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.C k * PowerSeries.X ^ m) = HahnSeries.single (m : ℤ) k := by
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

/-- `d/dt (a + c·tᵉ) = e·c·t^{e−1}`, as a power series. -/
lemma ld_xseries {K : Type} [Field K] (a c : K) (e : ℕ) (he : 1 ≤ e) :
    ld (algebraMap K (LaurentSeries K) a + HahnSeries.single (e : ℤ) c) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ((e : K) * c) * PowerSeries.X ^ (e - 1)) := by
  rw [ofPS_C_mul_X_pow]
  rw [show algebraMap K (LaurentSeries K) a = HahnSeries.single 0 a by
      rw [← Risch.GCInt.C_eq_algebraMap', HahnSeries.C_apply], ld, map_add, ← ld, ← ld,
    Risch.GCInt.ld_single, Risch.GCInt.ld_single]
  simp only [Int.cast_zero, zero_mul, map_zero, zero_add, Int.cast_natCast]
  rw [show ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 by omega]

lemma readFinC_eq (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) :
    ∃ q, readFinC C B R w = resFinAt C B R w q := ⟨_, rfl⟩

/-- **C4-S3 (the reading is the residue).** At a place `w` of C2's fibre over a factor `π` of `r.d`, for any expansion
`ε` of `FF C` at `w`, the reading is the coefficient of `t⁻¹` in `ε(r)·dX/dt`, `X = α + c·tᵉ`. -/
theorem readFin_eq_res (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (π : PQ) (hπ : π ∈ (Risch.AlgC.factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) [Fact (Irreducible (CPolynomial.toPoly w.μ))] (v : PQ)
    (hv : readFinC C B R (ofK w) = some v)
    (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    (ε (BElt.val C B R) * HahnSeries.ofPowerSeries ℤ _
      (PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly (pC (w.e : ℚ) * w.c))) * PowerSeries.X ^ (w.e - 1))).coeff (-1) =
      AdjoinRoot.mk _ (CPolynomial.toPoly v) := by
  have hmax : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
  obtain ⟨hlc, hirr, -⟩ := (Risch.AlgC.factorQ_spec _ hd).2.2 qe hqe
  obtain ⟨q, hq⟩ := readFinC_eq C B R (ofK w)
  rw [hq] at hv
  have : Fact (Irreducible (CPolynomial.toPoly (ofK w).μ)) := ‹Fact (Irreducible (CPolynomial.toPoly w.μ))›
  have hfw := checkFibre_fibreC2 F S hB (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB))
    (Risch.GC.K.span_eq_integralClosure C B mc hB) qe.1 hlc hirr
  have pc := placeCheck_ofK hfw (fibreC2_π F S C B mc qe.1) hw
  have hε' : IsExpansion C (ofK w) (RingEquiv.refl _) ε := ⟨hε.1, hε.2.1, hε.2.2.1⟩
  have core := res_fin_alg hmax hd pc hε' hv
  have he := pc.e_pos
  have hld := ld_xseries (ev w.μ w.α) (ev w.μ w.c) w.e he
  have hk : (w.e : Kμ w.μ) * ev w.μ w.c = AdjoinRoot.mk _ (CPolynomial.toPoly (pC (w.e : ℚ) * w.c)) := by
    rw [CPolynomial.toPoly_mul, map_mul, ← ev_apply, ← ev_apply, ev_pC]; push_cast; rfl
  rw [hk] at hld
  change res (ε (vecL B C R.c / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly R.d)) *
    ld (algebraMap _ (LaurentSeries (Kμ w.μ)) (ev w.μ w.α) + HahnSeries.single (w.e : ℤ) (ev w.μ w.c))) =
      ev w.μ v at core
  rw [hld] at core
  rw [val_eq_vecL, ← div_eq_mul_inv]
  exact core

end Risch.GC.C4
