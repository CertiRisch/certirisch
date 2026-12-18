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


/-- **The algebraic core of GCInt5's `res_inf_read_of`** (ADR 0035): at a place over `∞` (`x = τ⁻¹`, `τ = c·sᵉ`), the
reading is the residue of `ε(φ_∞(r))·d(τ⁻¹)` in `Kμ`, before any realization. -/
theorem res_inf_alg {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts C B mc) (hn : 0 < C.n) {Bi : OrderBasis} {r : BElt}
    (hd : r.d ≠ 0) {w : PlaceW} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck C.atInf Bi pX w)
    {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C.atInf w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resInfAt C B r w q = some v) :
    res (ε (phiInf C (vecL B C r.c / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly r.d))) *
      ld (HahnSeries.single (w.e : ℤ) (ev w.μ w.c))⁻¹) = ev w.μ v := by
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hδ : tp r.d ≠ 0 := fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  set Qd := r.d * denExcept B C.n C.n
  have hQd : tp Qd ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  set Qt := tp (recip Qd Qd.natDegree)
  have hQt0 : Qt.coeff 0 ≠ 0 := coeff_zero_recip Qd hQd
  simp only [resInfAt] at hq
  generalize hic : infCoords C B (r.c.map fun c => [c]) r.d [0] = P at hq
  obtain ⟨S, As⟩ := P
  dsimp only at hq
  -- the identity at infinity, in `FF C.atInf`
  have hid := phiInf_basis C hmax (r.c.map fun c => [c]) r.d hδ [0] 0 hn
  rw [hic] at hid
  simp only [List.getD_cons_zero, zpow_zero, one_mul] at hid
  set b := vecL B C r.c / algebraMap (Polynomial ℚ) (FF C) (tp r.d)
  have hb : vecL B C (colN (r.c.map fun c => [c]) C.n 0) = vecL B C r.c := by
    refine vecL_congr fun i hi => ?_
    simp only [colN, mget, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases r.c[i]? <;> rfl
  rw [hb] at hid
  -- in `ℚ(θ)((s))`
  set τ := ε (xF C.atInf)
  have hτ : τ = HahnSeries.single (w.e : ℤ) (ev w.μ w.c) := eps_t_eq hε pc
  set Den := rhoW w Qt
  have hDen : ε (algebraMap (Polynomial ℚ) (FF C.atInf) Qt) = HahnSeries.ofPowerSeries ℤ _ Den :=
    eps_algebraMap hε Qt
  have hDen0 : PowerSeries.constantCoeff Den ≠ 0 := by
    have h := HahnSeries.coeff_orderTop_ne (orderTop_unit hε pc Qt hQt0)
    rwa [hDen, show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  have hmul : ε (phiInf C b) * τ ^ S * HahnSeries.ofPowerSeries ℤ _ Den =
      HahnSeries.ofPowerSeries ℤ _ (numP hε (As.getD 0 [])) := by
    rw [← hDen, ← map_zpow₀, ← map_mul, ← map_mul, hid, eps_vecL_powB]
  have hc1 : ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  rw [hτ] at hmul
  have hres := res_at_inf _ w.e hc1 S hDen0 hmul
  -- the value the run read
  have hval : -(w.e : Kμ w.μ) * (ev w.μ w.c)⁻¹ * ev w.μ w.c ^ (-S) *
      (if (w.e : ℤ) + w.e * S < 0 then (0 : Kμ w.μ) else
        PowerSeries.coeff ((w.e : ℤ) + w.e * S).natAbs (numP hε (As.getD 0 []) * Den⁻¹)) = ev w.μ v := by
    split_ifs at hq with hK hall
    · cases hq
      simp only [hK, ite_true, mul_zero, map_zero]
    · cases hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        beq_iff_eq] at hall
      obtain ⟨hKN, hall⟩ := hall
      simp only [hK, ite_false]
      have hnat : ((w.e : ℤ) + w.e * S).natAbs = ((w.e : ℤ) + w.e * S).toNat := by omega
      have hco : PowerSeries.coeff ((w.e : ℤ) + w.e * S).toNat (numP hε (As.getD 0 []) * Den⁻¹) =
          ev w.μ (lget q ((w.e : ℤ) + w.e * S).toNat) :=
        coeff_quot_eq hμm (N := w.ys.length) (T' := max (w.M + 1) (w.ys.length + 1))
          le_rfl (by omega) (by omega) (approx_numP hμm hε (by omega) _)
          (approx_sevalQ hμm le_rfl _ (approx_xs w _)) hDen0 hall
      rw [hnat, hco, ev_nred hμm, map_mul, map_mul, ev_pC, ev_cPowNeg hμm pc.c_unit]
      rw [zpow_sub₀ hc1, zpow_neg_one, map_neg, map_natCast, zpow_neg]
      field_simp
  rw [hres, hval]

end Risch.GCInt

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C2 Risch.Hyp Risch.Hyp.Laurent
open scoped Differential

local notation "tp" => CPolynomial.toPoly

/-- `toK ∘ ofK = id`. -/
lemma toK_ofK (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)) :
    Risch.GC.K.PlaceW.toK (ofK w) = w := rfl

/-! ### `readInfC`'s lift (ADR 0065 §28.21, fix (a1)) -/

/-- The number of Newton steps `readInfC` lifts `w` by. -/
def infAmt (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : ℕ :=
  ((w.e : ℤ) + w.e * (infCoords C B (R.c.map fun c => [c]) R.d [0]).1 + 1 - w.ys.length).toNat

/-- The witness `readInfC` reads at: `w` lifted by `infAmt` Newton steps (`μ, α, e, c` unchanged). -/
def liftInfC (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : PlaceW :=
  let wl := Risch.GC.C6c.liftWN C.atInf (Risch.GC.K.PlaceW.toK w) (infAmt C B R w)
  { w with ys := wl.ys, M := wl.M, z0 := wl.z0 }

/-- `readInfC` is GCInt5's `resInfAt` at the lifted witness. -/
lemma readInfC_eq (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) :
    ∃ q, readInfC C B R w = resInfAt C B R (liftInfC C B R w) q := ⟨_, rfl⟩

lemma toK_liftInfC (C : Curve) (B : OrderBasis) (R : BElt)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)) :
    Risch.GC.K.PlaceW.toK (liftInfC C B R (ofK w)) = Risch.GC.C6c.liftU C.atInf w (infAmt C B R (ofK w)) := rfl

/-- The lifted witness passes the place check. -/
lemma placeCheck_liftInfC {C : Curve} {B : OrderBasis} {R : BElt} {Bi : OrderBasis} {π : PQ}
    {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hc : Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ C.atInf Bi π w = true) :
    PlaceCheck C.atInf Bi π (liftInfC C B R (ofK w)) := by
  apply placeCheck_of
  rw [Risch.GC.K.checkPlace_toK, toK_liftInfC]
  exact Risch.GC.C6c.checkPlaceK_liftU hc _

/-- **§28.21 (i): the lifted witness names the same place.** -/
theorem placeIs_liftInfC_iff {C : Curve} [Fact (Irreducible C.atInf.toPolyK)] {B : OrderBasis} {R : BElt}
    {Bi : OrderBasis} {π : PQ} {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hc : Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ C.atInf Bi π w = true) (P : Ideal (Risch.GC.K.OC C.atInf)) :
    Risch.GC.K.PlaceIs C.atInf (Risch.GC.K.PlaceW.toK (liftInfC C B R (ofK w))) P ↔
      Risch.GC.K.PlaceIs C.atInf w P := by
  rw [toK_liftInfC]; exact Risch.GC.C6c.placeIs_liftU_iff hc _ P

/-- Over ℚ every ring hom is ℚ-linear, whichever `Algebra ℚ (FF D)` instance states it. -/
lemma eps_rat_iota {D : Curve} {μ : PQ} {L : Type} [Field L] (ε : FF D →+* LaurentSeries L)
    (ι : Risch.GC.K.Kμ μ →+* L) (a : ℚ) {i1 : Algebra ℚ (FF D)} :
    ε (@algebraMap ℚ (FF D) _ _ i1 a) = HahnSeries.C (ι (algebraMap ℚ (Risch.GC.K.Kμ μ) a)) :=
  RingHom.congr_fun (RingHom.ext_rat (ε.comp (@algebraMap ℚ (FF D) _ _ i1))
    (HahnSeries.C.comp (ι.comp (algebraMap ℚ (Risch.GC.K.Kμ μ))))) a

/-- A place of a checked fibre at infinity passes the generic place check. -/
lemma checkPlaceK_of_fibre {D : Curve} {Bi : OrderBasis} {π : PQ}
    {fw : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (h : Risch.GC.K.checkFibreK Risch.GC.K.irrQZ D Bi fw = true) (hπ : fw.π = π)
    {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)} (hw : w ∈ fw.places) :
    Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ D Bi π w = true := by
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
  rw [← hπ]; exact (h.1.1.1 w hw).1

/-- An expansion through `ι` that reads `w`'s `ys` and `z₀` reads the lifted witness's (ℚ's form of
`C6c.eps_liftU`, in the shape of C6a's `res_inf_bc`). -/
theorem eps_liftInfC {C : Curve} [Fact (Irreducible C.atInf.toPolyK)] {B : OrderBasis} {R : BElt}
    {Bi : OrderBasis} {π : PQ} {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hc : Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ C.atInf Bi π w = true)
    {L : Type} [Field L] (ι : Kμ w.μ →+* L) {ε : FF C.atInf →+* LaurentSeries L}
    (hεx : ε (xF C.atInf) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.map ι (xPS (ofK w))))
    (hεy : ∀ k < w.ys.length, (ε (yF C.atInf)).coeff (k : ℤ) = ι (ev w.μ (lget w.ys k)))
    (hεz : (ε (yF C.atInf)).coeff (w.ys.length : ℤ) = ι (ev w.μ w.z0)) :
    (∀ k < (liftInfC C B R (ofK w)).ys.length, (ε (yF C.atInf)).coeff (k : ℤ) =
      ι (ev w.μ (lget (liftInfC C B R (ofK w)).ys k))) ∧
    (ε (yF C.atInf)).coeff ((liftInfC C B R (ofK w)).ys.length : ℤ) = ι (ev w.μ (liftInfC C B R (ofK w)).z0) := by
  have hy : ∀ k < w.ys.length + 1, (ε (yF C.atInf)).coeff (k : ℤ) =
      ι (Risch.GC.K.ev w.μ (lget (w.ys ++ [w.z0]) k)) := by
    intro k hk
    rw [Risch.GC.C6c.lget_append_single]
    rcases Nat.lt_or_ge k w.ys.length with h1 | h1
    · rw [if_pos h1]; exact hεy k h1
    · obtain rfl : k = w.ys.length := by omega
      rw [if_neg (lt_irrefl _), if_pos rfl]; exact hεz
  have h : ∀ k < (Risch.GC.C6c.liftU C.atInf w (infAmt C B R (ofK w))).ys.length + 1,
      (ε (yF C.atInf)).coeff (k : ℤ) = ι (Risch.GC.K.ev w.μ (lget ((Risch.GC.C6c.liftU C.atInf w
        (infAmt C B R (ofK w))).ys ++ [(Risch.GC.C6c.liftU C.atInf w (infAmt C B R (ofK w))).z0]) k)) := by
    refine Risch.GC.C6c.eps_liftU (D := C.atInf) hc ι ?_ hεx hy _
    intro a
    exact eps_rat_iota ε ι a
  have hlen : (liftInfC C B R (ofK w)).ys.length =
      (Risch.GC.C6c.liftU C.atInf w (infAmt C B R (ofK w))).ys.length := rfl
  refine ⟨fun k hk => ?_, ?_⟩
  · have h2 := h k (by omega)
    rw [Risch.GC.C6c.lget_append_single, if_pos (by rw [← hlen]; exact hk)] at h2
    exact h2
  · have h2 := h (liftInfC C B R (ofK w)).ys.length (by omega)
    rw [Risch.GC.C6c.lget_append_single, if_neg (by rw [← hlen]; exact lt_irrefl _),
      if_pos (by rw [← hlen])] at h2
    exact h2

/-- **The lifted witness's expansion** (`ι = id`): an expansion of `w` is one of `readInfC`'s lifted witness. -/
theorem isExpansion_liftInfC {C : Curve} [Fact (Irreducible C.atInf.toPolyK)] {B : OrderBasis} {R : BElt}
    {Bi : OrderBasis} {π : PQ} {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hc : Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ C.atInf Bi π w = true) [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C.atInf w (RingEquiv.refl _) ε) :
    IsExpansion C.atInf (liftInfC C B R (ofK w)) (RingEquiv.refl _) ε := by
  have hx : ε (xF C.atInf) = HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (PowerSeries.map (RingHom.id (Kμ w.μ)) (xPS (ofK w))) := by
    rw [PowerSeries.map_id]; exact Risch.GC.K.eps_xF hε
  have h := eps_liftInfC (B := B) (R := R) (L := Kμ w.μ) (ε := ε) hc (RingHom.id (Kμ w.μ)) hx
    (fun k hk => by rw [RingHom.id_apply, ev_apply]; exact hε.2.1 k hk)
    (by rw [RingHom.id_apply, ev_apply]; exact hε.2.2.1)
  refine ⟨hε.1, fun i hi => ?_, ?_⟩
  · exact (h.1 i hi).trans (ev_apply _ _)
  · exact h.2.trans (ev_apply _ _)

lemma length_liftInfC (C : Curve) (B : OrderBasis) (R : BElt)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)) :
    (liftInfC C B R (ofK w)).ys.length = w.ys.length + infAmt C B R (ofK w) :=
  (Risch.GC.C6c.liftWN_fields C.atInf w _).2.2.2.2

/-- **§28.21 (ii): the reading at a checked place at infinity always succeeds** (the lift puts `resInfAt`'s index
`K = e + e·S` below `|ys|`, and the quotient series `num/den` passes the check: `den(0)` is `Q̃(0) ≠ 0`). -/
theorem readInfC_isSome {C : Curve} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    {B : OrderBasis} {mc : MaxCert} (hmax : BasisFacts C B mc) {Bi : OrderBasis} {R : BElt} (hd : R.d ≠ 0)
    {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hc : Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ C.atInf Bi pX w = true) :
    ∃ v, readInfC C B R (ofK w) = some v := by
  have pc := placeCheck_liftInfC (B := B) (R := R) hc
  set w1 := liftInfC C B R (ofK w) with hw1
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have : Fact (Irreducible (tp w1.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hlen := length_liftInfC C B R w
  rw [← hw1] at hlen
  have hδ : tp R.d ≠ 0 := fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  set Qd := R.d * denExcept B C.n C.n with hQd
  have hQd0 : tp Qd ≠ 0 := by
    rw [hQd, CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  have hQt0 := coeff_zero_recip Qd hQd0
  -- `ev α = 0` (a place over `t`)
  have hα : ev w1.μ w1.α = 0 := by
    have h1 := (X_pow_dvd_rho_pi pc 1).2 pc.e_pos
    rw [pow_one, PowerSeries.X_dvd_iff, show tp (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly] at h1
    have h2 : rhoW w1 Polynomial.X = xPS w1 := by simp [rhoW]
    rw [h2, xPS, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, zero_pow (by have := pc.e_pos; omega), mul_zero, add_zero] at h1
    exact h1
  set DenA := Polynomial.aeval (xPS w1) (tp (recip Qd Qd.natDegree)) with hDenA
  have hDen0 : PowerSeries.constantCoeff DenA ≠ 0 := by
    rw [hDenA, Polynomial.aeval_def, Polynomial.hom_eval₂]
    have hx0 : PowerSeries.constantCoeff (xPS w1) = 0 := by
      rw [xPS, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_C, zero_pow (by have := pc.e_pos; omega), mul_zero, add_zero, hα]
    rw [hx0, Polynomial.eval₂_at_zero, RingHom.comp_apply, PowerSeries.algebraMap_apply,
      PowerSeries.constantCoeff_C]
    exact (map_ne_zero (algebraMap ℚ (Kμ w1.μ))).2 hQt0
  -- unfold the reading
  set T := max (w1.M + 1) (w1.ys.length + 1) with hT
  have hr : readInfC C B R (ofK w) = resInfAt C B R w1 (smul' w1.μ T
      (w1.elemSeries C.atInf (powB C.n) T ((infCoords C B (R.c.map fun c => [c]) R.d [0]).2.getD 0 [])).1
      (sinvT w1.μ T (sevalQ w1.μ T (recip Qd Qd.natDegree) (w1.xs T)))) := rfl
  rw [hr]
  have he : w1.e = w.e := rfl
  have hN0 : (ofK w).ys.length = w.ys.length := rfl
  have he0 : (ofK w).e = w.e := rfl
  unfold infAmt at hlen
  rw [hN0, he0] at hlen
  unfold resInfAt
  generalize hP : infCoords C B (R.c.map fun c => [c]) R.d [0] = P at hlen ⊢
  obtain ⟨S, As⟩ := P
  dsimp only at hlen ⊢
  set num := (w1.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1 with hnum
  set den := sevalQ w1.μ T (recip Qd Qd.natDegree) (w1.xs T) with hden
  split_ifs with hK hall
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exfalso
    apply hall
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    rw [he] at hK ⊢
    refine ⟨by omega, fun j hj => ?_⟩
    set NumA : PowerSeries (Kμ w1.μ) := PowerSeries.mk fun j => ev w1.μ (lget num j) with hNumA
    have hnumA : Approx w1.μ T num NumA := fun k _ => by rw [hNumA, PowerSeries.coeff_mk]
    have hdenA : Approx w1.μ T den DenA := approx_sevalQ hμm le_rfl _ (approx_xs w1 T)
    have hinv : Approx w1.μ T (sinvT w1.μ T den) DenA⁻¹ := approx_sinvT hμm hdenA hDen0 (by omega)
    have hq := approx_smul' hμm le_rfl hnumA hinv
    have hqd := approx_smul' hμm le_rfl hq hdenA
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hDen0, mul_one] at hqd
    have hjT : j < T := by omega
    refine (ev_nred_eq_zero hμm _).1 ?_
    rw [ev_nred hμm, map_sub, hqd j hjT, hnumA j hjT, sub_self]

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


/-- **C4-S3 at infinity (the reading is the residue).** At a place `w` of C2's fibre over `x` on `C.atInf` (C1's global
basis `Bi`), for any expansion `ε` of `FF C.atInf` at `w`, the reading is the residue of `ε(φ_∞(r))·d(τ⁻¹)`,
`τ = c·sᵉ` (`x = 1/τ`). -/
theorem readInf_eq_res (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMax C.atInf Bi mci = true) (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C.atInf Bi mci pX).places) [Fact (Irreducible (CPolynomial.toPoly w.μ))] (v : PQ)
    (hv : readInfC C B R (ofK w) = some v)
    (ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : Risch.GC.K.IsExpansion C.atInf w (RingEquiv.refl _) ε) :
    res (ε (phiInf C (vecL B C R.c / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly R.d))) *
      ld (HahnSeries.single (w.e : ℤ) (ev w.μ w.c))⁻¹) = AdjoinRoot.mk _ (CPolynomial.toPoly v) := by
  have hmax : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  have hfw := checkFibre_fibreC2 F S hBi hmaxI hspanI pX (by simp [pX])
    (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  have hcw := checkPlaceK_of_fibre hfw (fibreC2_π F S C.atInf Bi mci pX) hw
  have pc := placeCheck_liftInfC (B := B) (R := R) hcw
  have : Fact (Irreducible (CPolynomial.toPoly (liftInfC C B R (ofK w)).μ)) :=
    ‹Fact (Irreducible (CPolynomial.toPoly w.μ))›
  have hε' := isExpansion_liftInfC (B := B) (R := R) hcw hε
  obtain ⟨q, hq⟩ := readInfC_eq C B R (ofK w)
  rw [hq] at hv
  exact res_inf_alg hmax hn hd pc hε' hv

end Risch.GC.C4
