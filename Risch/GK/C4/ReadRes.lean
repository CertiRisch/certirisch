import Risch.GK.C4.Defs
import Risch.GK.GCInt5.ResRead
import Risch.Algebraic.Generic.GC.C2.SeriesInv
import Risch.Algebraic.Generic.GC.C4.Lift
import Risch.Algebraic.Generic.GCInt5.ResRead
import Risch.GC.C4.LiftFast  -- class C speed-up D1: @[csimp] liftWN_eq_F (compiled code only)
import Risch.GC.C6c.PrinFast  -- class C speed-up: @[csimp] prinOfC_eq_F (compiled code only)

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S3: the reading is the residue (algebraic form of ADR 0035's `res_fin_read`)

Ported from `Risch/GC/C4/ReadRes.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

open Polynomial CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt hiding res_fin_alg

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.GC.K Risch.Hyp Risch.Hyp.Laurent
open Risch.GC hiding Approx BasisFacts IsExpansion Kμ PlaceCheck X_pow_dvd_rho_pi algebraMap_injective approx_sevalQ approx_smul' approx_xs coeff_zero_recip elem_approx eps_algebraMap ev ev_apply ev_nred ev_nred_eq_zero ev_pC hk infCoords ofPS_sigma placeCheck_of rhoW sigmaW sigma_zOC_mul sord_approx toPoly_denAll_ne_zero vecL xPS yOC

local notation "tp" => CPolynomial.toPoly

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- **The algebraic core of GCInt5's `res_fin_read_of`** (ADR 0035): the reading is the residue of `ε(r)·dX` in
`Kμ`, before any realization. -/
theorem res_fin_alg {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : BasisFacts C B mc) {r : BElt K} (hd : r.d ≠ 0) {π : (Poly K)}
    {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))] (pc : PlaceCheck S C B π w)
    {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    {q : List (Poly K)} {v : (Poly K)} (hq : resFinAt C B r w q = some v) :
    res (ε (vecL B C r.c / algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly r.d)) *
      ld (algebraMap _ (LaurentSeries (Kμ w.μ)) (ev w.μ w.α) + HahnSeries.single (w.e : ℤ) (ev w.μ w.c))) =
      ev w.μ v := by
  have hμm := monic_of_lc pc.μlc
  have hc1 : ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hδ : tp r.d ≠ 0 := fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  set Qd := r.d * denExcept B C.n C.n with hQddef
  have hQd : tp Qd ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  set b := vecL B C r.c / algebraMap (Polynomial K) (FF C) (tp r.d) with hbdef
  set NumS := ∑ i ∈ Finset.range C.n, rhoW w (tp (lget (numPolyL B C.n r.c) i)) *
    sigmaW hε (yOC C) ^ i with hNumS
  set DenS := rhoW w (tp Qd) with hDenS
  -- `ε(b)·DenS = NumS`
  have hrd : ε (algebraMap (Polynomial K) (FF C) (tp r.d)) ≠ 0 :=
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
  haveI : CharZero (Kμ w.μ) := charZero_of_injective_algebraMap (algebraMap K _).injective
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

end Risch.GK.GCInt

namespace Risch.GK.C4

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt Risch.GC.C2 Risch.Hyp Risch.Hyp.Laurent
open Risch.GC hiding Approx BasisFacts IsExpansion Kμ PlaceCheck X_pow_dvd_rho_pi algebraMap_injective approx_sevalQ approx_smul' approx_xs coeff_zero_recip elem_approx eps_algebraMap ev ev_apply ev_nred ev_nred_eq_zero ev_pC hk infCoords ofPS_sigma placeCheck_of rhoW sigmaW sigma_zOC_mul sord_approx toPoly_denAll_ne_zero vecL xPS yOC
open Risch.GCInt (res_at_fin)
open scoped Differential
open Risch.GC.C4 hiding checkPlaceK_of_fibre eps_liftInfC eps_rat_iota infAmt isExpansion_liftInfC length_liftInfC liftInfC placeCheck_liftInfC placeCheck_ofK readFinC_eq readInfC_eq readInfC_isSome

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open Risch.AlgC (IrrCertSystem)
open scoped Risch in
variable [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

local notation "tp" => CPolynomial.toPoly

/-! ### `readInfC`'s lift (ADR 0065 §28.21, fix (a1)) -/

/-- The number of Newton steps `readInfC` lifts `w` by. -/
def infAmt (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) : ℕ :=
  ((w.e : ℤ) + w.e * (infCoords C B (R.c.map fun c => [c]) R.d [0]).1 + 1 - w.ys.length).toNat

/-- The witness `readInfC` reads at: `w` lifted by `infAmt` Newton steps (`μ, α, e, c` unchanged). -/
def liftInfC (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) : (PlaceWK K W) :=
  let wl := Risch.GC.C6c.liftWN C.atInf w (infAmt C B R w)
  { w with ys := wl.ys, M := wl.M, z0 := wl.z0 }

/-- `readInfC` is GCInt5's `resInfAt` at the lifted witness. -/
lemma readInfC_eq (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) :
    ∃ q, readInfC C B R w = resInfAt C B R (liftInfC C B R w) q := ⟨_, rfl⟩

lemma liftInfC_eq_liftU (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) :
    liftInfC C B R w = Risch.GC.C6c.liftU C.atInf w (infAmt C B R w) := rfl

/-- The lifted witness passes the place check. -/
lemma placeCheck_liftInfC {C : Curve K} {B : OrderBasis K} {R : BElt K} {Bi : OrderBasis K} {π : (Poly K)}
    {w : (PlaceWK K W)}
    (hc : Risch.GC.K.checkPlaceK S C.atInf Bi π w = true) :
    PlaceCheck S C.atInf Bi π (liftInfC C B R w) := by
  exact placeCheck_of (Risch.GC.C6c.checkPlaceK_liftU hc _)

/-- A place of a checked fibre at infinity passes the generic place check. -/
lemma checkPlaceK_of_fibre {D : Curve K} {Bi : OrderBasis K} {π : (Poly K)}
    {fw : (FibreWK K W)}
    (h : Risch.GC.K.checkFibreK S D Bi fw = true) (hπ : fw.π = π)
    {w : (PlaceWK K W)} (hw : w ∈ fw.places) :
    Risch.GC.K.checkPlaceK S D Bi π w = true := by
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
  rw [← hπ]; exact (h.1.1.1 w hw).1

/-- An expansion through `ι` that reads `w`'s `ys` and `z₀` reads the lifted witness's (K's form of
`C6c.eps_liftU`, in the shape of C6a's `res_inf_bc`). Over a general `K` the expansion's
`K`-compatibility is the hypothesis `hεK` (ℚ's `eps_rat_iota`, every ring hom fixes `ℚ`, has no counterpart). -/
theorem eps_liftInfC {C : Curve K} [Fact (Irreducible C.atInf.toPolyK)] {B : OrderBasis K} {R : BElt K}
    {Bi : OrderBasis K} {π : (Poly K)} {w : (PlaceWK K W)}
    (hc : Risch.GC.K.checkPlaceK S C.atInf Bi π w = true)
    {L : Type} [Field L] (ι : Kμ w.μ →+* L) {ε : FF C.atInf →+* LaurentSeries L}
    (hεx : ε (xF C.atInf) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.map ι (xPS w)))
    (hεy : ∀ k < w.ys.length, (ε (yF C.atInf)).coeff (k : ℤ) = ι (ev w.μ (lget w.ys k)))
    (hεz : (ε (yF C.atInf)).coeff (w.ys.length : ℤ) = ι (ev w.μ w.z0))
    (hεK : ∀ a : K, ε (algebraMap K (FF C.atInf) a) = HahnSeries.C (ι (algebraMap K (Kμ w.μ) a))) :
    (∀ k < (liftInfC C B R w).ys.length, (ε (yF C.atInf)).coeff (k : ℤ) =
      ι (ev w.μ (lget (liftInfC C B R w).ys k))) ∧
    (ε (yF C.atInf)).coeff ((liftInfC C B R w).ys.length : ℤ) = ι (ev w.μ (liftInfC C B R w).z0) := by
  have hy : ∀ k < w.ys.length + 1, (ε (yF C.atInf)).coeff (k : ℤ) =
      ι (Risch.GC.K.ev w.μ (lget (w.ys ++ [w.z0]) k)) := by
    intro k hk
    rw [Risch.GC.C6c.lget_append_single]
    rcases Nat.lt_or_ge k w.ys.length with h1 | h1
    · rw [if_pos h1]; exact hεy k h1
    · obtain rfl : k = w.ys.length := by omega
      rw [if_neg (lt_irrefl _), if_pos rfl]; exact hεz
  have h : ∀ k < (Risch.GC.C6c.liftU C.atInf w (infAmt C B R w)).ys.length + 1,
      (ε (yF C.atInf)).coeff (k : ℤ) = ι (Risch.GC.K.ev w.μ (lget ((Risch.GC.C6c.liftU C.atInf w
        (infAmt C B R w)).ys ++ [(Risch.GC.C6c.liftU C.atInf w (infAmt C B R w)).z0]) k)) := by
    refine Risch.GC.C6c.eps_liftU (D := C.atInf) hc ι ?_ hεx hy _
    exact hεK
  have hlen : (liftInfC C B R w).ys.length =
      (Risch.GC.C6c.liftU C.atInf w (infAmt C B R w)).ys.length := rfl
  refine ⟨fun k hk => ?_, ?_⟩
  · have h2 := h k (by omega)
    rw [Risch.GC.C6c.lget_append_single, if_pos (by rw [← hlen]; exact hk)] at h2
    exact h2
  · have h2 := h (liftInfC C B R w).ys.length (by omega)
    rw [Risch.GC.C6c.lget_append_single, if_neg (by rw [← hlen]; exact lt_irrefl _),
      if_pos (by rw [← hlen])] at h2
    exact h2

/-- **The lifted witness's expansion** (`ι = id`): an expansion of `w` is one of `readInfC`'s lifted witness. -/
theorem isExpansion_liftInfC {C : Curve K} [Fact (Irreducible C.atInf.toPolyK)] {B : OrderBasis K} {R : BElt K}
    {Bi : OrderBasis K} {π : (Poly K)} {w : (PlaceWK K W)}
    (hc : Risch.GC.K.checkPlaceK S C.atInf Bi π w = true) [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C.atInf w (RingEquiv.refl _) ε) :
    IsExpansion C.atInf (liftInfC C B R w) (RingEquiv.refl _) ε := by
  have hx : ε (xF C.atInf) = HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (PowerSeries.map (RingHom.id (Kμ w.μ)) (xPS w)) := by
    rw [PowerSeries.map_id]; exact Risch.GC.K.eps_xF hε
  have h := eps_liftInfC (B := B) (R := R) (L := Kμ w.μ) (ε := ε) hc (RingHom.id (Kμ w.μ)) hx
    (fun k hk => by rw [RingHom.id_apply, ev_apply]; exact hε.2.1 k hk)
    (by rw [RingHom.id_apply, ev_apply]; exact hε.2.2.1) (fun a => by simpa using hε.2.2.2 a)
  refine ⟨hε.1, fun i hi => ?_, ?_, hε.2.2.2⟩
  · exact (h.1 i hi).trans (ev_apply _ _)
  · exact h.2.trans (ev_apply _ _)

lemma length_liftInfC (C : Curve K) (B : OrderBasis K) (R : BElt K)
    (w : (PlaceWK K W)) :
    (liftInfC C B R w).ys.length = w.ys.length + infAmt C B R w :=
  (Risch.GC.C6c.liftWN_fields C.atInf w _).2.2.2.2

/-- **§28.21 (ii): the reading at a checked place at infinity always succeeds** (the lift puts `resInfAt`'s index
`K = e + e·S` below `|ys|`, and the quotient series `num/den` passes the check: `den(0)` is `Q̃(0) ≠ 0`). -/
theorem readInfC_isSome {C : Curve K} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    {B : OrderBasis K} {mc : MaxCert K} (hmax : BasisFacts C B mc) {Bi : OrderBasis K} {R : BElt K} (hd : R.d ≠ 0)
    {w : (PlaceWK K W)}
    (hc : Risch.GC.K.checkPlaceK S C.atInf Bi pXK w = true) :
    ∃ v, readInfC C B R w = some v := by
  have pc := placeCheck_liftInfC (B := B) (R := R) hc
  set w1 := liftInfC C B R w with hw1
  have hμm := monic_of_lc pc.μlc
  have : Fact (Irreducible (tp w1.μ)) := ⟨S.sound _ _ pc.μIrr⟩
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
    rw [pow_one, PowerSeries.X_dvd_iff, show tp (pXK : (Poly K)) = Polynomial.X from CPolynomial.X_toPoly] at h1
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
    exact (map_ne_zero (algebraMap K (Kμ w1.μ))).2 hQt0
  -- unfold the reading
  set T := max (w1.M + 1) (w1.ys.length + 1) with hT
  have hr : readInfC C B R w = resInfAt C B R w1 (smul' w1.μ T
      (w1.elemSeries C.atInf (powBK (K := K) C.n) T ((infCoords C B (R.c.map fun c => [c]) R.d [0]).2.getD 0 [])).1
      (sinvT w1.μ T (sevalQ w1.μ T (recip Qd Qd.natDegree) (w1.xs T)))) := rfl
  rw [hr]
  have he : w1.e = w.e := rfl
  have hN0 : w.ys.length = w.ys.length := rfl
  have he0 : w.e = w.e := rfl
  unfold infAmt at hlen
  rw [hN0, he0] at hlen
  unfold resInfAt
  generalize hP : infCoords C B (R.c.map fun c => [c]) R.d [0] = P at hlen ⊢
  obtain ⟨S, As⟩ := P
  dsimp only at hlen ⊢
  set num := (w1.elemSeries C.atInf (powBK (K := K) C.n) T (As.getD 0 [])).1 with hnum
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

/-- A place of a checked fibre gives K's `PlaceCheck` through `ofK`. -/
lemma placeCheck_ofK {C : Curve K} {B : OrderBasis K} {π : (Poly K)}
    {fw : (FibreWK K W)}
    (h : Risch.GC.K.checkFibreK S C B fw = true) (hπ : fw.π = π)
    {w : (PlaceWK K W)} (hw : w ∈ fw.places) :
    PlaceCheck S C B π w := by
  apply placeCheck_of
  rw [← hπ]
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.1.1.1 w hw).1

lemma readFinC_eq (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) :
    ∃ q, readFinC C B R w = resFinAt C B R w q := ⟨_, rfl⟩

end Risch.GK.C4
