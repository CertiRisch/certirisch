import Risch.GK.C4.ReadRes
import Risch.Algebraic.Generic.GC.C6a.ReadBC
import Risch.Algebraic.Generic.GCInt5.ResRead

/-!
# ADR 0065 GK group 5 (over a field `K`): C6a-4 (b)'s readings through `ι` (`res_fin_bc`, `res_inf_bc`)

Ported from `Risch/GC/C6a/ReadBC.lean` (ADR 0065 §28.53 decision 3: `C6a/ReadBC` is group 5): the two algebraic
cores the root-block semantic layer reads residues with, `res_fin_bc` and `res_inf_bc`, with a constant field `K` for
`ℚ` and any `ι : K[z]/(μ) →+* L`. The one ℚ-specific step (a ring hom out of `ℚ` is unique, `RingHom.ext_rat`) is
replaced by a hypothesis `hεK` on the constants: `ε` agrees with `ι` on `K` (the expansion's constant clause,
through `bcMap`, at the call sites). Same proofs otherwise, the generic twins (`Risch.GC.K`, `Risch.GK.GCInt`) in place
of the ℚ lemmas; the field-generic power-series facts (`trunc_eq_iff`, `constantCoeff_map_ne`, `map_inv_ps`) are
reused from the ℚ file. The ℚ file is unchanged. The signed statements C6a-4-S1/S2 (`readFin_bcAt`, `readInf_bcAt`)
are not ported: the root-block layer reads through the cores.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Polynomial CompPoly
open Risch.GC.K Risch.Hyp Risch.Hyp.Laurent Risch.GK.GCInt
open Risch.GC hiding Approx BasisFacts IsExpansion Kμ PlaceCheck X_pow_dvd_rho_pi algebraMap_injective approx_sevalQ approx_smul' approx_xs coeff_zero_recip elem_approx eps_algebraMap ev ev_apply ev_nred ev_nred_eq_zero ev_pC hk infCoords ofPS_sigma placeCheck_of rhoW sigmaW sigma_zOC_mul sord_approx toPoly_denAll_ne_zero vecL xPS yOC
open Risch.GCInt (res_at_fin res_at_inf)
open Risch.GC.C6a (trunc_eq_iff constantCoeff_map_ne map_inv_ps)

namespace Risch.GK.C6a

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

/-- `ι` commutes with evaluating a `K`-polynomial at a power series (`K` acting on `L` through `ι`). -/
lemma map_aeval_psK {A L : Type} [Field A] [Field L] [Algebra K A] (ι : A →+* L) (xs : PowerSeries A) (p : K[X]) :
    letI : Algebra K L := (ι.comp (algebraMap K A)).toAlgebra
    PowerSeries.map ι (Polynomial.aeval xs p) = Polynomial.aeval (PowerSeries.map ι xs) p := by
  letI : Algebra K L := (ι.comp (algebraMap K A)).toAlgebra
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1

/-- **The pulled-back expansion on polynomials in `x`** (`ε` agrees with `ι` on the constants). -/
lemma pull_eps_poly {C : Curve K} [Fact (Irreducible C.toPolyK)] {w : PlaceWK K W} [Fact (Irreducible (tp w.μ))]
    {L : Type} [Field L] (ι : Kμ w.μ →+* L) {ε : FF C →+* LaurentSeries L}
    (hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (ι (algebraMap K (Kμ w.μ) a)))
    (hεx : ε (xF C) = ofPS L (PowerSeries.map ι (xPS w))) (p : K[X]) :
    ε (algebraMap K[X] (FF C) p) = ofPS L (PowerSeries.map ι (rhoW w p)) := by
  letI : Algebra K L := (ι.comp (algebraMap K (Kμ w.μ))).toAlgebra
  rw [Risch.GC.C2.eps_poly ε _ hεx hεK p]
  congr 1
  exact (map_aeval_psK ι (xPS w) p).symm

/-- **`res_fin_alg` through `ι`** (ℚ's `Risch.GC.C6a.res_fin_bc` over `K`). For a ring hom `ε : FF C → L((t))` with
`ε(x) = ι(x(t))`, `ε(y)`'s first `|ys|` coefficients `ι(ysₖ)` and `ε` agreeing with `ι` on `K`, the run's reading at `w`
is the residue of `ε(r)·d(ι(x(t)))`, mapped by `ι`. -/
theorem res_fin_bc {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : BasisFacts C B mc) {r : BElt K} (hd : r.d ≠ 0) {π : Poly K}
    {w : PlaceWK K W} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck S C B π w)
    {L : Type} [Field L] [CharZero L] (ι : Kμ w.μ →+* L) {ε : FF C →+* LaurentSeries L}
    (hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (ι (algebraMap K (Kμ w.μ) a)))
    (hεx : ε (xF C) = ofPS L (PowerSeries.map ι (xPS w)))
    (hεy : ∀ k < w.ys.length, (ε (yF C)).coeff (k : ℤ) = ι (ev w.μ (lget w.ys k)))
    {q : List (Poly K)} {v : Poly K} (hq : resFinAt C B r w q = some v) :
    res (ε (vecL B C r.c / algebraMap (Polynomial K) (FF C) (tp r.d)) *
      ld (algebraMap L (LaurentSeries L) (ι (ev w.μ w.α)) + HahnSeries.single (w.e : ℤ) (ι (ev w.μ w.c)))) =
      ι (ev w.μ v) := by
  have hμm := monic_of_lc pc.μlc
  have hδ : tp r.d ≠ 0 := fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  set Qd := r.d * denExcept B C.n C.n with hQddef
  have hQd : tp Qd ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  set b := vecL B C r.c / algebraMap (Polynomial K) (FF C) (tp r.d) with hbdef
  -- the identity in `FF C`
  have hrd0 : algebraMap (Polynomial K) (FF C) (tp r.d) ≠ 0 :=
    fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hid : b * algebraMap K[X] (FF C) (tp Qd) = ∑ i ∈ Finset.range C.n,
      algebraMap K[X] (FF C) (tp (lget (numPolyL B C.n r.c) i)) * yF C ^ i := by
    rw [hbdef, hQddef, CPolynomial.toPoly_mul, map_mul, ← mul_assoc, div_mul_cancel₀ _ hrd0]
    have h1 := vecL_mul_den hmax r.c
    rw [yval_eq_sum (C := C) _ C.n (length_numPolyL hmax _)] at h1
    exact h1
  -- `ε(y)` is a power series
  have hρ := pull_eps_poly ι hεK hεx
  obtain ⟨Y, hY⟩ := exists_ps_of_integral ε ((PowerSeries.map ι).comp (rhoW w)) (fun a => hρ a)
    (isIntegral_yF C)
  set NumS := ∑ i ∈ Finset.range C.n, PowerSeries.map ι (rhoW w (tp (lget (numPolyL B C.n r.c) i))) * Y ^ i
    with hNumS
  set DenS := rhoW w (tp Qd) with hDenS
  have hmul : ε b * ofPS L (PowerSeries.map ι DenS) = ofPS L NumS := by
    rw [hDenS, ← hρ, ← map_mul, hid, map_sum, hNumS, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hρ, hY]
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
  have hdenA : Approx w.μ T den DenS := approx_sevalQ hμm le_rfl _ (approx_xs w T)
  obtain ⟨hd0, hdo⟩ := sord_approx (T := T) hμm hdenA
  have hDo : PowerSeries.coeff o DenS ≠ 0 := hdo hoT hoT
  have hole : o ≤ w.e * Qd.natDegree := by
    by_contra h
    exact hDo (coeff_rhoW_high w (tp Qd) o (by rw [← CPolynomial.natDegree_toPoly]; omega))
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
  have hZ : ε b * HahnSeries.single (o : ℤ) 1 * ofPS L (PowerSeries.map ι Dt) = ofPS L NumS := by
    rw [← hmul, hDsplit, map_mul, map_pow, PowerSeries.map_X, map_mul, HahnSeries.ofPowerSeries_X_pow,
      mul_assoc]
  have hres := res_at_fin (ε b) (ι (ev w.μ w.α)) (ι (ev w.μ w.c)) w.e o (constantCoeff_map_ne ι hDt0) hZ
  -- the truncation of `y` the run uses
  set Y0 : PowerSeries (Kμ w.μ) := PowerSeries.mk fun k => ev w.μ (lget w.ys k) with hY0def
  have hY0 : ∀ k < N, ev w.μ (lget w.ys k) = PowerSeries.coeff k Y0 := fun k _ => by
    rw [hY0def, PowerSeries.coeff_mk]
  set NumS0 := ∑ i ∈ Finset.range C.n, rhoW w (tp (lget (numPolyL B C.n r.c) i)) * Y0 ^ i with hNumS0
  have hnumA : Approx w.μ N num NumS0 := approx_elem_num hμm (by omega) hY0 r.c
  have hYq : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries L) ^ N}) Y =
      Ideal.Quotient.mk _ (PowerSeries.map ι Y0) := by
    refine (trunc_eq_iff N _ _).2 fun k hk => ?_
    rw [PowerSeries.coeff_map, ← hY0 k hk, ← hεy k hk, hY, HahnSeries.ofPowerSeries_apply_coeff]
  have htr : ∀ k < N, PowerSeries.coeff k (NumS * (PowerSeries.map ι Dt)⁻¹) =
      ι (PowerSeries.coeff k (NumS0 * Dt⁻¹)) := by
    intro k hk
    rw [← PowerSeries.coeff_map]
    revert k
    rw [← trunc_eq_iff, ← map_inv_ps ι hDt0]
    simp only [hNumS, hNumS0, map_sum, map_mul, map_pow, hYq]
  -- the approximations the check reads
  have hdsh : Approx w.μ (T - o) (den.drop o) Dt := by
    intro j hj
    rw [hDt, PowerSeries.coeff_mk, ← hdenA (j + o) (by omega)]
    congr 1
    simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [add_comm]
  rw [hres]
  split_ifs at hq with hK hall
  · cases hq
    simp [hK]
  · cases hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hall
    obtain ⟨hKN, hall⟩ := hall
    simp only [hK, ite_false]
    have hco : PowerSeries.coeff ((o : ℤ) - w.e).toNat (NumS0 * Dt⁻¹) =
        ev w.μ (lget q ((o : ℤ) - w.e).toNat) :=
      coeff_quot_eq hμm (N := N) (T' := T - o) (T := T) (by omega) (by omega) (by omega) hnumA
        hdsh hDt0 hall
    rw [htr _ (by omega), hco, ev_nred hμm, map_mul, map_mul, map_mul, map_mul, ev_pC]
    push_cast
    rw [map_natCast]

/-- **`res_inf_alg` through `ι`** (ℚ's `Risch.GC.C6a.res_inf_bc` over `K`). At a place over `∞` of `C.atInf`
(`x = τ⁻¹`), the run's reading at `w` is the residue of `ε(φ_∞(r))·d(τ⁻¹)`, `τ = ι(c)·sᵉ`, mapped by `ι`. -/
theorem res_inf_bc {C : Curve K} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    {B : OrderBasis K} {mc : MaxCert K}
    (hmax : BasisFacts C B mc) (hn : 0 < C.n) {Bi : OrderBasis K} {r : BElt K}
    (hd : r.d ≠ 0) {w : PlaceWK K W} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck S C.atInf Bi pXK w)
    {L : Type} [Field L] [CharZero L] (ι : Kμ w.μ →+* L) {ε : FF C.atInf →+* LaurentSeries L}
    (hεK : ∀ a : K, ε (algebraMap K (FF C.atInf) a) = HahnSeries.C (ι (algebraMap K (Kμ w.μ) a)))
    (hεx : ε (xF C.atInf) = ofPS L (PowerSeries.map ι (xPS w)))
    (hεy : ∀ k < w.ys.length, (ε (yF C.atInf)).coeff (k : ℤ) = ι (ev w.μ (lget w.ys k)))
    {q : List (Poly K)} {v : Poly K} (hq : resInfAt C B r w q = some v) :
    res (ε (phiInf C (vecL B C r.c / algebraMap (Polynomial K) (FF C) (tp r.d))) *
      ld (HahnSeries.single (w.e : ℤ) (ι (ev w.μ w.c)))⁻¹) = ι (ev w.μ v) := by
  have hμm := monic_of_lc pc.μlc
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
  have hid := phiInf_basis C hmax (r.c.map fun c => [c]) r.d hδ [0] 0 hn
  rw [hic] at hid
  simp only [List.getD_cons_zero, zpow_zero, one_mul] at hid
  set b := vecL B C r.c / algebraMap (Polynomial K) (FF C) (tp r.d)
  have hb : vecL B C (colN (r.c.map fun c => [c]) C.n 0) = vecL B C r.c := by
    refine vecL_congr fun i hi => ?_
    simp only [colN, mget, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases r.c[i]? <;> rfl
  rw [hb] at hid
  set As0 := As.getD 0 []
  -- `ev α = 0` (a place over `t`)
  have hα : ev w.μ w.α = 0 := by
    have h1 := (X_pow_dvd_rho_pi pc 1).2 pc.e_pos
    rw [pow_one, PowerSeries.X_dvd_iff, show tp (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly] at h1
    have h2 : rhoW w Polynomial.X = xPS w := by
      simp [rhoW]
    rw [h2, xPS, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, zero_pow (by have := pc.e_pos; omega), mul_zero, add_zero] at h1
    exact h1
  have hc1 : ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hc1' : ι (ev w.μ w.c) ≠ 0 := (_root_.map_ne_zero ι).2 hc1
  -- `τ = ε(t) = ι(c)·sᵉ`
  have hτ : ε (xF C.atInf) = HahnSeries.single (w.e : ℤ) (ι (ev w.μ w.c)) := by
    rw [hεx, xPS, hα, map_zero, zero_add, map_mul, map_pow, PowerSeries.map_C,
      PowerSeries.map_X, map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  -- the denominator `Q̃(t)` is a unit
  set Den := rhoW w Qt with hDendef
  have hDen0 : PowerSeries.constantCoeff Den ≠ 0 := by
    have h1 : PowerSeries.constantCoeff Den = algebraMap K (Kμ w.μ) (Qt.coeff 0) := by
      rw [hDendef, show rhoW w Qt = Polynomial.aeval (xPS w) Qt from rfl, Polynomial.aeval_def,
        Polynomial.hom_eval₂]
      have h2 : PowerSeries.constantCoeff (xPS w) = 0 := by
        rw [xPS, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_C, hα, zero_pow (by have := pc.e_pos; omega), mul_zero, add_zero]
      rw [h2, Polynomial.eval₂_at_zero]
      rfl
    rw [h1]
    exact (_root_.map_ne_zero _).2 hQt0
  -- `ε` on `FF C.atInf`
  have hρ := pull_eps_poly ι hεK hεx
  obtain ⟨Y, hY⟩ := exists_ps_of_integral ε ((PowerSeries.map ι).comp (rhoW w)) (fun a => hρ a)
    (isIntegral_yF C.atInf)
  set NumS := ∑ i ∈ Finset.range C.atInf.n, PowerSeries.map ι (rhoW w (tp (lget As0 i))) * Y ^ i with hNumS
  have hmul : ε (phiInf C b) * (HahnSeries.single (w.e : ℤ) (ι (ev w.μ w.c))) ^ S *
      ofPS L (PowerSeries.map ι Den) = ofPS L NumS := by
    rw [← hτ, hDendef, ← hρ, ← map_zpow₀, ← map_mul, ← map_mul, hid, Risch.GC.K.vecL_powB, map_sum, hNumS, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hρ, hY]
  have hres := res_at_inf _ w.e hc1' S (constantCoeff_map_ne ι hDen0) hmul
  -- the truncation of `y` the run uses
  set N := w.ys.length with hN
  set Y0 : PowerSeries (Kμ w.μ) := PowerSeries.mk fun k => ev w.μ (lget w.ys k) with hY0def
  have hY0 : ∀ k < N, ev w.μ (lget w.ys k) = PowerSeries.coeff k Y0 := fun k _ => by
    rw [hY0def, PowerSeries.coeff_mk]
  set NumS0 := ∑ i ∈ Finset.range C.atInf.n, rhoW w (tp (lget As0 i)) * Y0 ^ i with hNumS0
  have hnumA : Approx w.μ N (w.elemSeries C.atInf (powBK (K := K) C.atInf.n) (max (w.M + 1) (N + 1)) As0).1 NumS0 := by
    have := Risch.GC.K.approx_elem_num (C := C.atInf) (B := powBK (K := K) C.atInf.n) hμm
      (T := max (w.M + 1) (N + 1)) (by omega) hY0 As0
    convert this using 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Risch.GC.K.lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]
    rfl
  have hYq : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries L) ^ N}) Y =
      Ideal.Quotient.mk _ (PowerSeries.map ι Y0) := by
    refine (trunc_eq_iff N _ _).2 fun k hk => ?_
    rw [PowerSeries.coeff_map, ← hY0 k hk, ← hεy k hk, hY, HahnSeries.ofPowerSeries_apply_coeff]
  have htr : ∀ k < N, PowerSeries.coeff k (NumS * (PowerSeries.map ι Den)⁻¹) =
      ι (PowerSeries.coeff k (NumS0 * Den⁻¹)) := by
    intro k hk
    rw [← PowerSeries.coeff_map]
    revert k
    rw [← trunc_eq_iff, ← map_inv_ps ι hDen0]
    simp only [hNumS, hNumS0, map_sum, map_mul, map_pow, hYq]
  rw [hres]
  split_ifs at hq with hK hall
  · cases hq
    simp only [hK, ite_true, mul_zero, map_zero]
  · cases hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hall
    obtain ⟨hKN, hall⟩ := hall
    simp only [hK, ite_false]
    have hnat : ((w.e : ℤ) + w.e * S).natAbs = ((w.e : ℤ) + w.e * S).toNat := by omega
    have hco : PowerSeries.coeff ((w.e : ℤ) + w.e * S).toNat (NumS0 * Den⁻¹) =
        ev w.μ (lget q ((w.e : ℤ) + w.e * S).toNat) :=
      coeff_quot_eq hμm (N := N) (T' := max (w.M + 1) (N + 1))
        le_rfl (by omega) (by omega) hnumA
        (approx_sevalQ hμm le_rfl _ (approx_xs w _)) hDen0 hall
    rw [hnat, htr _ (by omega), hco, ev_nred hμm]
    simp only [map_mul, ev_pC, ev_cPowNeg hμm pc.c_unit, map_zpow₀]
    push_cast
    simp only [map_neg, map_natCast]
    rw [zpow_sub₀ hc1', zpow_neg_one, zpow_neg]
    field_simp

end Risch.GK.C6a
