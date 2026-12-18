import Risch.GC.C6a.ResDivDefs
import Risch.GC.C4.ReadRes
import Risch.GC.C2.Expand
import Risch.GCInt.ResInf
import Risch.GC.Div.InfBand

/-!
# ADR 0065 C6a-4 (b): the reading at a base-changed place (signed, §27.11; draft `a29b966b…`)

Class C's algebraic replacement of P8's smooth `res_at_bc`. Route (§27.2 C6a-4 (b), option 2): pull the
`K`-expansion back. For a `K`-expansion `ε` of `C_K` at `bcAt w μₖ`, `ε ∘ bcMap` is a ring hom
`FF C → Kμₖ((t))` that satisfies `w`'s expansion equations through `ι : ℚ[z]/(μ_w) → K[z]/(μₖ)`
(`iotaB`, `z ↦ z`; `μₖ ∣ μ_w`) in place of the identity. C4's `res_fin_alg` / `res_inf_alg` read the
residue from the first `|ys|` coefficients of `ε(y)` and from the exact `x`-series only, so their argument
goes through with every series mapped by `ι` (`res_fin_bc`, `res_inf_bc`): `ε(y)` agrees with the mapped
truncation `Y₀ = Σ_{k<|ys|} ysₖ tᵏ` below `|ys|` (`trunc_eq_iff`), which is all the reading uses.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GC.C2 Risch.GC.C4 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent Risch.GCInt

namespace Risch.GC.C6a

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

/-! ## `ι : ℚ[z]/(μ) → K[z]/(μₖ)` -/

section Iota

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma rb_eval₂_root (μk : Poly K) (a : PQ) :
    (tp a).eval₂ (algebraMap ℚ (AdjoinRoot (tp μk))) (AdjoinRoot.root (tp μk)) =
      AdjoinRoot.mk (tp μk) (tp (mapP a)) := by
  rw [← AdjoinRoot.aeval_eq, ebc_toPoly_mapP, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1

/-- `ι : ℚ[z]/(μ) → K[z]/(μₖ)`, `z ↦ z`, for `μₖ ∣ μ`. -/
noncomputable def iotaB (μ : PQ) (μk : Poly K) (h : tp μk ∣ tp (mapP μ)) :
    AdjoinRoot (tp μ) →+* AdjoinRoot (tp μk) :=
  AdjoinRoot.lift (algebraMap ℚ _) (AdjoinRoot.root _) (by
    rw [rb_eval₂_root, AdjoinRoot.mk_eq_zero]; exact h)

lemma iotaB_ev {μ : PQ} {μk : Poly K} (h : tp μk ∣ tp (mapP μ)) (a : PQ) :
    iotaB μ μk h (ev μ a) = AdjoinRoot.mk _ (tp (mapP a)) := by
  rw [ev_apply, iotaB, AdjoinRoot.lift_mk, rb_eval₂_root]

end Iota

/-! ## Power series facts -/

section PS

variable {A L : Type} [Field A] [Field L]

/-- Agreement below `N` as equality modulo `tᴺ`. -/
lemma trunc_eq_iff (N : ℕ) (P Q : PowerSeries L) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries L) ^ N}) P = Ideal.Quotient.mk _ Q ↔
      ∀ k < N, PowerSeries.coeff k P = PowerSeries.coeff k Q := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

lemma constantCoeff_map_ne (ι : A →+* L) {D : PowerSeries A} (hD : PowerSeries.constantCoeff D ≠ 0) :
    PowerSeries.constantCoeff (PowerSeries.map ι D) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (_root_.map_ne_zero ι).2 hD

lemma map_inv_ps (ι : A →+* L) {D : PowerSeries A} (hD : PowerSeries.constantCoeff D ≠ 0) :
    PowerSeries.map ι D⁻¹ = (PowerSeries.map ι D)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one (constantCoeff_map_ne ι hD)).2 (by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hD, map_one])

lemma map_aeval_ps [Algebra ℚ A] [Algebra ℚ L] (ι : A →+* L) (xs : PowerSeries A) (p : ℚ[X]) :
    PowerSeries.map ι (Polynomial.aeval xs p) = Polynomial.aeval (PowerSeries.map ι xs) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

end PS

/-! ## The pulled-back expansion -/

section Pull

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {w : PlaceW} [Fact (Irreducible (tp w.μ))]
  {L : Type} [Field L] [CharZero L] (ι : Kμ w.μ →+* L) {ε : FF C →+* LaurentSeries L}
  (hεx : ε (xF C) = ofPS L (PowerSeries.map ι (xPS w)))

include hεx in
lemma pull_eps_poly (p : ℚ[X]) :
    ε (algebraMap ℚ[X] (FF C) p) = ofPS L (PowerSeries.map ι (rhoW w p)) := by
  rw [eps_poly ε _ hεx (fun a => by
    show (ε.comp _) a = ((HahnSeries.C).comp _) a
    exact RingHom.congr_fun (RingHom.ext_rat _ _) a) p]
  congr 1
  exact (map_aeval_ps ι (xPS w) p).symm

end Pull

/-! ## The algebraic cores, through `ι` -/

/-- **`res_fin_alg` through `ι`.** For a ring hom `ε : FF C → L((t))` with `ε(x) = ι(x(t))` and `ε(y)`'s first
`|ys|` coefficients `ι(ysₖ)`, the run's reading at `w` is the residue of `ε(r)·d(ι(x(t)))`, mapped by `ι`. -/
theorem res_fin_bc {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts C B mc) {r : BElt} (hd : r.d ≠ 0) {π : PQ}
    {w : PlaceW} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck C B π w)
    {L : Type} [Field L] [CharZero L] (ι : Kμ w.μ →+* L) {ε : FF C →+* LaurentSeries L}
    (hεx : ε (xF C) = ofPS L (PowerSeries.map ι (xPS w)))
    (hεy : ∀ k < w.ys.length, (ε (yF C)).coeff (k : ℤ) = ι (ev w.μ (lget w.ys k)))
    {q : List PQ} {v : PQ} (hq : resFinAt C B r w q = some v) :
    res (ε (vecL B C r.c / algebraMap (Polynomial ℚ) (FF C) (tp r.d)) *
      ld (algebraMap L (LaurentSeries L) (ι (ev w.μ w.α)) + HahnSeries.single (w.e : ℤ) (ι (ev w.μ w.c)))) =
      ι (ev w.μ v) := by
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hδ : tp r.d ≠ 0 := fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  set Qd := r.d * denExcept B C.n C.n with hQddef
  have hQd : tp Qd ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  set b := vecL B C r.c / algebraMap (Polynomial ℚ) (FF C) (tp r.d) with hbdef
  -- the identity in `FF C`
  have hrd0 : algebraMap (Polynomial ℚ) (FF C) (tp r.d) ≠ 0 :=
    fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hmaxK := Risch.K0.Wrap.basisFacts_toK hmax
  have hid : b * algebraMap ℚ[X] (FF C) (tp Qd) = ∑ i ∈ Finset.range C.n,
      algebraMap ℚ[X] (FF C) (tp (lget (numPolyL B C.n r.c) i)) * yF C ^ i := by
    rw [hbdef, hQddef, CPolynomial.toPoly_mul, map_mul, ← mul_assoc, div_mul_cancel₀ _ hrd0]
    have h1 := Risch.GC.K.vecL_mul_den hmaxK r.c
    rw [Risch.GC.K.yval_eq_sum (C := C) _ C.n (Risch.GC.K.length_numPolyL hmaxK _)] at h1
    exact h1
  -- `ε(y)` is a power series
  have hρ := pull_eps_poly ι hεx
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

/-- **`res_inf_alg` through `ι`.** At a place over `∞` of `C.atInf` (`x = τ⁻¹`), for a ring hom
`ε : FF C.atInf → L((s))` with `ε(t) = ι(x(s))` and `ε(y)`'s first `|ys|` coefficients `ι(ysₖ)`, the run's reading
at `w` is the residue of `ε(φ_∞(r))·d(τ⁻¹)`, `τ = ι(c)·sᵉ`, mapped by `ι`. -/
theorem res_inf_bc {C : Curve} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts C B mc) (hn : 0 < C.n) {Bi : OrderBasis} {r : BElt}
    (hd : r.d ≠ 0) {w : PlaceW} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck C.atInf Bi pX w)
    {L : Type} [Field L] [CharZero L] (ι : Kμ w.μ →+* L) {ε : FF C.atInf →+* LaurentSeries L}
    (hεx : ε (xF C.atInf) = ofPS L (PowerSeries.map ι (xPS w)))
    (hεy : ∀ k < w.ys.length, (ε (yF C.atInf)).coeff (k : ℤ) = ι (ev w.μ (lget w.ys k)))
    {q : List PQ} {v : PQ} (hq : resInfAt C B r w q = some v) :
    res (ε (phiInf C (vecL B C r.c / algebraMap (Polynomial ℚ) (FF C) (tp r.d))) *
      ld (HahnSeries.single (w.e : ℤ) (ι (ev w.μ w.c)))⁻¹) = ι (ev w.μ v) := by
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
  set As0 := As.getD 0 []
  -- `ev α = 0` (a place over `t`)
  have hα : ev w.μ w.α = 0 := by
    have h1 := (X_pow_dvd_rho_pi pc 1).2 pc.e_pos
    rw [pow_one, PowerSeries.X_dvd_iff, show tp (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly] at h1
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
    have h1 : PowerSeries.constantCoeff Den = algebraMap ℚ (Kμ w.μ) (Qt.coeff 0) := by
      rw [hDendef, show rhoW w Qt = Polynomial.aeval (xPS w) Qt from rfl, Polynomial.aeval_def,
        Polynomial.hom_eval₂]
      have h2 : PowerSeries.constantCoeff (xPS w) = 0 := by
        rw [xPS, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_C, hα, zero_pow (by have := pc.e_pos; omega), mul_zero, add_zero]
      rw [h2, Polynomial.eval₂_at_zero]
      exact congrArg (fun f : ℚ →+* Kμ w.μ => f (Qt.coeff 0)) (RingHom.ext_rat _ _)
    rw [h1]
    exact (_root_.map_ne_zero _).2 hQt0
  -- `ε` on `FF C.atInf`
  have hρ := pull_eps_poly ι hεx
  obtain ⟨Y, hY⟩ := exists_ps_of_integral ε ((PowerSeries.map ι).comp (rhoW w)) (fun a => hρ a)
    (isIntegral_yF C.atInf)
  set NumS := ∑ i ∈ Finset.range C.atInf.n, PowerSeries.map ι (rhoW w (tp (lget As0 i))) * Y ^ i with hNumS
  have hmul : ε (phiInf C b) * (HahnSeries.single (w.e : ℤ) (ι (ev w.μ w.c))) ^ S *
      ofPS L (PowerSeries.map ι Den) = ofPS L NumS := by
    rw [← hτ, hDendef, ← hρ, ← map_zpow₀, ← map_mul, ← map_mul, hid, vecL_powB, map_sum, hNumS, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hρ, hY]
  have hres := res_at_inf _ w.e hc1' S (constantCoeff_map_ne ι hDen0) hmul
  -- the truncation of `y` the run uses
  set N := w.ys.length with hN
  set Y0 : PowerSeries (Kμ w.μ) := PowerSeries.mk fun k => ev w.μ (lget w.ys k) with hY0def
  have hY0 : ∀ k < N, ev w.μ (lget w.ys k) = PowerSeries.coeff k Y0 := fun k _ => by
    rw [hY0def, PowerSeries.coeff_mk]
  set NumS0 := ∑ i ∈ Finset.range C.atInf.n, rhoW w (tp (lget As0 i)) * Y0 ^ i with hNumS0
  have hnumA : Approx w.μ N (w.elemSeries C.atInf (powB C.atInf.n) (max (w.M + 1) (N + 1)) As0).1 NumS0 := by
    have := approx_elem_num (C := C.atInf) (B := powB C.atInf.n) hμm
      (T := max (w.M + 1) (N + 1)) (by omega) hY0 As0
    convert this using 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]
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

/-! ## The signed statements -/

section BC

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `x` of `bcAt w μₖ` is `ι` of `w`'s. -/
lemma xSeries_bcAt {W₀ W : Type} (Sk : Risch.AlgC.IrrCertSystem K W) (w : Risch.GC.K.PlaceWK ℚ W₀)
    (μk πj : Poly K) (h : tp μk ∣ tp (mapP w.μ)) :
    HahnSeries.map (PlaceWK.bcAt Sk w μk πj).xSeries (RingEquiv.refl (AdjoinRoot (tp μk))).toRingHom =
      ofPS _ (PowerSeries.map (iotaB w.μ μk h)
        (PowerSeries.C (ev w.μ w.α) + PowerSeries.C (ev w.μ w.c) * PowerSeries.X ^ w.e)) := by
  have h1 : HahnSeries.map (PlaceWK.bcAt Sk w μk πj).xSeries (RingEquiv.refl (AdjoinRoot (tp μk))).toRingHom =
      (PlaceWK.bcAt Sk w μk πj).xSeries := by
    ext g; rfl
  rw [h1, Risch.GC.K.PlaceWK.xSeries]
  congr 1
  rw [map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, iotaB_ev, iotaB_ev]
  rfl

end BC

/-- **C6a-4-S1. The reading at a base-changed finite place** (C4's `readFin_eq_res` at `bcAt w μₖ`): for any expansion
`ε` of `C_K` at `bcAt w μₖ`, the residue of `r·dx` is C4's ℚ-reading at `w`, mapped and reduced mod `μₖ`. -/
theorem readFin_bcAt (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d)))
    (π : PQ) (hπ : π ∈ (factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) (v : PQ) (hv : readFinC C B R (ofK w) = some v)
    (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)]
    (μk : Poly (NF P)) (hμk : μk ∈ b2_facs (F P) (mapP w.μ))
    (ε : FF (C.baseChange (NF P)) →+* LaurentSeries (AdjoinRoot (tp μk)))
    (hε : Risch.GC.K.IsExpansion (C.baseChange (NF P))
      (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) π w.α μk)) (RingEquiv.refl _) ε) :
    (ε (bcMap (NF P) C (BElt.val C B R)) * HahnSeries.ofPowerSeries ℤ _
      (PowerSeries.C (AdjoinRoot.mk _ (tp (mapP (pC (w.e : ℚ) * w.c)))) * PowerSeries.X ^ (w.e - 1))).coeff (-1) =
      AdjoinRoot.mk _ (tp (mapP v)) := by
  have hmax : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
  obtain ⟨hlc, hirr, -⟩ := (Risch.AlgC.factorQ_spec _ hd).2.2 qe hqe
  obtain ⟨q, hq⟩ := readFinC_eq C B R (ofK w)
  rw [hq] at hv
  have hfw := checkFibre_fibreC2 F S hB (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB))
    (Risch.GC.K.span_eq_integralClosure C B mc hB) qe.1 hlc hirr
  have pc := placeCheck_ofK hfw (fibreC2_π F S C B mc qe.1) hw
  have : Fact (Irreducible (tp (ofK w).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hμ0 : mapP (K := NF P) w.μ ≠ 0 := by
    rw [Ne, mapRingHom_eq_zero_iff]
    intro h0
    exact hμm.ne_zero (by rw [show (ofK w).μ = w.μ from rfl, h0, CPolynomial.toPoly_zero])
  have hdvd := b2_facs_dvd (F P) hμ0 hμk
  have : Fact (Irreducible (tp μk)) := ⟨b2_facs_irr (F P) hμ0 hμk⟩
  have : CharZero (AdjoinRoot (tp μk)) :=
    charZero_of_injective_algebraMap (algebraMap (NF P) (AdjoinRoot (tp μk))).injective
  have hdvd' : tp μk ∣ tp (mapP (ofK w).μ) := hdvd
  set ι := iotaB (ofK w).μ μk hdvd' with hι
  have hεx : (ε.comp (bcMap (NF P) C)) (xF C) = ofPS _ (PowerSeries.map ι (xPS (ofK w))) := by
    rw [RingHom.comp_apply, bcMap_x]
    exact hε.1.trans (xSeries_bcAt _ _ _ _ hdvd')
  have hεy : ∀ k < (ofK w).ys.length, ((ε.comp (bcMap (NF P) C)) (yF C)).coeff (k : ℤ) =
      ι (ev (ofK w).μ (lget (ofK w).ys k)) := by
    intro k hk
    rw [RingHom.comp_apply, bcMap_y]
    have hk' : k < w.ys.length := hk
    refine (hε.2.1 k (by simpa [PlaceWK.bcAt] using hk')).trans ?_
    show AdjoinRoot.mk _ (tp (lget (w.ys.map mapP) k)) = _
    rw [cbc_lget_map, hι, iotaB_ev]
    rfl
  have core := res_fin_bc hmax hd pc ι hεx hεy hv
  have hld := ld_xseries (ι (ev (ofK w).μ (ofK w).α)) (ι (ev (ofK w).μ (ofK w).c)) w.e pc.e_pos
  have hk : (w.e : AdjoinRoot (tp μk)) * ι (ev (ofK w).μ (ofK w).c) =
      AdjoinRoot.mk _ (tp (mapP (pC (w.e : ℚ) * w.c))) := by
    rw [← iotaB_ev hdvd' (pC (w.e : ℚ) * w.c), ← hι, map_mul, ev_pC]
    push_cast
    rw [map_mul, map_natCast]
    rfl
  rw [hk] at hld
  rw [val_eq_vecL, ← div_eq_mul_inv, ← iotaB_ev hdvd' v, ← hι, ← hld]
  exact core

/-- **C6a-4-S2. The reading at a base-changed place at infinity** (C4's `readInf_eq_res` at `bcAt w μₖ`). -/
theorem readInf_bcAt (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMax C.atInf Bi mci = true) (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C.atInf Bi mci pX).places) (v : PQ) (hv : readInfC C B R (ofK w) = some v)
    (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (C.atInf.baseChange (NF P)).toPolyK)]
    (μk : Poly (NF P)) (hμk : μk ∈ b2_facs (F P) (mapP w.μ)) [Fact (Irreducible (tp μk))]
    (ε : FF (C.atInf.baseChange (NF P)) →+* LaurentSeries (AdjoinRoot (tp μk)))
    (hε : Risch.GC.K.IsExpansion (C.atInf.baseChange (NF P))
      (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) pX w.α μk)) (RingEquiv.refl _) ε) :
    res (ε (bcMap (NF P) C.atInf (phiInf C (vecL B C R.c / algebraMap (Polynomial ℚ) (FF C) (tp R.d)))) *
      ld (HahnSeries.single (w.e : ℤ) (Risch.GC.K.ev μk (mapP w.c)))⁻¹) = AdjoinRoot.mk _ (tp (mapP v)) := by
  have hmax : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  have hfw := checkFibre_fibreC2 F S hBi hmaxI hspanI pX (by simp [pX])
    (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  have pc := placeCheck_ofK hfw (fibreC2_π F S C.atInf Bi mci pX) hw
  have : Fact (Irreducible (tp (ofK w).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hcw := checkPlaceK_of_fibre hfw (fibreC2_π F S C.atInf Bi mci pX) hw
  have pc1 := placeCheck_liftInfC (B := B) (R := R) hcw
  obtain ⟨q, hq⟩ := readInfC_eq C B R (ofK w)
  rw [hq] at hv
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hμ0 : mapP (K := NF P) w.μ ≠ 0 := by
    rw [Ne, mapRingHom_eq_zero_iff]
    intro h0
    exact hμm.ne_zero (by rw [show (ofK w).μ = w.μ from rfl, h0, CPolynomial.toPoly_zero])
  have hdvd := b2_facs_dvd (F P) hμ0 hμk
  have : CharZero (AdjoinRoot (tp μk)) :=
    charZero_of_injective_algebraMap (algebraMap (NF P) (AdjoinRoot (tp μk))).injective
  have hdvd' : tp μk ∣ tp (mapP (ofK w).μ) := hdvd
  set ι := iotaB (ofK w).μ μk hdvd' with hι
  have hεx : (ε.comp (bcMap (NF P) C.atInf)) (xF C.atInf) = ofPS _ (PowerSeries.map ι (xPS (ofK w))) := by
    rw [RingHom.comp_apply, bcMap_x]
    exact hε.1.trans (xSeries_bcAt _ _ _ _ hdvd')
  have hεy : ∀ k < (ofK w).ys.length, ((ε.comp (bcMap (NF P) C.atInf)) (yF C.atInf)).coeff (k : ℤ) =
      ι (ev (ofK w).μ (lget (ofK w).ys k)) := by
    intro k hk
    rw [RingHom.comp_apply, bcMap_y]
    have hk' : k < w.ys.length := hk
    refine (hε.2.1 k (by simpa [PlaceWK.bcAt] using hk')).trans ?_
    show AdjoinRoot.mk _ (tp (lget (w.ys.map mapP) k)) = _
    rw [cbc_lget_map, hι, iotaB_ev]
    rfl
  have hεz : ((ε.comp (bcMap (NF P) C.atInf)) (yF C.atInf)).coeff ((ofK w).ys.length : ℤ) =
      ι (ev (ofK w).μ (ofK w).z0) := by
    rw [RingHom.comp_apply, bcMap_y, show ((ofK w).ys.length : ℤ) =
      ((PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) pX w.α μk)).ys.length : ℤ) by simp [PlaceWK.bcAt]; rfl]
    refine (hε.2.2.1.trans ?_)
    show AdjoinRoot.mk _ (tp (mapP w.z0)) = _
    rw [hι, iotaB_ev]
    rfl
  have hl := eps_liftInfC (B := B) (R := R) hcw ι hεx hεy hεz
  have : Fact (Irreducible (tp (liftInfC C B R (ofK w)).μ)) := ‹Fact (Irreducible (tp (ofK w).μ))›
  have core := res_inf_bc (w := liftInfC C B R (ofK w)) hmax hn hd pc1 ι hεx hl.1 hv
  rw [← iotaB_ev hdvd' v, ← hι, show Risch.GC.K.ev μk (mapP w.c) = ι (ev (ofK w).μ (ofK w).c) from
    (iotaB_ev hdvd' _).symm]
  exact core

end Risch.GC.C6a
