import Risch.GCInt.NilCheck
import Risch.Hyp.ResInf
import Risch.GC.Div.InfBand

/-!
# ADR 0032 stage GI2: the residue at infinity (Decisions 6), the Laurent-series part

Generic over a field `K` of characteristic 0. With `τ = c₁ sᵉ` (`e ≥ 1`, `c₁ ≠ 0`) and
`Z · τ^S · Den = Num` (`Den` a unit power series), the residue of `Z · ld(τ⁻¹)` (`r dx` with
`x = τ⁻¹`) is `−e · c₁^{−S−1}` times the coefficient of `s^{e + eS}` in `Num / Den`
(`res_at_inf`). Coefficient maps commute with `ld` and `res` (`ld_lmap`, `res_lmap`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial

namespace Risch.GCInt

open Risch.Hyp Risch.Hyp.Laurent

section Generic

variable {K : Type*} [Field K]

lemma single_inv' (a : ℤ) {c : K} (hc : c ≠ 0) :
    (HahnSeries.single a c : LaurentSeries K)⁻¹ = HahnSeries.single (-a) c⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]; rfl

lemma single_zpow (a : ℤ) {c : K} (hc : c ≠ 0) (S : ℤ) :
    (HahnSeries.single a c : LaurentSeries K) ^ S = HahnSeries.single (a * S) (c ^ S) := by
  rcases Int.eq_nat_or_neg S with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, HahnSeries.single_pow, zpow_natCast, nsmul_eq_mul, mul_comm]
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, single_inv' _ (pow_ne_zero _ hc), zpow_neg,
      zpow_natCast, nsmul_eq_mul]
    congr 1; ring_nf

lemma single_eq_C_mul (j : ℤ) (a : K) :
    (HahnSeries.single j a : LaurentSeries K) = HahnSeries.C a * HahnSeries.single j 1 := by
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

lemma ld_single (a : ℤ) (c : K) :
    ld (HahnSeries.single a c : LaurentSeries K) = HahnSeries.single (a - 1) ((a : K) * c) := by
  ext n
  rw [ld, Laurent.coeff_derivative]
  by_cases hn : n = a - 1
  · subst hn; simp
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne (by omega), mul_zero]

lemma ofPowerSeries_inv {D : PowerSeries K} (hD : PowerSeries.constantCoeff D ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K D⁻¹ = (HahnSeries.ofPowerSeries ℤ K D)⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [← map_mul, PowerSeries.mul_inv_cancel D hD, map_one]

lemma res_single_mul' (j : ℤ) (F : PowerSeries K) :
    res (HahnSeries.single j (1 : K) * HahnSeries.ofPowerSeries ℤ K F) =
      if -1 - j < 0 then 0 else PowerSeries.coeff (-1 - j).natAbs F := by
  rw [Laurent.res, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]

/-- **The residue at a place over `∞`.** -/
lemma res_at_inf [CharZero K] (Z : LaurentSeries K) (e : ℕ) {c₁ : K} (hc : c₁ ≠ 0) (S : ℤ)
    {Num Den : PowerSeries K} (hDen : PowerSeries.constantCoeff Den ≠ 0)
    (h : Z * (HahnSeries.single (e : ℤ) c₁) ^ S * HahnSeries.ofPowerSeries ℤ K Den =
      HahnSeries.ofPowerSeries ℤ K Num) :
    res (Z * ld (HahnSeries.single (e : ℤ) c₁)⁻¹) =
      -(e : K) * c₁⁻¹ * c₁ ^ (-S) *
        (if e + e * S < 0 then 0 else PowerSeries.coeff (e + e * S).natAbs (Num * Den⁻¹)) := by
  have hD0 : HahnSeries.ofPowerSeries ℤ K Den ≠ 0 := by
    intro h0; apply hDen
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ),
      h0]; rfl
  have hτ : (HahnSeries.single (e : ℤ) c₁ : LaurentSeries K) ^ S ≠ 0 :=
    zpow_ne_zero _ (HahnSeries.single_ne_zero hc)
  have hZ : Z = HahnSeries.single (-(e * S)) (c₁ ^ (-S)) * HahnSeries.ofPowerSeries ℤ K (Num * Den⁻¹) := by
    rw [map_mul, ofPowerSeries_inv hDen, ← h, single_zpow _ hc, mul_assoc Z, mul_assoc Z,
      mul_inv_cancel_right₀ hD0, ← mul_assoc, mul_comm _ Z, mul_assoc, HahnSeries.single_mul_single,
      neg_add_cancel, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hc)]
    exact (mul_one Z).symm
  rw [hZ, single_inv' _ hc, ld_single, mul_comm, ← mul_assoc, HahnSeries.single_mul_single,
    single_eq_C_mul, mul_assoc, res_smul, res_single_mul']
  have e1 : -1 - (-(e : ℤ) - 1 + -(e * S)) = e + e * S := by ring
  rw [e1]
  push_cast
  ring_nf

/-- Coefficient maps commute with `ld`. -/
lemma ld_lmap {R : Type*} [Field R] (ρ : K →+* R) (F : LaurentSeries K) :
    ld (lmap ρ F) = lmap ρ (ld F) := by
  ext n
  rw [ld, Laurent.coeff_derivative, lmap_coeff, lmap_coeff, ld, Laurent.coeff_derivative, map_mul,
    map_intCast]

lemma res_lmap {R : Type*} [Field R] (ρ : K →+* R) (F : LaurentSeries K) :
    res (lmap ρ F) = ρ (res F) := lmap_coeff ρ F (-1)

end Generic

/-! ## The quotient-series witness (over `ℚ(θ)`) -/

section Witness

open Risch.GC CompPoly

variable {μ : PQ} [Fact (Irreducible (CPolynomial.toPoly μ))]

/-- **The quotient witness:** if `q·den ≡ num` at `t^j` for `j ≤ K` and `q_K ≡ 0` (mod `μ`), with
`num`, `den` approximating `Num`, `Den` (`Den` a unit), then the coefficient of `t^K` in `Num/Den`
is `0`. -/
lemma coeff_quot_eq_zero (hμ : (CPolynomial.toPoly μ).Monic) {q num den : List PQ}
    {Num Den : PowerSeries (Kμ μ)} {N T K : ℕ} (hNT : N ≤ T) (hKN : K < N)
    (hnum : Approx μ N num Num) (hden : Approx μ T den Den) (hDen : PowerSeries.constantCoeff Den ≠ 0)
    (hq : ∀ j < K + 1, nred μ (lget (smul' μ T q den) j - lget num j) = 0)
    (hqK : nred μ (lget q K) = 0) :
    PowerSeries.coeff K (Num * Den⁻¹) = 0 := by
  set qh : PowerSeries (Kμ μ) := PowerSeries.mk fun k => ev μ (lget q k)
  have hqh : Approx μ T q qh := fun k _ => by simp [qh, PowerSeries.coeff_mk]
  have hs := approx_smul' hμ le_rfl hqh hden
  have hlow : ∀ j ≤ K, PowerSeries.coeff j (Num - qh * Den) = 0 := by
    intro j hj
    have h1 := congrArg (ev μ) (hq j (by omega))
    rw [ev_nred hμ, map_sub, map_zero, sub_eq_zero, hs j (by omega), hnum j (by omega)] at h1
    rw [map_sub, h1, sub_self]
  have hsplit : Num * Den⁻¹ = (Num - qh * Den) * Den⁻¹ + qh := by
    rw [sub_mul, mul_assoc, PowerSeries.mul_inv_cancel Den hDen, mul_one, sub_add_cancel]
  rw [hsplit, map_add, PowerSeries.coeff_mul, Finset.sum_eq_zero, zero_add]
  · simp only [qh, PowerSeries.coeff_mk]
    rw [← ev_nred hμ, hqK, map_zero]
  · intro x hx
    rw [hlow x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega), zero_mul]

end Witness

/-! ## At a witnessed place over `∞` -/

section AtInf

open Risch.GC CompPoly
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- At a place over `t` (`π = x` at infinity), `ε(t) = c·sᵉ` exactly. -/
lemma eps_t_eq {D : Curve} [Fact (Irreducible D.toPolyK)] {Bi : OrderBasis} {w : PlaceW}
    [Fact (Irreducible (tp w.μ))] {ε : FF D →+* LaurentSeries (Kμ w.μ)}
    (hε : IsExpansion D w (RingEquiv.refl _) ε) (pc : PlaceCheck D Bi pX w) :
    ε (xF D) = HahnSeries.single (w.e : ℤ) (ev w.μ w.c) := by
  have ho := orderTop_t hε pc
  have he := pc.e_pos
  have hx : ε (xF D) = HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (ev w.μ w.α) +
      PowerSeries.C (ev w.μ w.c) * PowerSeries.X ^ w.e) := by
    rw [hε.1]; ext g; rw [HahnSeries.map_coeff]; rfl
  have hα : ev w.μ w.α = 0 := by
    have h0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (x := ε (xF D)) (i := 0)
      (by rw [ho]; exact_mod_cast (show (0 : ℤ) < w.e by omega))
    rw [hx, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff] at h0
    simpa [PowerSeries.coeff_C_mul_X_pow, show w.e ≠ 0 by omega] using h0
  rw [hx, hα, map_zero, zero_add, map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- **No residue at a witnessed place over `∞` (Decisions 6).** `checkResInfAt` at the place witness
`w` of S9's fibre, with G2's expansion `ε` and a root `θ` of `μ`: the place `p` of `L` with
`p.φ ∘ toFF = ρ ∘ ε ∘ phiInf` has `res_p(r dx) = 0`. -/
theorem GReal.res_r_inf [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : checkMaxAt inp.C B mc = true) (hn : 0 < inp.C.n) {Bi : OrderBasis} {r : BElt}
    (hd : r.d ≠ 0) {w : PlaceW} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck inp.C.atInf Bi pX w)
    {ε : FF inp.C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε)
    {q : List PQ} (hq : checkResInfAt inp.C B r w q = true)
    (θ : Ck) (hθ : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom) :
    p.res (R.eVal B r) = 0 := by
  set ρ := AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hδ : tp r.d ≠ 0 := fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  set Qd := r.d * denExcept B inp.C.n inp.C.n
  have hQd : tp Qd ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  set Qt := tp (recip Qd Qd.natDegree)
  have hQt0 : Qt.coeff 0 ≠ 0 := coeff_zero_recip Qd hQd
  simp only [checkResInfAt] at hq
  generalize hic : infCoords inp.C B (r.c.map fun c => [c]) r.d [0] = P at hq
  obtain ⟨S, As⟩ := P
  dsimp only at hq
  -- the identity at infinity, in `FF C.atInf`
  have hid := phiInf_basis inp.C hmax (r.c.map fun c => [c]) r.d hδ [0] 0 hn
  rw [hic] at hid
  simp only [List.getD_cons_zero, zpow_zero, one_mul] at hid
  set b := vecL B inp.C r.c / algebraMap (Polynomial ℚ) (FF inp.C) (tp r.d)
  have hb : vecL B inp.C (colN (r.c.map fun c => [c]) inp.C.n 0) = vecL B inp.C r.c := by
    refine vecL_congr fun i hi => ?_
    simp only [colN, mget, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases r.c[i]? <;> rfl
  rw [hb] at hid
  -- in `ℚ(θ)((s))`
  set τ := ε (xF inp.C.atInf)
  have hτ : τ = HahnSeries.single (w.e : ℤ) (ev w.μ w.c) := eps_t_eq hε pc
  set Den := rhoW w Qt
  have hDen : ε (algebraMap (Polynomial ℚ) (FF inp.C.atInf) Qt) = HahnSeries.ofPowerSeries ℤ _ Den :=
    eps_algebraMap hε Qt
  have hDen0 : PowerSeries.constantCoeff Den ≠ 0 := by
    have h := HahnSeries.coeff_orderTop_ne (orderTop_unit hε pc Qt hQt0)
    rwa [hDen, show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  have hmul : ε (phiInf inp.C b) * τ ^ S * HahnSeries.ofPowerSeries ℤ _ Den =
      HahnSeries.ofPowerSeries ℤ _ (numP hε (As.getD 0 [])) := by
    rw [← hDen, ← map_zpow₀, ← map_mul, ← map_mul, hid, eps_vecL_powB]
  have hc1 : ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  rw [hτ] at hmul
  have hres := res_at_inf _ w.e hc1 S hDen0 hmul
  -- the check makes the coefficient vanish
  have hzero : (if (w.e : ℤ) + w.e * S < 0 then (0 : Kμ w.μ) else
      PowerSeries.coeff ((w.e : ℤ) + w.e * S).natAbs (numP hε (As.getD 0 []) * Den⁻¹)) = 0 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      List.all_eq_true, List.mem_range, beq_iff_eq] at hq
    split_ifs with hK
    · rfl
    rcases hq with hq | ⟨⟨hKN, hall⟩, hqK⟩
    · exact absurd hq hK
    have hnat : ((w.e : ℤ) + w.e * S).natAbs = ((w.e : ℤ) + w.e * S).toNat := by omega
    rw [hnat]
    refine coeff_quot_eq_zero hμm (N := w.ys.length) (T := max (w.M + 1) (w.ys.length + 1))
      (by omega) (by omega) (approx_numP hμm hε (by omega) _)
      (approx_sevalQ hμm le_rfl _ (approx_xs w _)) hDen0 hall hqK
  -- down to `Ck`
  have hφr : p.φ (R.eVal B r) = lmap ρ (ε (phiInf inp.C b)) := by
    rw [← R.toFF_val, val_eq_vecL, ← div_eq_mul_inv]
    exact RingHom.congr_fun hp b
  have hφx : p.φ R.x = lmap ρ (HahnSeries.single (w.e : ℤ) (ev w.μ w.c))⁻¹ := by
    rw [← R.toFF_xF, ← RingHom.comp_apply, hp, RingHom.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_xF, map_inv₀, ← hτ, map_inv₀]
  rw [DPlace.res, DPlace.w_eq R p, hφr, hφx, ld_lmap, ← map_mul, res_lmap, hres, hzero,
    mul_zero, map_zero]

end AtInf

end Risch.GCInt
