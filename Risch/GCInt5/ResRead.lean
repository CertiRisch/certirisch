import Risch.GCInt5.Canon

/-!
# ADR 0035 (GI5a): residues read off G2's place witnesses (GI5-S1a, GI5-S1b)

**GI5-S1b** is ADR 0032's `GReal.res_r_inf` keeping the coefficient instead of showing it zero:
`q·D̃ ≡ num` below `K + 1` determines `[s^K](Num/Den) = q_K` (`coeff_quot_eq`, the nonzero version of
`coeff_quot_eq_zero`), and `res_at_inf`'s unit `−e·c⁻¹·c^{−S}` is `ev(pC (−e)·cPowNeg w S)` through
the checked inverse `cinv` (`c_unit`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

section Generic

open Risch.Hyp.Laurent

variable {K : Type*} [Field K]

/-- **The residue at a finite place** (`x = α + c₁ tᵉ`): with `Z · tᵒ · Den = Num` (`Den` a unit),
`res(Z · ld x) = e·c₁·[t^{o−e}](Num/Den)`. -/
lemma res_at_fin [CharZero K] (Z : LaurentSeries K) (α c₁ : K) (e o : ℕ)
    {Num Den : PowerSeries K} (hDen : PowerSeries.constantCoeff Den ≠ 0)
    (h : Z * HahnSeries.single (o : ℤ) 1 * HahnSeries.ofPowerSeries ℤ K Den =
      HahnSeries.ofPowerSeries ℤ K Num) :
    res (Z * ld (algebraMap K (LaurentSeries K) α + HahnSeries.single (e : ℤ) c₁)) =
      (e : K) * c₁ * (if (o : ℤ) - e < 0 then 0 else
        PowerSeries.coeff ((o : ℤ) - e).toNat (Num * Den⁻¹)) := by
  have hD0 : HahnSeries.ofPowerSeries ℤ K Den ≠ 0 := by
    intro h0; apply hDen
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ),
      h0]; rfl
  have hZ : Z = HahnSeries.single (-(o : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K (Num * Den⁻¹) := by
    rw [map_mul, ofPowerSeries_inv hDen, ← h, mul_assoc Z, mul_assoc Z, mul_inv_cancel_right₀ hD0,
      ← mul_assoc, mul_comm _ Z, mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    exact (mul_one Z).symm
  have hld : ld (algebraMap K (LaurentSeries K) α + HahnSeries.single (e : ℤ) c₁) =
      HahnSeries.single ((e : ℤ) - 1) ((e : K) * c₁) := by
    rw [show algebraMap K (LaurentSeries K) α = HahnSeries.single 0 α by
        rw [← C_eq_algebraMap', HahnSeries.C_apply], ld, map_add, ← ld,
      ← ld, ld_single, ld_single]
    simp
  rw [hld, hZ, mul_comm, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
    single_eq_C_mul, mul_assoc, res_smul, res_single_mul']
  have e1 : -1 - ((e : ℤ) - 1 + -(o : ℤ)) = (o : ℤ) - e := by ring
  rw [e1]
  split_ifs with h1
  · rfl
  · rw [show ((o : ℤ) - e).natAbs = ((o : ℤ) - e).toNat by omega]

end Generic

section Degree

variable {μ : PQ} [Fact (Irreducible (CPolynomial.toPoly μ))]

/-- The powers of a series supported in degrees `≤ e` are supported in degrees `≤ e·i`. -/
lemma coeff_pow_high {F : PowerSeries (Kμ μ)} {e : ℕ} (hF : ∀ b > e, PowerSeries.coeff b F = 0)
    (i : ℕ) : ∀ j > e * i, PowerSeries.coeff j (F ^ i) = 0 := by
  induction i with
  | zero => intro j hj; rw [pow_zero, PowerSeries.coeff_one, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  | succ i ih =>
    intro j hj
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases hb : x.2 > e
    · rw [hF _ hb, mul_zero]
    · rw [ih x.1 (by rw [Nat.mul_succ] at hj; omega), zero_mul]

/-- `ρ(P) = P(x(t))` has no coefficient beyond `e·deg P`. -/
lemma coeff_rhoW_high (w : PlaceW) [Fact (Irreducible (CPolynomial.toPoly w.μ))] (P : ℚ[X]) :
    ∀ j > w.e * P.natDegree, PowerSeries.coeff j (rhoW w P) = 0 := by
  have hx : ∀ b > w.e, PowerSeries.coeff b (xPS w) = 0 := by
    intro b hb
    rw [xPS, map_add, PowerSeries.coeff_C, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), zero_add,
      PowerSeries.coeff_C_mul_X_pow, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  intro j hj
  rw [show rhoW w P = Polynomial.aeval (xPS w) P from rfl, Polynomial.aeval_eq_sum_range, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, PowerSeries.coeff_mul, Finset.sum_eq_zero]
  intro x hx'
  have hx'' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx'
  by_cases h0 : x.1 = 0
  · rw [coeff_pow_high hx i x.2 (by
      have : w.e * i ≤ w.e * P.natDegree := Nat.mul_le_mul_left _ (by omega)
      omega), mul_zero]
  · rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, ite_eq_right_of_eq_false _ _ (eq_false h0), zero_mul]

end Degree

section Witness

variable {μ : PQ} [Fact (Irreducible (CPolynomial.toPoly μ))]

/-- **The quotient witness, with its value:** if `q·den ≡ num` at `t^j` for `j ≤ K`, with `num`,
`den` approximating `Num`, `Den` (`Den` a unit), then `[t^K](Num/Den) = q_K` (mod `μ`). -/
lemma coeff_quot_eq (hμ : (CPolynomial.toPoly μ).Monic) {q num den : List PQ}
    {Num Den : PowerSeries (Kμ μ)} {N T' T K : ℕ} (hT : T' ≤ T) (hNT : N ≤ T') (hKN : K < N)
    (hnum : Approx μ N num Num) (hden : Approx μ T' den Den) (hDen : PowerSeries.constantCoeff Den ≠ 0)
    (hq : ∀ j < K + 1, nred μ (lget (smul' μ T q den) j - lget num j) = 0) :
    PowerSeries.coeff K (Num * Den⁻¹) = ev μ (lget q K) := by
  set qh : PowerSeries (Kμ μ) := PowerSeries.mk fun k => ev μ (lget q k)
  have hqh : Approx μ T' q qh := fun k _ => by simp [qh, PowerSeries.coeff_mk]
  have hs := approx_smul' hμ hT hqh hden
  have hlow : ∀ j ≤ K, PowerSeries.coeff j (Num - qh * Den) = 0 := by
    intro j hj
    have h1 := congrArg (ev μ) (hq j (by omega))
    rw [ev_nred hμ, map_sub, map_zero, sub_eq_zero, hs j (by omega), hnum j (by omega)] at h1
    rw [map_sub, h1, sub_self]
  have hsplit : Num * Den⁻¹ = (Num - qh * Den) * Den⁻¹ + qh := by
    rw [sub_mul, mul_assoc, PowerSeries.mul_inv_cancel Den hDen, mul_one, sub_add_cancel]
  rw [hsplit, map_add, PowerSeries.coeff_mul, Finset.sum_eq_zero, zero_add]
  · simp only [qh, PowerSeries.coeff_mk]
  · intro x hx
    rw [hlow x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega), zero_mul]

end Witness

/-- `c^{−1−S}` through the checked inverse. -/
lemma ev_cPowNeg {w : PlaceW} [Fact (Irreducible (tp w.μ))] (hμ : (CPolynomial.toPoly w.μ).Monic)
    (hcu : nred w.μ (w.c * w.cinv) = 1) (S : ℤ) :
    ev w.μ (cPowNeg w S) = (ev w.μ w.c) ^ (-1 - S) := by
  have hc : ev w.μ w.c * ev w.μ w.cinv = 1 := by
    rw [← map_mul, ← ev_nred hμ, hcu, map_one]
  have hc0 : ev w.μ w.c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have hci : ev w.μ w.cinv = (ev w.μ w.c)⁻¹ := eq_inv_of_mul_eq_one_right hc
  unfold cPowNeg
  split_ifs with h
  · rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [map_pow, hci, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg]
    congr 1; ring

section AtInf

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- **GI5-S1b. The residue read at a listed place over `∞` is the residue** (ADR 0032's
`res_r_inf`, with a value). -/
theorem GReal.res_inf_read_of [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : BasisFacts inp.C B mc) (hn : 0 < inp.C.n) {Bi : OrderBasis} {r : BElt}
    (hd : r.d ≠ 0) {w : PlaceW} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck inp.C.atInf Bi pX w)
    {ε : FF inp.C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resInfAt inp.C B r w q = some v)
    (θ : Ck) (hθ : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom) :
    p.res (R.eVal B r) = (tp v).eval₂ (algebraMap ℚ Ck) θ := by
  set ρ := AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hδ : tp r.d ≠ 0 := fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  set Qd := r.d * denExcept B inp.C.n inp.C.n
  have hQd : tp Qd ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  set Qt := tp (recip Qd Qd.natDegree)
  have hQt0 : Qt.coeff 0 ≠ 0 := coeff_zero_recip Qd hQd
  simp only [resInfAt] at hq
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
  -- down to `Ck`
  have hφr : p.φ (R.eVal B r) = lmap ρ (ε (phiInf inp.C b)) := by
    rw [← R.toFF_val, val_eq_vecL, ← div_eq_mul_inv]
    exact RingHom.congr_fun hp b
  have hφx : p.φ R.x = lmap ρ (HahnSeries.single (w.e : ℤ) (ev w.μ w.c))⁻¹ := by
    rw [← R.toFF_xF, ← RingHom.comp_apply, hp, RingHom.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_xF, map_inv₀, ← hτ, map_inv₀]
  rw [DPlace.res, DPlace.w_eq R p, hφr, hφx, ld_lmap, ← map_mul, res_lmap, hres, hval, ev_apply,
    AdjoinRoot.lift_mk]

theorem GReal.res_inf_read [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : checkMaxAt inp.C B mc = true) (hn : 0 < inp.C.n) {Bi : OrderBasis} {r : BElt}
    (hd : r.d ≠ 0) {w : PlaceW} [Fact (Irreducible (tp w.μ))] (pc : PlaceCheck inp.C.atInf Bi pX w)
    {ε : FF inp.C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resInfAt inp.C B r w q = some v)
    (θ : Ck) (hθ : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom) :
    p.res (R.eVal B r) = (tp v).eval₂ (algebraMap ℚ Ck) θ :=
  R.res_inf_read_of (checkMaxAt_basis hmax) hn hd pc hε hq θ hθ p hp

/-- **GI5-S1a. The residue read at a listed finite place is the residue** at every place of the
realization through the witness (`θ` a root of `μ`; `ε` G2's expansion). -/
theorem GReal.res_fin_read_of [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} (hmax : BasisFacts inp.C B mc) {r : BElt} (hd : r.d ≠ 0) {π : PQ}
    {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))] (pc : PlaceCheck inp.C B π w)
    {ε : FF inp.C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resFinAt inp.C B r w q = some v)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF = (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε) :
    p.res (R.eVal B r) = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ := by
  set ρ := AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hc1 : ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hδ : tp r.d ≠ 0 := fun h => hd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  set Qd := r.d * denExcept B inp.C.n inp.C.n with hQddef
  have hQd : tp Qd ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  set b := vecL B inp.C r.c / algebraMap (Polynomial ℚ) (FF inp.C) (tp r.d) with hbdef
  set NumS := ∑ i ∈ Finset.range inp.C.n, rhoW w (tp (lget (numPolyL B inp.C.n r.c) i)) *
    sigmaW hε (yOC inp.C) ^ i with hNumS
  set DenS := rhoW w (tp Qd) with hDenS
  -- `ε(b)·DenS = NumS`
  have hrd : ε (algebraMap (Polynomial ℚ) (FF inp.C) (tp r.d)) ≠ 0 :=
    (map_ne_zero ε).2 (fun h0 => hδ (algebraMap_injective inp.C (h0.trans (map_zero _).symm)))
  have hmul : ε b * HahnSeries.ofPowerSeries ℤ _ DenS = HahnSeries.ofPowerSeries ℤ _ NumS := by
    have h1 := congrArg (HahnSeries.ofPowerSeries ℤ (Kμ w.μ)) (sigma_zOC_mul hε hmax r.c)
    rw [map_mul, ofPS_sigma, ← eps_algebraMap hε] at h1
    rw [← h1, hDenS, CPolynomial.toPoly_mul, map_mul, map_mul, ← eps_algebraMap hε,
      ← eps_algebraMap hε, hbdef, map_div₀, ← mul_assoc, div_mul_cancel₀ _ hrd]
    rfl
  simp only [resFinAt] at hq
  set N := w.ys.length with hN
  set T := w.e * Qd.natDegree + N + 1 with hT
  set num := (w.elemSeries inp.C B T r.c).1 with hnum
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
  -- down to `Ck`
  have hφr : p.φ (R.eVal B r) = lmap ρ (ε b) := by
    rw [← R.toFF_val, val_eq_vecL, ← div_eq_mul_inv]
    exact RingHom.congr_fun hp b
  have hφx : p.φ R.x = lmap ρ (algebraMap _ (LaurentSeries (Kμ w.μ)) (ev w.μ w.α) +
      HahnSeries.single (w.e : ℤ) (ev w.μ w.c)) := by
    rw [← R.toFF_xF, ← RingHom.comp_apply, hp, RingHom.comp_apply, eps_xF_eq hε]
  rw [DPlace.res, DPlace.w_eq R p, hφr, hφx, ld_lmap, ← map_mul, res_lmap, hres, hval, ev_apply,
    AdjoinRoot.lift_mk]

theorem GReal.res_fin_read [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) {r : BElt} (hd : r.d ≠ 0) {π : PQ}
    {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))] (pc : PlaceCheck inp.C B π w)
    {ε : FF inp.C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C w (RingEquiv.refl _) ε)
    {q : List PQ} {v : PQ} (hq : resFinAt inp.C B r w q = some v)
    (θ : Ck) (hθ : (CPolynomial.toPoly w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF = (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε) :
    p.res (R.eVal B r) = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ :=
  R.res_fin_read_of (checkMaxAt_basis hmax) hd pc hε hq θ hθ p hp

end AtInf

end Risch.GCInt
