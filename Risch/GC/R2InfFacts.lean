import Risch.GC.R2H0

/-!
# C1 T9: the facts at infinity (ADR 0065 §11.4 T9)

The basis at infinity `t^{δᵢ}·φ(W1ᵢ)` built from Trager's output spans the integral closure of `K[t]` in
`FF C.atInf` (`InfFacts`). Ingredients: the inverse `ψ` of `φ` (`psiInf`, no irreducibility needed), the
"pole only at infinity" lemma (an element integral over `K[x]` becomes integral over `K[t]` after `·t^N`), the
local coordinates at `t = 0` (`LocIn`, via `local_mem`), and the leading-coefficient bound (`lead_bound`).
-/

namespace Risch.GC.R2

open CompPoly Polynomial Risch.GC.K Risch.Diag

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## The inverse of `φ` -/

section Psi

variable (C : Curve K)

/-- `x^{−E}` in `FF C`. -/
noncomputable def xInvE : FF C := AdjoinRoot.of C.toPolyK (((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹)

lemma psi_root : eval₂ ((AdjoinRoot.of C.toPolyK).comp sigK) (yF C * xInvE C) C.atInf.toPolyK = 0 := by
  rw [toPolyK_atInf, eval₂_mul, eval₂_C, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, eval₂_map,
    RingHom.comp_assoc, sigK_comp_sigK, RingHom.comp_id]
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hs : sigK ((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹ = RatFunc.X ^ C.infExp := by
    rw [map_inv₀, map_pow, sigK_X, inv_pow, inv_inv]
  have : ((AdjoinRoot.of C.toPolyK).comp sigK) ((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹ * (yF C * xInvE C) =
      yF C := by
    rw [RingHom.comp_apply, hs, xInvE, mul_comm (yF C), ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero _ hX), map_one, one_mul]
  rw [this, yF, AdjoinRoot.eval₂_root, mul_zero]

/-- **ψ**: `FF C.atInf → FF C`, `t ↦ 1/x` (via `σ`), `w ↦ y·x^{−E}`. -/
noncomputable def psiInf : FF C.atInf →+* FF C := AdjoinRoot.lift _ _ (psi_root C)

lemma psiInf_of (r : RatFunc K) :
    psiInf C (algebraMap (RatFunc K) (FF C.atInf) r) = algebraMap (RatFunc K) (FF C) (sigK r) := by
  rw [AdjoinRoot.algebraMap_eq, psiInf, AdjoinRoot.lift_of, AdjoinRoot.algebraMap_eq]; rfl

lemma psiInf_y : psiInf C (yF C.atInf) = yF C * xInvE C := AdjoinRoot.lift_root (psi_root C)

lemma psi_phi (z : FF C) : psiInf C (AC.phiInf C z) = z := by
  have : (psiInf C).comp (AC.phiInf C) = RingHom.id (FF C) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext r
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← AdjoinRoot.algebraMap_eq, AC.phiInf_of, psiInf_of, sigK_sigK]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [show AdjoinRoot.root C.toPolyK = yF C from rfl, AC.phiInf_y, map_mul, psiInf_y, AC.tInvE,
        ← AdjoinRoot.algebraMap_eq, psiInf_of, xInvE, ← AdjoinRoot.algebraMap_eq, mul_comm (yF C), ← mul_assoc,
        ← map_mul, map_inv₀, map_pow, sigK_X, inv_pow, inv_inv, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero),
        map_one, one_mul]
  exact RingHom.congr_fun this z

lemma phi_psi (z : FF C.atInf) : AC.phiInf C (psiInf C z) = z := by
  have : (AC.phiInf C).comp (psiInf C) = RingHom.id (FF C.atInf) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext r
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← AdjoinRoot.algebraMap_eq, psiInf_of, AC.phiInf_of, sigK_sigK]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [show AdjoinRoot.root C.atInf.toPolyK = yF C.atInf from rfl, psiInf_y, map_mul, AC.phiInf_y, xInvE,
        ← AdjoinRoot.algebraMap_eq, AC.phiInf_of, AC.tInvE, ← AdjoinRoot.algebraMap_eq, mul_comm _ (yF C.atInf),
        mul_assoc, ← map_mul, map_inv₀, map_pow, sigK_X, inv_pow, inv_inv,
        inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), map_one, mul_one]
  exact RingHom.congr_fun this z

lemma phiInf_injective : Function.Injective (AC.phiInf C) :=
  Function.LeftInverse.injective (psi_phi C)

end Psi

/-! ## Pole only at infinity -/

section PoleInf

/-- If `θ` sends `x ↦ 1/t` on `K(x)`, an element integral over `K[x]` is sent to one that becomes integral over
`K[t]` after multiplying by a power of `t` (`K[t, 1/t]`-integrality, then clearing the localization). -/
theorem exists_pow_integral {S1 S2 : Type*} [CommRing S1] [CommRing S2] [Algebra (RatFunc K) S1]
    [Algebra (RatFunc K) S2] [Algebra (Polynomial K) S1] [Algebra (Polynomial K) S2]
    [IsScalarTower (Polynomial K) (RatFunc K) S1] [IsScalarTower (Polynomial K) (RatFunc K) S2]
    (θ : S1 →+* S2) (hθ : ∀ r, θ (algebraMap (RatFunc K) S1 r) = algebraMap (RatFunc K) S2 (sigK r))
    {z : S1} (hz : IsIntegral (Polynomial K) z) :
    ∃ N : ℕ, IsIntegral (Polynomial K) (algebraMap (Polynomial K) S2 (Polynomial.X ^ N) * θ z) := by
  classical
  set Rm := Localization.Away (Polynomial.X : Polynomial K)
  set g : Polynomial K →+* S2 := algebraMap (Polynomial K) S2
  have hXr : (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) ≠ 0 := by
    rw [RatFunc.algebraMap_X]; exact RatFunc.X_ne_zero
  have hu : IsUnit (g Polynomial.X) := by
    rw [show g Polynomial.X = algebraMap (RatFunc K) S2 (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) from
      IsScalarTower.algebraMap_apply _ _ _ _]
    exact (isUnit_iff_ne_zero.2 hXr).map _
  letI : Algebra Rm S2 := (IsLocalization.Away.lift (Polynomial.X : Polynomial K) hu).toAlgebra
  have hlift : ∀ r, algebraMap Rm S2 (algebraMap (Polynomial K) Rm r) = g r := fun r =>
    IsLocalization.lift_eq _ r
  haveI : IsScalarTower (Polynomial K) Rm S2 := IsScalarTower.of_algebraMap_eq fun r => (hlift r).symm
  set φ0 : Polynomial K →+* Rm := Polynomial.eval₂RingHom (algebraMap K Rm)
    (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K))
  have hinv : algebraMap Rm S2 (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)) * g Polynomial.X = 1 := by
    rw [← hlift, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hcomp : (algebraMap Rm S2).comp φ0 = θ.comp (algebraMap (Polynomial K) S1) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, φ0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [IsScalarTower.algebraMap_apply K (Polynomial K) Rm, hlift,
        IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) S1, hθ,
        show (algebraMap (Polynomial K) (RatFunc K)) (Polynomial.C a) = algebraMap K (RatFunc K) a from by
          rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), Polynomial.algebraMap_eq], sigK_const]
      simp only [g]
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) S2,
        IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), Polynomial.algebraMap_eq]
    · simp only [RingHom.comp_apply, φ0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) S1, hθ, RatFunc.algebraMap_X, sigK_X]
      have hg : g Polynomial.X = algebraMap (RatFunc K) S2 RatFunc.X := by
        simp only [g]; rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) S2, RatFunc.algebraMap_X]
      rw [hg] at hinv hu
      have hu' : IsUnit (algebraMap (RatFunc K) S2 RatFunc.X) := hu
      calc algebraMap Rm S2 (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K))
          = algebraMap Rm S2 (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)) *
              (algebraMap (RatFunc K) S2 RatFunc.X * algebraMap (RatFunc K) S2 RatFunc.X⁻¹) := by
            rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one, mul_one]
        _ = algebraMap (RatFunc K) S2 RatFunc.X⁻¹ := by rw [← mul_assoc, hinv, one_mul]
  have hz' : IsIntegral Rm (θ z) := IsIntegral.map_of_comp_eq φ0 θ hcomp hz
  obtain ⟨⟨m, hm⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial K)) (θ z) hz'
  obtain ⟨N, rfl⟩ := hm
  exact ⟨N, by rwa [Submonoid.smul_def, Algebra.smul_def] at hint⟩

end PoleInf

/-! ## Local regularity at `t = 0` -/

section LocalT

open HahnSeries

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

lemma lsP_order_zero {P : Polynomial K} (hP : P.coeff 0 ≠ 0) : (lsP P).order = 0 := by
  have hP0 : P ≠ 0 := fun h => hP (by rw [h, Polynomial.coeff_zero])
  rw [(lsP_order hP0).1, Polynomial.natTrailingDegree_eq_zero.2 (Or.inr hP)]; rfl

/-- `r = a/q` with `q(0) ≠ 0` and `a` polynomial is regular at `0`; and `LS (a/q)·lsP q = lsP a`. -/
lemma LS_mul_lsP (r : RatFunc K) (q a : Polynomial K) (hq : q ≠ 0) (h : ι q * r = ι a) : LS r * lsP q = lsP a := by
  rw [lsP_eq, lsP_eq, ← map_mul, mul_comm, h]

/-- **A rational function with no pole at `0`** has a denominator with nonzero constant term. -/
lemma lb0_denom (r : RatFunc K) (h : LB 0 (LS r)) : ∃ q a : Polynomial K, q.coeff 0 ≠ 0 ∧ ι q * r = ι a := by
  by_cases hr : r = 0
  · exact ⟨1, 0, by simp, by simp [hr]⟩
  set n := r.num
  set d := r.denom
  have hd : d ≠ 0 := RatFunc.denom_ne_zero r
  have hιd : ι d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  have hrd : ι d * r = ι n := by
    have e : r = ι n / ι d := (RatFunc.num_div_denom r).symm
    rw [e]; field_simp
  by_cases hd0 : d.coeff 0 ≠ 0
  · exact ⟨d, n, hd0, hrd⟩
  push Not at hd0
  have hn0 : n.coeff 0 ≠ 0 := by
    intro hn
    exact Polynomial.not_isUnit_X ((RatFunc.isCoprime_num_denom r).isUnit_of_dvd'
      (Polynomial.X_dvd_iff.2 hn) (Polynomial.X_dvd_iff.2 hd0))
  have hLS : LS r ≠ 0 := (map_ne_zero_iff _ (LS : RatFunc K →+* LaurentSeries K).injective).2 hr
  have hmul := LS_mul_lsP r d n hd hrd
  have hord := HahnSeries.order_mul hLS (lsP_ne_zero hd)
  rw [hmul, lsP_order_zero hn0, (lsP_order hd).1] at hord
  have htr : d.natTrailingDegree ≠ 0 := by
    intro h0
    rcases Polynomial.natTrailingDegree_eq_zero.1 h0 with h1 | h1
    · exact hd h1
    · exact h1 hd0
  rcases LB_iff.1 h with h1 | h1
  · exact absurd h1 hLS
  · omega

variable {C : Curve K}

/-- **An integral element at infinity has coordinates in `Bi` with no pole at `t = 0`** (`local_mem`). -/
lemma locIn_of_integral [Nontrivial (FF C.atInf)] {Bi : OrderBasis K} {mci : MaxCert K}
    (h : checkMaxAt C.atInf Bi mci = true) (hp : mci.p = pXK) (x : FF C.atInf)
    (hx : IsIntegral (Polynomial K) x) : LocIn C Bi x := by
  obtain ⟨hmem, hw0⟩ := AC.local_mem h hp x hx
  set w := CPolynomial.toPoly mci.w
  have hw : w ≠ 0 := fun h0 => hw0 (by rw [h0, Polynomial.coeff_zero])
  have hιw : ι w ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hw
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial K)).1 hmem
  refine ⟨fun j => ι (a j) / ι w, ?_, fun j => ?_⟩
  · have e : algebraMap (RatFunc K) (FF C.atInf) (ι w) * x =
        ∑ j, algebraMap (RatFunc K) (FF C.atInf) (ι (a j)) * Bi.elemR C.atInf j := by
      rw [← IsScalarTower.algebraMap_apply, ← ha]
      exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K)]
    calc x = algebraMap (RatFunc K) (FF C.atInf) ((ι w)⁻¹) * (algebraMap (RatFunc K) (FF C.atInf) (ι w) * x) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hιw, map_one, one_mul]
      _ = _ := by
          rw [e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [div_eq_inv_mul]
          rw [← mul_assoc, ← map_mul]
  · show LB 0 (LS (ι (a j) / ι w))
    by_cases ha0 : a j = 0
    · rw [ha0, map_zero, zero_div, map_zero]; exact LB_zero 0
    have hr0 : ι (a j) / ι w ≠ 0 := div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0) hιw
    have hLS : LS (ι (a j) / ι w) ≠ 0 := (map_ne_zero_iff _ (LS : RatFunc K →+* LaurentSeries K).injective).2 hr0
    have hmul := LS_mul_lsP (ι (a j) / ι w) w (a j) hw (by field_simp)
    have hord := HahnSeries.order_mul hLS (lsP_ne_zero hw)
    rw [hmul, lsP_order_zero hw0, add_zero] at hord
    refine LB_iff.2 (Or.inr ?_)
    rw [← hord, (lsP_order ha0).1]
    exact_mod_cast Nat.zero_le _

/-- **Gluing at `t = 0` and away from it**: an element with coordinates in an integral basis regular at `t = 0`,
and integral after `·tᵐ`, is integral. -/
lemma integral_of_locIn {Bi : OrderBasis K} (hint : ∀ j, IsIntegral (Polynomial K) (Bi.elemR C.atInf j))
    {x : FF C.atInf} (hl : LocIn C Bi x) {m : ℕ}
    (hm : IsIntegral (Polynomial K) (algebraMap (Polynomial K) (FF C.atInf) (Polynomial.X ^ m) * x)) :
    IsIntegral (Polynomial K) x := by
  classical
  obtain ⟨c, hx, hLB⟩ := hl
  choose q a hq hqa using fun j => lb0_denom (c j) (hLB j)
  set Q := ∏ j, q j
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hq j
  have hQx : IsIntegral (Polynomial K) (algebraMap (Polynomial K) (FF C.atInf) Q * x) := by
    rw [hx, Finset.mul_sum]
    refine IsIntegral.sum _ fun j _ => ?_
    have hQj : ι Q * c j = ι ((∏ i ∈ Finset.univ.erase j, q i) * a j) := by
      rw [show Q = (∏ i ∈ Finset.univ.erase j, q i) * q j from (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm,
        map_mul, map_mul, mul_assoc, hqa j]
    rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf), ← mul_assoc, ← map_mul, hQj,
      ← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap.mul (hint j)
  have hcop : IsCoprime Q (Polynomial.X ^ m) := by
    have : IsCoprime Polynomial.X Q :=
      (Polynomial.irreducible_X.coprime_iff_not_dvd).2 (fun hd => hQ0 (Polynomial.X_dvd_iff.1 hd))
    exact this.symm.pow_right
  obtain ⟨u, v, huv⟩ := hcop
  have : x = algebraMap (Polynomial K) (FF C.atInf) u * (algebraMap (Polynomial K) (FF C.atInf) Q * x) +
      algebraMap (Polynomial K) (FF C.atInf) v * (algebraMap (Polynomial K) (FF C.atInf) (Polynomial.X ^ m) * x) := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add, huv, map_one, one_mul]
  rw [this]
  exact (isIntegral_algebraMap.mul hQx).add (isIntegral_algebraMap.mul hm)

end LocalT

/-! ## Trager's elements, scaled: `Ẽᵢ = t^{−kᵢ}·φ(Wᵢ)` -/

section Tilde

open HahnSeries

variable (C : Curve K) (Bi : OrderBasis K) (W : List (Elt K))

/-- `Ẽᵢ = t^{−kᵢ}·φ(eltVal Wᵢ)`. -/
noncomputable def tE (i : Fin C.n) : FF C.atInf :=
  algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(kv (Bi := Bi) (E := C.infExp) (n := C.n) W i))) *
    AC.phiInf C (eltVal C (W.getD i ([], 1)))

lemma LS_X_zpow (m : ℤ) : LS ((RatFunc.X : RatFunc K) ^ m) = HahnSeries.single m 1 := by
  rw [map_zpow₀, LS_X, single_one_zpow]

lemma LB_single (m : ℤ) : LB m (HahnSeries.single m (1 : K)) := fun j hj => by
  rw [HahnSeries.coeff_single, if_neg (by omega)]

variable {C Bi W}

/-- `Ẽᵢ` has coordinates in `Bi` with no pole at `t = 0` (Trager's rows have order `≥ kᵢ`). -/
lemma tE_locIn (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0) (i : Fin C.n) : LocIn C Bi (tE C Bi W i) := by
  set k := kv (Bi := Bi) (E := C.infExp) (n := C.n) W i
  refine ⟨fun j => (RatFunc.X : RatFunc K) ^ (-k) *
    rv ((locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n (W.getD i ([], 1))).getD j ⟨0, 1, 0⟩), ?_, fun j => ?_⟩
  · rw [tE, phiInf_eltVal_coords C Bi hdet hden _ (hd i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← map_mul]
  · rw [map_mul, LS_X_zpow, ← TF.ls_eq_rv]
    have h1 := LB_mul (LB_single (K := K) (-k)) (RM_LB (Bi := Bi) (E := C.infExp) (n := C.n) hdet W hd i j)
    rw [neg_add_cancel] at h1
    exact h1

/-- **`Ẽᵢ` is integral over `K[t]`.** -/
theorem tE_integral (hBiint : ∀ j, IsIntegral (Polynomial K) (Bi.elemR C.atInf j))
    (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0)
    (hint : ∀ i : Fin C.n, IsIntegral (Polynomial K) (eltVal C (W.getD i ([], 1)))) (i : Fin C.n) :
    IsIntegral (Polynomial K) (tE C Bi W i) := by
  set k := kv (Bi := Bi) (E := C.infExp) (n := C.n) W i
  obtain ⟨N, hN⟩ := exists_pow_integral (AC.phiInf C) (AC.phiInf_of C) (hint i)
  refine integral_of_locIn (m := N + k.natAbs) hBiint (tE_locIn hdet hden hd i) ?_
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have e : algebraMap (Polynomial K) (FF C.atInf) (Polynomial.X ^ (N + k.natAbs)) * tE C Bi W i =
      algebraMap (Polynomial K) (FF C.atInf) (Polynomial.X ^ (k.natAbs - k).toNat) *
        (algebraMap (Polynomial K) (FF C.atInf) (Polynomial.X ^ N) * AC.phiInf C (eltVal C (W.getD i ([], 1)))) := by
    rw [tE, ← mul_assoc, ← mul_assoc, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf),
      IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf) (Polynomial.X ^ (k.natAbs - k).toNat),
      IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf) (Polynomial.X ^ N),
      ← map_mul, ← map_mul, ← map_mul]
    congr 2
    simp only [map_mul, map_pow, RatFunc.algebraMap_X, ← zpow_natCast, ← zpow_add₀ hX]
    congr 1
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  rw [e]
  exact isIntegral_algebraMap.mul hN

end Tilde

/-! ## Every element integral over `K[t]` is a `K[t]`-combination of the `Ẽᵢ` -/

section Span

open HahnSeries

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

/-- `t^M·p(1/t) = reflect_M(p)` for `deg p ≤ M`. -/
lemma reflect_sig (M : ℕ) (p : Polynomial K) (hp : p.natDegree ≤ M) :
    ι (Polynomial.reflect M p) = (RatFunc.X : RatFunc K) ^ M * sigK (ι p) := by
  have hq : (Polynomial.reflect M p).natDegree ≤ M := by
    have := Polynomial.natDegree_reflect_le (N := M) (p := p); omega
  have h := invXev_reflect M (Polynomial.reflect M p) hq
  rw [Polynomial.reflect_reflect] at h
  rw [← h, mul_comm]
  congr 1
  rw [sigK, sigG_alg, invXev, Polynomial.coe_eval₂RingHom, Polynomial.aeval_def]

variable {C : Curve K} {Bi : OrderBasis K} {W : List (Elt K)}

theorem integral_mem_tE [Nontrivial (FF C.atInf)] {mci : MaxCert K} (hmci : checkMaxAt C.atInf Bi mci = true)
    (hp : mci.p = pXK) (hli : LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j))
    (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0)
    (hspan : ∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ eltSpan C C.n W)
    (hN : (Matrix.of fun i j : Fin C.n =>
      (RM Bi C.infExp C.n W i j).coeff (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i)).det ≠ 0)
    (x : FF C.atInf) (hx : IsIntegral (Polynomial K) x) :
    ∃ b : Fin C.n → Polynomial K, x = ∑ i, b i • tE C Bi W i := by
  classical
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨N, hNint⟩ := exists_pow_integral (psiInf C) (psiInf_of C) hx
  obtain ⟨p, hpx⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial K)).1 (hspan _ hNint)
  -- `x` through φ: `x = t^N·φ(Σ pᵢ Wᵢ)`
  have hφ : AC.phiInf C (∑ i, p i • eltVal C (W.getD i ([], 1))) =
      algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ N)⁻¹ * x := by
    rw [hpx, map_mul, phi_psi, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C), AC.phiInf_of,
      map_pow, RatFunc.algebraMap_X, map_pow, sigK_X, inv_pow]
  have hxeq : x = algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ N) *
      AC.phiInf C (∑ i, p i • eltVal C (W.getD i ([], 1))) := by
    rw [hφ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hX), map_one, one_mul]
  -- the coordinates in `Bi`
  have hcomb := phi_comb C Bi hdet hden W hd p
  obtain ⟨c, hc, hcLB⟩ := locIn_of_integral hmci hp x hx
  have hcc : ∀ j : Fin C.atInf.n, c j = (RatFunc.X : RatFunc K) ^ N * combCoord C Bi W p j := by
    have hdiff : ∑ j : Fin C.atInf.n, (c j - (RatFunc.X : RatFunc K) ^ N * combCoord C Bi W p j) • Bi.elemR C.atInf j
        = 0 := by
      simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hc, sub_eq_zero]
      conv_lhs => rw [hxeq, hcomb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← map_mul]
    intro j
    exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ hdiff j)
  -- the degree bound: `deg pᵢ ≤ N + kᵢ`
  set k : Fin C.n → ℤ := fun i => kv (Bi := Bi) (E := C.infExp) (n := C.n) W i
  have hdeg := lead_bound (fun i j => HahnSeries.single (N : ℤ) (1 : K) * RM Bi C.infExp C.n W i j)
    (fun i => (N : ℤ) + k i)
    (fun i j => LB_mul (LB_single (K := K) (N : ℤ)) (RM_LB (Bi := Bi) (E := C.infExp) (n := C.n) hdet W hd i j))
    (by
      convert hN using 2
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, add_comm, coeff_single_mul_add, one_mul])
    p (fun j => by
      have h1 := hcLB j
      have hLSN : LS ((RatFunc.X : RatFunc K) ^ N) = HahnSeries.single (N : ℤ) (1 : K) := by
        rw [← LS_X_zpow, zpow_natCast]
      rw [hcc j, map_mul, LS_combCoord, hLSN, Finset.mul_sum] at h1
      convert h1 using 2
      ring)
  refine ⟨fun i => Polynomial.reflect (N + k i).toNat (p i), ?_⟩
  have hcoef : ∀ i, ι (Polynomial.reflect (N + k i).toNat (p i)) * (RatFunc.X : RatFunc K) ^ (-(k i)) =
      (RatFunc.X : RatFunc K) ^ N * sigK (ι (p i)) := by
    intro i
    by_cases hp0 : p i = 0
    · rw [hp0]; simp
    have hdi := hdeg i hp0
    have hM : ((N + k i).toNat : ℤ) = N + k i := Int.toNat_of_nonneg (by have := (p i).natDegree.cast_nonneg (α := ℤ); omega)
    rw [reflect_sig _ _ (by omega), mul_right_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hX, hM]
    congr 2; ring
  rw [hxeq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def, tE]
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C), map_mul, AC.phiInf_of,
    IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
  simp only [← mul_assoc, ← map_mul]
  rw [hcoef i]

end Span

/-! ## The emitted basis at infinity in terms of the `Ẽᵢ` -/

section Emit

lemma preInf_den_ne (E n : ℕ) (e : Elt K) (δ : ℤ) (hd : e.2 ≠ 0) : (preInf E n e δ).2 ≠ 0 := by
  have hQ : ∀ f ∈ (toInf E n e.1 e.2).map (fun f => (⟨f.P, f.Q, f.s + δ⟩ : TF K)), f.Q = recip e.2 e.2.natDegree := by
    intro f hf
    simp only [List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact toInf_Q E n e.1 e.2 g hg
  show (_ : Poly K) * _ ≠ 0
  rw [foldl_Q_const _ _ _ hQ, one_mul]
  intro h0
  have := congrArg CPolynomial.toPoly h0
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.toPoly_pow, CPolynomial.toPoly_zero, pXK,
    CPolynomial.X_toPoly] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact tp_ne_zero (recip_ne_zero hd) (pow_eq_zero_iff'.1 h1).1
  · exact Polynomial.X_ne_zero (pow_eq_zero_iff'.1 h1).1

lemma infElt_den_ne (E n : ℕ) (e : Elt K) (δ : ℤ) (hd : e.2 ≠ 0) : (infElt E n e δ).2 ≠ 0 :=
  (eltNorm_spec _ (preInf_den_ne E n e δ hd)).1

lemma infElt_len (E n : ℕ) (e : Elt K) (δ : ℤ) : (infElt E n e δ).1.length = n := by
  simp [infElt, eltNorm, toInf]

variable {C : Curve K}

lemma WinfOf_length (i0 : ℕ) (W : List (Elt K)) (δ : List ℤ) : (WinfOf C i0 W δ).length = C.n := by
  simp [WinfOf]

lemma WinfOf_getD (i0 : ℕ) (W : List (Elt K)) (δ : List ℤ) (j : ℕ) (hj : j < C.n) :
    (WinfOf C i0 W δ).getD j ([], 1) =
      infElt C.infExp C.n ((W1Of C.n i0 W).getD j ([], 1)) ((δ1Of C.n i0 δ).getD j 0) := by
  simp [WinfOf, List.getD_eq_getElem?_getD, hj]

lemma δ1Of_getD {n i0 : ℕ} (h : i0 < n) (δ : List ℤ) (j : Fin n) :
    (δ1Of n i0 δ).getD j 0 = δ.getD (sig h j) 0 := by
  have hl := orderOf_length h
  simp only [δ1Of, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by omega : (j : ℕ) < (orderOf n i0).length), Option.map_some, Option.getD_some]
  rw [show ((sig h j : Fin n) : ℕ) = (orderOf n i0).getD j 0 from rfl, List.getD_eq_getElem (orderOf n i0) 0 (by omega)]

variable {Bi : OrderBasis K} {W : List (Elt K)}

/-- **The emitted basis at infinity is `Ẽ` reindexed, with `c⁻¹·Ẽ_{i0}` in the slot of `1`.** -/
theorem einf_eq (hW : W.length = C.n) (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0)
    {kk : List ℤ} (hkk : kk = (W.map fun e => kRow (locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n e)).map (·.1))
    {i0 : ℕ} (h : i0 < C.n) (hδ0 : (kk.map fun k => -k).getD i0 0 = 0) {c : K} (hc0 : c ≠ 0)
    (hc : eltVal C (W.getD i0 ([], 1)) = algebraMap K (FF C) c) (j : Fin C.n) :
    (obOf (WinfOf C i0 W (kk.map fun k => -k))).elemR C.atInf j =
      if (sig h j : ℕ) = i0 then algebraMap K (FF C.atInf) c⁻¹ * tE C Bi W (sig h j) else tE C Bi W (sig h j) := by
  have hl1 := W1Of_length h W
  have hWl : (WinfOf C i0 W (kk.map fun k => -k)).length = C.n := WinfOf_length _ _ _
  have hd1 : ((W1Of C.n i0 W).getD j ([], 1)).2 ≠ 0 := by
    rw [W1Of_getD h W j]; split_ifs
    · exact one_ne_zero
    · exact hd _
  have hrel : AC.deltaRelJ C.infExp C.n ((obOf (W1Of C.n i0 W)).num.getD j []) (lget (obOf (W1Of C.n i0 W)).den j)
      ((obOf (WinfOf C i0 W (kk.map fun k => -k))).num.getD j []) (lget (obOf (WinfOf C i0 W (kk.map fun k => -k))).den j)
      ((δ1Of C.n i0 (kk.map fun k => -k)).getD j 0) = true := by
    rw [obOf_num _ j (by rw [hl1]; exact j.2), obOf_den _ j (by rw [hl1]; exact j.2),
      obOf_num _ j (by rw [hWl]; exact j.2), obOf_den _ j (by rw [hWl]; exact j.2), WinfOf_getD _ _ _ j j.2]
    exact infElt_rel _ _ _ _ hd1
  have hden1 : lget (obOf (W1Of C.n i0 W)).den j ≠ 0 := by rw [obOf_den _ j (by rw [hl1]; exact j.2)]; exact hd1
  have hdeni : lget (obOf (WinfOf C i0 W (kk.map fun k => -k))).den j ≠ 0 := by
    rw [obOf_den _ j (by rw [hWl]; exact j.2), WinfOf_getD _ _ _ j j.2]; exact infElt_den_ne _ _ _ _ hd1
  rw [AC.delta_elem C _ _ j _ hrel hden1 hdeni, elemR_obOf C _ j (by rw [hl1]; exact j.2), W1_val C h W j,
    δ1Of_getD h]
  have hk : (kk.map fun k => -k).getD (sig h j) 0 = -(kv (Bi := Bi) (E := C.infExp) (n := C.n) W (sig h j)) := by
    have := kk_getD (Bi := Bi) (E := C.infExp) (n := C.n) W hW (sig h j) (sig h j).2
    rw [← hkk] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by rw [hkk]; simp [hW]),
      Option.map_some, Option.getD_some, ← this, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hkk]; simp [hW]), Option.getD_some]
  split_ifs with hs
  · -- the slot of `1`: `δ = 0`, and `Ẽ_{i0} = φ(c) = c`
    have hδ : (kk.map fun k => -k).getD (sig h j) 0 = 0 := by rw [hs]; exact hδ0
    rw [hδ, zpow_zero, map_one, one_mul, map_one, tE, ← hk, hδ, zpow_zero, map_one, one_mul, hs, hc,
      phiInf_algebraMap_K, ← IsScalarTower.algebraMap_apply,
      show algebraMap (Polynomial K) (FF C.atInf) (Polynomial.C c) = algebraMap K (FF C.atInf) c from by
        rw [IsScalarTower.algebraMap_apply K (Polynomial K) (FF C.atInf), Polynomial.algebraMap_eq],
      ← map_mul, inv_mul_cancel₀ hc0, map_one]
  · rw [tE, ← hk]

end Emit

/-! ## Independence -/

section Indep

open HahnSeries

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

variable {C : Curve K} {Bi : OrderBasis K} {W : List (Elt K)}

/-- **The `Ẽᵢ` are `K[t]`-independent** (Trager's Laurent matrix is nonsingular). -/
theorem tE_indep (hli : LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j))
    (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0) (hRM : (RM Bi C.infExp C.n W).det ≠ 0)
    (a : Fin C.n → Polynomial K) (h : ∑ i, a i • tE C Bi W i = 0) : ∀ i, a i = 0 := by
  set k : Fin C.n → ℤ := fun i => kv (Bi := Bi) (E := C.infExp) (n := C.n) W i
  set rvv : Fin C.n → Fin C.atInf.n → RatFunc K := fun i j =>
    rv ((locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n (W.getD i ([], 1))).getD j ⟨0, 1, 0⟩)
  have hexp : ∑ i, a i • tE C Bi W i =
      ∑ j : Fin C.atInf.n, (∑ i, ι (a i) * (RatFunc.X : RatFunc K) ^ (-(k i)) * rvv i j) • Bi.elemR C.atInf j := by
    have hi : ∀ i, a i • tE C Bi W i =
        ∑ j : Fin C.atInf.n, (ι (a i) * (RatFunc.X : RatFunc K) ^ (-(k i)) * rvv i j) • Bi.elemR C.atInf j := by
      intro i
      rw [tE, phiInf_eltVal_coords C Bi hdet hden _ (hd i), Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
      simp only [map_mul, rvv]
      ring
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_smul]
  rw [hexp] at h
  have hc := (Fintype.linearIndependent_iff.1 hli) _ h
  have hv : Matrix.vecMul (fun i => LS (ι (a i) * (RatFunc.X : RatFunc K) ^ (-(k i)))) (RM Bi C.infExp C.n W) = 0 := by
    funext j
    have := congrArg LS (hc j)
    rw [map_sum, map_zero] at this
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← this]
    exact Finset.sum_congr rfl fun i _ => by rw [RM, TF.ls_eq_rv, ← map_mul]
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hRM hv
  intro i
  have h1 : LS (ι (a i) * (RatFunc.X : RatFunc K) ^ (-(k i))) = 0 := congrFun hz i
  have h2 : ι (a i) * (RatFunc.X : RatFunc K) ^ (-(k i)) = 0 :=
    (LS : RatFunc K →+* LaurentSeries K).injective (by rw [h1, map_zero])
  have h3 : ι (a i) = 0 := (mul_eq_zero.1 h2).resolve_right (zpow_ne_zero _ RatFunc.X_ne_zero)
  exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h3

end Indep

/-! ## The facts at infinity -/

section Facts

variable {C : Curve K}

/-- **`InfFacts`**: the basis at infinity built from Trager's output spans the integral closure of `K[t]`, so it
satisfies the local invariant and is maximal at `t`. -/
theorem infFacts {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {W : List (Elt K)}
    {kk : List ℤ} {i0 : ℕ} {c : K} {p : Poly K}
    (hB : R2Inv C B p) (hmc : checkMax C B mc = true)
    (hBi : R2InvLoc C.atInf Bi pXK) (hmci : checkMaxAt C.atInf Bi mci = true) (hp : mci.p = pXK)
    (hWl : W.length = C.n) (hWd : ∀ e ∈ W, e.2 ≠ 0) (hspanW : eltSpan C C.n W = B.spanR C)
    (hRM : (RM Bi C.infExp C.n W).det ≠ 0)
    (hN : (Matrix.of fun i j : Fin C.n =>
      (RM Bi C.infExp C.n W i j).coeff (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i)).det ≠ 0)
    (hkk : kk = (W.map fun e => kRow (locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n e)).map (·.1))
    (hi0 : i0 < C.n) (hδ0 : (kk.map fun k => -k).getD i0 0 = 0) (hc0 : c ≠ 0)
    (hc : eltVal C (W.getD i0 ([], 1)) = algebraMap K (FF C) c) : InfFacts C i0 W kk := by
  classical
  have hl := hB.low
  haveI : Nontrivial (FF C) := KR.nontrivial_FF C hl (by have := hB.n2; omega)
  haveI : Nontrivial (FF C.atInf) := KR.nontrivial_FF C.atInf hBi.low (by have := hBi.n2; omega)
  have hdetBi : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0 := hBi.det
  have hdenBi : ∀ j : Fin C.n, lget Bi.den j ≠ 0 := fun j => (hBi.den j j.2).1
  have hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0 := dF_of W hWl hWd
  obtain ⟨hli, -, -⟩ := bi_facts C hmci
  have hspanI : ∀ x : FF C, x ∈ eltSpan C C.n W ↔ IsIntegral (Polynomial K) x := fun x => by
    rw [hspanW, KR.span_eq_integralClosure_red C B mc hmc, Subalgebra.mem_toSubmodule, mem_integralClosure_iff]
  have hint : ∀ i : Fin C.n, IsIntegral (Polynomial K) (eltVal C (W.getD i ([], 1))) := fun i =>
    (hspanI _).1 (Submodule.subset_span ⟨i, rfl⟩)
  have hBiint : ∀ j, IsIntegral (Polynomial K) (Bi.elemR C.atInf j) := hBi.int
  set Winf := WinfOf C i0 W (kk.map fun k => -k)
  have hWinfl : Winf.length = C.n := WinfOf_length _ _ _
  have hE := fun j => einf_eq (Bi := Bi) hWl hd hkk hi0 hδ0 hc0 hc j
  -- the emitted elements are integral
  have heint : ∀ j : Fin C.atInf.n, IsIntegral (Polynomial K) ((obOf Winf).elemR C.atInf j) := fun j => by
    rw [hE j]
    have ht := tE_integral hBiint hdetBi hdenBi hd hint (sig hi0 j)
    split_ifs
    · exact isIntegral_algebraMap.mul ht
    · exact ht
  -- each `Ẽᵢ` is in the span
  have htmem : ∀ i : Fin C.n, tE C Bi W i ∈ (obOf Winf).spanR C.atInf := by
    intro i
    set j := (sigE hi0).symm i
    have hj : sig hi0 j = i := (sigE hi0).apply_symm_apply i
    have hmemj : (obOf Winf).elemR C.atInf j ∈ (obOf Winf).spanR C.atInf := Submodule.subset_span ⟨j, rfl⟩
    have e := hE j
    rw [hj] at e
    split_ifs at e
    · have : tE C Bi W i = (Polynomial.C c) • (obOf Winf).elemR C.atInf j := by
        have hCc : algebraMap (Polynomial K) (FF C.atInf) (Polynomial.C c) = algebraMap K (FF C.atInf) c := by
          rw [IsScalarTower.algebraMap_apply K (Polynomial K) (FF C.atInf), Polynomial.algebraMap_eq]
        rw [e, Algebra.smul_def, ← mul_assoc, hCc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
      rw [this]; exact Submodule.smul_mem _ _ hmemj
    · rw [← e]; exact hmemj
  have hmem : ∀ x : FF C.atInf, x ∈ (obOf Winf).spanR C.atInf ↔ IsIntegral (Polynomial K) x := by
    intro x
    constructor
    · intro hx
      have hle : (obOf Winf).spanR C.atInf ≤ (integralClosure (Polynomial K) (FF C.atInf)).toSubmodule :=
        Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact heint j)
      exact hle hx
    · intro hx
      obtain ⟨b, rfl⟩ := integral_mem_tE hmci hp hli hdetBi hdenBi hd (fun z hz => (hspanI z).2 hz) hN x hx
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (htmem i)
  -- the shape
  have hd1 : ∀ j (hj : j < C.n), ((W1Of C.n i0 W).getD j ([], 1)).2 ≠ 0 := by
    intro j hj
    have := W1Of_getD hi0 W ⟨j, hj⟩
    simp only at this
    rw [this]; split_ifs
    · exact one_ne_zero
    · exact hd _
  have hden : ∀ j < C.atInf.n, lget (obOf Winf).den j ≠ 0 ∧ ((obOf Winf).num.getD j []).length ≤ C.atInf.n := by
    intro j hj
    rw [obOf_den _ j (by rw [hWinfl]; exact hj), obOf_num _ j (by rw [hWinfl]; exact hj),
      show Winf.getD j ([], 1) = infElt C.infExp C.n ((W1Of C.n i0 W).getD j ([], 1))
        ((δ1Of C.n i0 (kk.map fun k => -k)).getD j 0) from WinfOf_getD (C := C) _ _ _ j hj]
    exact ⟨infElt_den_ne _ _ _ _ (hd1 j hj), by rw [infElt_len]; rfl⟩
  have hdenF : ∀ j : Fin C.atInf.n, (Winf.getD j ([], 1)).2 ≠ 0 := fun j => by
    have := (hden j j.2).1
    rwa [obOf_den _ j (by rw [hWinfl]; exact j.2)] at this
  -- independence
  have hind : ∀ a : Fin C.n → Polynomial K,
      ∑ j : Fin C.n, a j • eltVal C.atInf (Winf.getD j ([], 1)) = 0 → ∀ j, a j = 0 := by
    intro a ha
    set σ := sigE hi0
    set u : Fin C.n → Polynomial K := fun i => if (i : ℕ) = i0 then Polynomial.C c⁻¹ else 1
    set b : Fin C.n → Polynomial K := fun i => a (σ.symm i) * u i
    have hsum : ∑ i, b i • tE C Bi W i = 0 := by
      rw [← ha, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hσj : σ j = sig hi0 j := rfl
      have hbj : b (σ j) = a j * u (sig hi0 j) := by
        show a (σ.symm (σ j)) * _ = _
        rw [Equiv.symm_apply_apply]; rfl
      rw [hbj, ← elemR_obOf C.atInf Winf j (by rw [hWinfl]; exact j.2), hE j, hσj, mul_smul]
      congr 1
      simp only [u]
      split_ifs
      · rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K (Polynomial K) (FF C.atInf), Polynomial.algebraMap_eq]
      · rw [one_smul]
    have hb := tE_indep hli hdetBi hdenBi hd hRM b hsum
    intro j
    have := hb (σ j)
    simp only [b, u] at this
    rw [Equiv.symm_apply_apply] at this
    split_ifs at this
    · exact (mul_eq_zero.1 this).resolve_right (by simp [hc0])
    · simpa using this
  have hdet1 := det_of_indep C.atInf Winf hWinfl hdenF hind
  have hcore : R2Core C.atInf (obOf Winf) :=
    { n2 := hBi.n2, low := hBi.low, numLen := by simp [obOf, hWinfl]; rfl, denLen := by simp [obOf, hWinfl]; rfl
      den := hden, det := hdet1
      one := (hmem 1).2 isIntegral_one
      mul := fun x hx y hy => (hmem _).2 (((hmem x).1 hx).mul ((hmem y).1 hy)) }
  have hBispan : ∀ z ∈ Bi.spanR C.atInf, IsIntegral (Polynomial K) z := by
    have hle : Bi.spanR C.atInf ≤ (integralClosure (Polynomial K) (FF C.atInf)).toSubmodule :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hBiint j)
    exact fun z hz => hle hz
  have hsub : ∀ j : Fin C.atInf.n, Bi.elemR C.atInf j ∈ (obOf Winf).spanR C.atInf := fun j =>
    (hmem _).2 (hBiint j)
  obtain ⟨P, hP⟩ := discOf_rel hcore hBi.toCore hsub
  have hdisc : discOf C.atInf (obOf Winf) ≠ 0 := by
    intro h0
    apply hBi.disc0
    apply CPolynomial.toPoly_injective
    rw [hP, h0, CPolynomial.toPoly_zero, mul_zero]
  have hsqf : Squarefree (CPolynomial.toPoly (pXK : Poly K)) := by
    rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]
    exact Polynomial.irreducible_X.squarefree
  refine ⟨⟨hcore.n2, hcore.low, hcore.numLen, hcore.denLen, hden, hdet1, hsqf, hcore.one, hcore.mul,
    (hmem _).2 (hBispan _ hBi.y), fun j => (hmem _).1 (Submodule.subset_span ⟨j, rfl⟩), hdisc⟩,
    fun x hx _ => (hmem x).2 hx⟩

end Facts

/-! ## T9, unconditional -/

section Complete

/-- **T9 (ADR 0065 §11.4): completeness of the absolute-irreducibility decision.** On an absolutely irreducible
input, `absIrrDecide` accepts, with a certificate that passes the signed-off `checkAccept`. -/
theorem absIrrDecide_complete {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (hA : AbsIrr C) :
    ∃ B mc Bi mci δ, absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true :=
  absIrrDecide_complete_mod_inf hn hl hA
    fun _B _mc _Bi _mci _W _kk _i0 _c hB hmc hBi hmci hp hWl hWd _hWlen hspanW hRM hN hkk _hh hi0 hδ0 hc0 hc =>
      infFacts hB hmc hBi hmci hp hWl hWd hspanW hRM hN hkk hi0 hδ0 hc0 hc

end Complete

end Risch.GC.R2
