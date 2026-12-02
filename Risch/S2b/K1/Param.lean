import Risch.S2b.K1.Front
import Risch.QLog.Param
import Risch.StructureK.CCBridgeK

/-!
# E1b-K: the `K₀`-log form of the parametric front end's questions (K1-L4–L6 over `K₀`)

Ports of `Risch.QLog`'s L4 section to `expNDK`/`expBDK`/`ldAlpha0K`, through the generic model
cores (`ev0_k0log`, `lc_ratio_k0log`, `alphaSD_k0log_model`). The coefficient map at level `n` is
`LvlK.cst n`; at `Frac (LvlK K₀ n)` (level `n + 1`) it is `LvlK.cst (n + 1) = Frac.C ∘ LvlK.cst n`;
in the model `RatFunc (LvlK K₀ n)` it is `algebraMap ∘ LvlK.cst n`.
-/

namespace Risch.S2b.K1
open Polynomial Risch.Exp Risch.Run Risch.P11b Risch.QLog
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

section Maps
variable {n : ℕ}

/-- The model's coefficient map. -/
noncomputable abbrev ιR (n : ℕ) : K₀ →+* RatFunc (LvlK K₀ n) := (algebraMap (LvlK K₀ n) (RatFunc (LvlK K₀ n))).comp (LvlK.cst n)

theorem toRF_comp_cst : (Frac.toRFHom : Frac (LvlK K₀ n) →+* RatFunc (LvlK K₀ n)).comp
    (LvlK.cst (n + 1)) = ιR (K₀ := K₀) n := by
  ext c
  show Frac.toRF (Frac.C (LvlK.cst n c)) = _
  rw [Frac.toRF_C, RingHom.comp_apply, RatFunc.algebraMap_eq_C]

/-- Into the model at an exp level (`Dt = η₀·t`). -/
theorem k0log_toRF (T' : TowerK K₀ n) (η₀ : LvlK K₀ n) (y : Frac (LvlK K₀ n))
    (h : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
      @IsK₀LogForm K₀ _ (Frac (LvlK K₀ n)) _
        ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩ (LvlK.cst (n + 1)) y) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    letI : Differential (RatFunc (LvlK K₀ n)) :=
      ⟨monomialDerivation (algebraMap (LvlK K₀ n)[X] (RatFunc (LvlK K₀ n)) (C η₀ * X))⟩
    IsK₀LogForm (ιR n) (Frac.toRF y) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (RatFunc (LvlK K₀ n)) :=
    ⟨monomialDerivation (algebraMap (LvlK K₀ n)[X] (RatFunc (LvlK K₀ n)) (C η₀ * X))⟩
  have := @IsK₀LogForm.map K₀ _ (Frac (LvlK K₀ n)) _
    ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩ _ _ _ _ Frac.toRFHom
    (fun y => toRF_derivX η₀ y) _ h
  rwa [toRF_comp_cst] at this

theorem hιK (T : TowerK K₀ n) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    ∀ c : K₀, (LvlK.cst n c)′ = 0 := fun c => Risch.StructureK.D_cst T c

end Maps

section L4
variable {n : ℕ} (T' : TowerK K₀ n) (b0 : LvlK K₀ n)
local notation "φk" => algebraMap (LvlK K₀ n)[X] (RatFunc (LvlK K₀ n))

omit [ToRat K₀] [FastResultant K₀] [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)] in
theorem pm_id_eqK (p : Poly (LvlK K₀ n)) : pm (RingHom.id (LvlK K₀ n)) p = CPolynomial.toPoly p := by
  simp [pm]

set_option maxHeartbeats 2000000 in
/-- **`expNDK` in the model** (`φ = id`): `a(0) ≠ 0`, `h ≠ 0`, and `b/a = f − Dh/h`, with `f` of
`K₀`-log form in `k(t)` when it is in `LvlK K₀ (n+1)`. -/
theorem expNDK_ratio {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1))
    (F : ExpNDK K₀ n m) (hF : expNDK T' b0 f g = some F)
    (hf : letI : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩
      IsK₀LogForm (LvlK.cst (n + 1)) f) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    letI : Differential (RatFunc (LvlK K₀ n)) := ⟨monomialDerivation (φk (C (T'.D b0) * X))⟩
    (pm (RingHom.id _) F.a).eval 0 ≠ 0 ∧ pm (RingHom.id _) F.h ≠ 0 ∧
      IsK₀LogForm (ιR n) (Frac.toRF (ofLK f)) ∧
      φk (pm (RingHom.id _) F.bnum) / φk (X ^ F.kf) / φk (pm (RingHom.id _) F.a) =
        Frac.toRF (ofLK f) - (φk (pm (RingHom.id _) F.h))′ / φk (pm (RingHom.id _) F.h) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  obtain ⟨-, -, -, -, haF, hbF, -⟩ := expNDK_eq_some T' b0 f g F hF
  set η₀ := T'.D b0
  set φ := RingHom.id (LvlK K₀ n)
  have hD : ∀ x : LvlK K₀ n, φ x′ = (φ x)′ := fun _ => rfl
  letI dR : Differential (RatFunc (LvlK K₀ n)) := ⟨monomialDerivation (φk (C η₀ * X))⟩
  obtain ⟨-, hXD, hh0, hXh, hden⟩ := expNDK_facts T' b0 φ f g F hF
  have ha0 : (pm φ F.a).eval 0 ≠ 0 := by
    rw [haF, pm_mul, eval_mul]
    exact mul_ne_zero (fun h => hXD (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])))
      (fun h => hXh (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])))
  set fr := (ofLK f).1
  have hFm : IsK₀LogForm (ιR n) (Frac.toRF (ofLK f)) := k0log_toRF T' η₀ (ofLK f) hf
  have hfr : Frac.toRF (ofLK f) = φk (pm φ fr.num) / φk (pm φ fr.den) := by
    rw [Frac.toRF, RatFn.toRatFunc_def, pm_id_eqK, pm_id_eqK]
  have hDh : (φk (pm φ F.h))′ =
      φk (pm φ (Poly.polyDM (CPolynomial.C η₀ * CPolynomial.X) F.h)) := by
    show (monomialDerivation (φk (C η₀ * X))) _ = _
    rw [pm_polyDM φ hD, monomialDerivation_algebraMap_eq_implicitDeriv]
    simp [φ]
  have hdn0 : φk (pm φ F.dn) ≠ 0 := RatFunc.algebraMap_ne_zero (fun h0 => hXD (h0 ▸ dvd_zero X))
  have hh0' : φk (pm φ F.h) ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  refine ⟨ha0, hh0, hFm, ?_⟩
  rw [hfr, hden, hDh]
  have hX : φk X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  simp only [hbF, haF, pm_sub, pm_mul, pm_pow, pm_X, map_sub, map_mul, map_pow]
  field_simp

set_option maxHeartbeats 2000000 in
/-- **`expBDK`'s entry ratio in the model**: `B/A = f − Dh/h + nS·Db₀`, of `K₀`-log form for every
integer `nS`, and `A ≠ 0`. -/
theorem expBDK_ratio_k0log {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1))
    (F : ExpNDK K₀ n m) (hF : expNDK T' b0 f g = some F)
    (hf : letI : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩
      IsK₀LogForm (LvlK.cst (n + 1)) f) (nS : ℤ) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    letI : Differential (RatFunc (LvlK K₀ n)) := ⟨monomialDerivation (φk (C (T'.D b0) * X))⟩
    pm (RingHom.id _) (expBDK T' b0 F nS).A ≠ 0 ∧
      IsK₀LogForm (ιR n) (φk (pm (RingHom.id _) (expBDK T' b0 F nS).B) /
        φk (pm (RingHom.id _) (expBDK T' b0 F nS).A)) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  obtain ⟨ha0, hh0, hFm, hba⟩ := expNDK_ratio T' b0 f g F hF hf
  set η₀ := T'.D b0
  set φ := RingHom.id (LvlK K₀ n)
  letI dR : Differential (RatFunc (LvlK K₀ n)) := ⟨monomialDerivation (φk (C η₀ * X))⟩
  obtain ⟨hA, hB, -, -, -⟩ := expBDK_fields T' b0 F nS
  set E := expBDK T' b0 F nS
  set N : ℕ := (max 0 (-(F.nb.getD 0))).toNat
  have hX : φk X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have ha : pm φ F.a ≠ 0 := fun h0 => ha0 (by rw [h0, eval_zero])
  have hA0 : pm φ E.A ≠ 0 := by
    rw [hA, pm_mul, pm_pow, pm_X]; exact mul_ne_zero ha (pow_ne_zero _ X_ne_zero)
  have hmx : φk (pm φ (mulXz F.bnum ((N : ℤ) - F.kf))) * φk (X ^ (-((N : ℤ) - F.kf)).toNat) =
      φk (pm φ F.bnum) * φk (X ^ ((N : ℤ) - F.kf).toNat) := by
    refine pm_mulXzK φ (fun he hp => ?_)
    have : F.nb.getD 0 = (ordX F.bnum : ℤ) - F.kf := by
      unfold ExpNDK.nb ordNum; simp [hp]
    omega
  have hratio : φk (pm φ E.B) / φk (pm φ E.A) =
      φk (pm φ F.bnum) / φk (X ^ F.kf) / φk (pm φ F.a) +
        ((nS : ℤ) : RatFunc (LvlK K₀ n)) * algebraMap (LvlK K₀ n) (RatFunc (LvlK K₀ n)) η₀ := by
    have ha' : φk (pm φ F.a) ≠ 0 := RatFunc.algebraMap_ne_zero ha
    have hm : φk (pm φ (mulXz F.bnum ((N : ℤ) - F.kf))) * φk X ^ F.kf =
        φk (pm φ F.bnum) * φk X ^ N := by
      have e1 : (-((N : ℤ) - F.kf)).toNat + N = ((N : ℤ) - F.kf).toNat + F.kf := by omega
      have := congrArg (· * φk X ^ N) hmx
      simp only [map_pow, mul_assoc, ← pow_add] at this
      rw [e1, pow_add, pow_add, ← mul_assoc, ← mul_assoc] at this
      rw [mul_right_comm _ (φk X ^ _), mul_right_comm (φk (pm φ F.bnum))] at this
      exact mul_right_cancel₀ (pow_ne_zero _ hX) this
    rw [hB, hA]
    simp only [pm_add, pm_mul, pm_pow, pm_X, pm_C, map_add, map_mul, map_pow, map_intCast]
    field_simp
    have hc : φk (C (φ (T'.D b0))) = algebraMap (LvlK K₀ n) (RatFunc (LvlK K₀ n)) η₀ := by
      rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]; rfl
    rw [add_mul, hm, hc]
    ring
  have hQ : IsK₀LogForm (ιR n) (φk (pm φ E.B) / φk (pm φ E.A)) := by
    have hl : IsK₀LogForm (ιR n) ((φk (pm φ F.h))′ / φk (pm φ F.h)) := by
      simpa using IsK₀LogForm.logDeriv_int (ι := ιR n) 1 (RatFunc.algebraMap_ne_zero hh0)
    rw [hratio, hba]
    refine (hFm.sub hl).add ?_
    have hc : (algebraMap (LvlK K₀ n) (RatFunc (LvlK K₀ n)) b0)′ =
        algebraMap (LvlK K₀ n) (RatFunc (LvlK K₀ n)) η₀ :=
      monomialDerivation_algebraMap _ b0
    have := (IsK₀LogForm.deriv (ι := ιR n) (algebraMap (LvlK K₀ n) (RatFunc (LvlK K₀ n)) b0)).zsmul nS
    rw [hc] at this
    exact this
  exact ⟨hA0, hQ⟩

set_option maxHeartbeats 2000000 in
/-- **K1-L5 over `K₀`. pDegreeBound** (`bdStageK`, p.229): `ExpBDK.alphaDB` from `f` and any
integer `nS`: `−lc B/lc A`, the value at `∞` of `B/A` (`lc_ratio_k0log`). -/
theorem alphaDBK_k0log (hreg : IsRegularTowerK (T'.snoc (.exp b0))) {m : ℕ}
    (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) (F : ExpNDK K₀ n m)
    (hF : expNDK T' b0 f g = some F)
    (hf : letI : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩
      IsK₀LogForm (LvlK.cst (n + 1)) f)
    (nS : ℤ) (α : LvlK K₀ n) (hα : (expBDK T' b0 F nS).alphaDB = some α) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    IsK₀LogForm (LvlK.cst n) α := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hη := not_radical_of_regular_expK T' b0 hreg
  set η₀ := T'.D b0
  set φ := RingHom.id (LvlK K₀ n)
  letI dR : Differential (RatFunc (LvlK K₀ n)) := ⟨monomialDerivation (φk (C η₀ * X))⟩
  obtain ⟨hA0, hQ⟩ := expBDK_ratio_k0log T' b0 f g F hF hf nS
  set E := expBDK T' b0 F nS
  unfold ExpBDK.alphaDB at hα
  split_ifs at hα with hask
  cases hα
  obtain ⟨hB0, hdeg⟩ := hask
  have hd : (pm φ E.B).natDegree = (pm φ E.A).natDegree := by
    rw [natDegree_pm, natDegree_pm]
    unfold degZ at hdeg; rw [if_neg hB0] at hdeg; omega
  have := (lc_ratio_k0log (LvlK.cst n) (hιK T') η₀ hη (IsK₀LogForm.deriv b0) (pm φ E.B) (pm φ E.A)
    hA0 hd hQ).neg
  rw [leadingCoeff_pm, leadingCoeff_pm] at this
  simpa [φ, neg_div] using this

set_option maxHeartbeats 2000000 in
/-- **K1-L6 over `K₀`. logDeriv** (`logDeriv3K` at an exp level): `ldAlpha0K`. -/
theorem ldAlpha0K_k0log (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (α : LvlK K₀ (n + 1))
    (hα : letI : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩
      IsK₀LogForm (LvlK.cst (n + 1)) α)
    (α₀ : LvlK K₀ n) (h : ldAlpha0K T' b0 α = some α₀) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    IsK₀LogForm (LvlK.cst n) α₀ := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hη := not_radical_of_regular_expK T' b0 hreg
  set η₀ := T'.D b0
  set tp : Poly (LvlK K₀ n) := CPolynomial.C η₀ * CPolynomial.X
  unfold ldAlpha0K stripLK at h
  split at h
  · rename_i z₁ r hs
    split_ifs at h with hr
    cases h
    obtain ⟨hz, hrz⟩ := OracleSpec.stripG_some tp (α := ofLK α) hs
    have hq : @IsK₀LogForm K₀ _ (Frac (LvlK K₀ n)) _ ⟨Frac.derivation tp⟩ (LvlK.cst (n + 1))
        (ofP r) := by
      letI dF : Differential (Frac (LvlK K₀ n)) := ⟨Frac.derivation tp⟩
      let ιF : K₀ →+* Frac (LvlK K₀ n) := LvlK.cst (n + 1)
      have hα' : IsK₀LogForm ιF (ofLK α) := hα
      have hl : IsK₀LogForm ιF (z₁′ / z₁) := by
        simpa using IsK₀LogForm.logDeriv_int (ι := ιF) 1 hz
      rw [← hrz]; exact hα'.sub hl
    letI dR : Differential (RatFunc (LvlK K₀ n)) := ⟨monomialDerivation (φk (C η₀ * X))⟩
    have hm : IsK₀LogForm (ιR n) (Frac.toRF (ofP r)) := k0log_toRF T' η₀ _ hq
    have hrC : CPolynomial.toPoly r = C (r.coeff 0) := by
      have hd : (CPolynomial.toPoly r).natDegree = 0 := by
        rw [← CPolynomial.natDegree_toPoly]; exact not_not.mp hr
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, CPolynomial.coeff_toPoly]
    rw [toRF_ofP, hrC] at hm
    obtain ⟨h0, hv⟩ := ev0_const (r.coeff 0)
    have := ev0_k0log (LvlK.cst n) (hιK T') η₀ hη (IsK₀LogForm.deriv b0) _ hm h0
    rwa [hv] at this
  · cases h

set_option maxHeartbeats 2000000 in
/-- **K1-L4 over `K₀`. pSpecialDenom** (`sdStageK`, p.221): `ExpNDK.alphaSD` from `f`. -/
theorem alphaSDK_k0log (hreg : IsRegularTowerK (T'.snoc (.exp b0))) {m : ℕ}
    (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) (F : ExpNDK K₀ n m)
    (hF : expNDK T' b0 f g = some F)
    (hf : letI : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩
      IsK₀LogForm (LvlK.cst (n + 1)) f)
    (α : LvlK K₀ n) (hα : F.alphaSD = some α) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    IsK₀LogForm (LvlK.cst n) α := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  obtain ⟨ha0, hh0, hFm, hba⟩ := expNDK_ratio T' b0 f g F hF hf
  have hη := not_radical_of_regular_expK T' b0 hreg
  set φ := RingHom.id (LvlK K₀ n)
  unfold ExpNDK.alphaSD at hα
  split_ifs at hα with hnb
  cases hα
  have hbnum : F.bnum ≠ 0 := by
    intro h0; unfold ExpNDK.nb ordNum at hnb; simp [h0] at hnb
  have hkf : ordX F.bnum = F.kf := by
    unfold ExpNDK.nb ordNum at hnb; simp only [hbnum, ↓reduceIte, Option.some.injEq] at hnb
    omega
  obtain ⟨hsplit, -⟩ := pm_split_X φ F.bnum hbnum
  rw [hkf] at hsplit
  set Q := pm φ (CPolynomial.divR F.bnum (CPolynomial.X ^ F.kf))
  have hXk : φk (X ^ F.kf) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  set b : RatFunc (LvlK K₀ n) := φk (pm φ F.bnum) / φk (X ^ F.kf)
  have hbQ : b = φk Q := by
    simp only [b]; rw [hsplit, map_mul, mul_div_cancel_left₀ _ hXk]
  have hcoef : Q.coeff 0 = F.bnum.coeff F.kf := by
    rw [show F.bnum.coeff F.kf = φ (F.bnum.coeff F.kf) from rfl, ← coeff_pm φ, hsplit,
      coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have hb0 : 0 ≤ ordT b := by
    rw [hbQ, ordT, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
      rootMultiplicity_eq_zero (by simp : ¬ IsRoot (1 : (LvlK K₀ n)[X]) 0)]
    omega
  have key := alphaSD_k0log_model (LvlK.cst n) (hιK T') (T'.D b0) hη (IsK₀LogForm.deriv b0)
    (pm φ F.a) (pm φ F.h) ha0 hh0 b _ hFm hb0 hba
  convert key using 1
  unfold alphaSD
  rw [hbQ, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, eval_one, div_one,
    ← coeff_zero_eq_eval_zero, hcoef, ← coeff_zero_eq_eval_zero, coeff_pm]
  simp only [φ, RingHom.id_apply, neg_div]

end L4

end Risch.S2b.K1
