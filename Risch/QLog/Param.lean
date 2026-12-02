import Risch.QLog.Run
import Risch.P11b.Spec.ExpFrontExec

/-!
# K4: the ℚ-log form of P11b's parametric questions (ADR 0007, K1-L4–L7)

The `α`s P11b's parametric front end asks about (`ExpND.alphaSD`, `ExpBD.alphaDB`, `ldAlpha0`,
`ppR1`) have ℚ-log form when `f` does. Each is reduced to K3's model cores (`ev0_qlog`,
`lc_ratio_qlog`) in `Risch.QLog.Exp`.
-/

namespace Risch.QLog
open Polynomial Risch.Exp Risch.Run Risch.P11b
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

section Model
variable {k : Type*} [Field k] [CharZero k] [Differential k]
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "φk" => algebraMap k[X] (RatFunc k)

/-- **The special-denominator core over `K₀`, in the model.** `−b(0)/a(0)` has `K₀`-log form when
`b` is regular at `t = 0`, `a(0) ≠ 0` and `b/a = F − Dh/h` with `F` of `K₀`-log form (`ι`'s image
constant). -/
theorem alphaSD_k0log_model {K₀ : Type*} [Field K₀] (ι : K₀ →+* k) (hι : ∀ c, (ι c)′ = 0)
    (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hη₀ : IsK₀LogForm ι η₀)
    (a h : k[X]) (ha : a.eval 0 ≠ 0) (hh : h ≠ 0) (b F : RatFunc k)
    (hF : letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩;
      IsK₀LogForm ((algebraMap k (RatFunc k)).comp ι) F)
    (hb0 : 0 ≤ ordT b) (hba : b / φk a = F - (Δ (C η₀ * X)) (φk h) / φk h) :
    IsK₀LogForm ι (alphaSD a b) := by
  letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩
  obtain ⟨hi1, hi2⟩ := ev0_div (1 : k[X]) a ha
  have hir : 0 ≤ ordT (φk 1 / φk a) := (reg_iff _).2 hi1
  obtain ⟨hm1, hm2⟩ := ev0_mul _ _ hb0 hir
  have hq : IsK₀LogForm ι (ev0 (b * (φk 1 / φk a))) := by
    apply ev0_k0log ι hι η₀ hη hη₀ _ _ hm1
    rw [map_one, mul_one_div, hba]
    exact hF.sub_logDeriv (RatFunc.algebraMap_ne_zero hh)
  rw [hm2, hi2] at hq
  have := hq.neg
  convert this using 1
  unfold alphaSD ev0
  simp only [Polynomial.eval_one]
  ring

/-- **The special-denominator core, in the model.** `−b(0)/a(0)` has ℚ-log form when `b` is regular
at `t = 0`, `a(0) ≠ 0` and `b/a = F − Dh/h` with `F` of ℚ-log form. -/
theorem alphaSD_qlog_model (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hη₀ : IsQLogForm η₀)
    (a h : k[X]) (ha : a.eval 0 ≠ 0) (hh : h ≠ 0) (b F : RatFunc k)
    (hF : letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩; IsQLogForm F)
    (hb0 : 0 ≤ ordT b) (hba : b / φk a = F - (Δ (C η₀ * X)) (φk h) / φk h) :
    IsQLogForm (alphaSD a b) := by
  letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩
  refine (isK₀LogForm_ofQ _).1 (alphaSD_k0log_model (algebraMap ℚ k) (fun c => deriv_ratCast c)
    η₀ hη ((isK₀LogForm_ofQ η₀).2 hη₀) a h ha hh b F ?_ hb0 hba)
  exact (isK₀LogForm_ofQ' _ F).2 hF

end Model

section L4
variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)
local notation "φk" => algebraMap (Lvl n)[X] (RatFunc (Lvl n))

theorem pm_id_eq (p : Poly (Lvl n)) : pm (RingHom.id (Lvl n)) p = CPolynomial.toPoly p := by
  simp [pm]

set_option maxHeartbeats 2000000 in
/-- **`expND` in the model** (`φ = id`): `a(0) ≠ 0`, `h ≠ 0`, and `b/a = f − Dh/h` for
`b = bnum/tᵏ`, with `f` of ℚ-log form in `k(t)` when it is in `Lvl (n+1)`. -/
theorem expND_ratio {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m)
    (hF : expND T' b0 f g = some F)
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    letI : Differential (RatFunc (Lvl n)) := ⟨monomialDerivation (φk (C (T'.D b0) * X))⟩
    (pm (RingHom.id _) F.a).eval 0 ≠ 0 ∧ pm (RingHom.id _) F.h ≠ 0 ∧
      IsQLogForm (Frac.toRF (ofL f)) ∧
      φk (pm (RingHom.id _) F.bnum) / φk (X ^ F.kf) / φk (pm (RingHom.id _) F.a) =
        Frac.toRF (ofL f) - (φk (pm (RingHom.id _) F.h))′ / φk (pm (RingHom.id _) F.h) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨-, -, -, -, haF, hbF, -⟩ := expND_eq_some T' b0 f g F hF
  set η₀ := T'.D b0
  set φ := RingHom.id (Lvl n)
  have hD : ∀ x : Lvl n, φ x′ = (φ x)′ := fun _ => rfl
  letI dR : Differential (RatFunc (Lvl n)) := ⟨monomialDerivation (φk (C η₀ * X))⟩
  obtain ⟨-, hXD, hh0, hXh, hden⟩ := expND_facts T' b0 φ f g F hF
  have ha0 : (pm φ F.a).eval 0 ≠ 0 := by
    rw [haF, pm_mul, eval_mul]
    exact mul_ne_zero (fun h => hXD (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])))
      (fun h => hXh (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])))
  set fr := (ofL f).1
  have hf' : @IsQLogForm (Frac (Lvl n)) _ ⟨Frac.derivation (CPolynomial.C η₀ * CPolynomial.X)⟩
      (ofL f) := hf
  have hFm : IsQLogForm (Frac.toRF (ofL f)) :=
    @IsQLogForm.map (Frac (Lvl n)) _ ⟨Frac.derivation _⟩ _ _ _ Frac.toRFHom
      (fun y => toRF_derivX η₀ y) _ hf'
  have hfr : Frac.toRF (ofL f) = φk (pm φ fr.num) / φk (pm φ fr.den) := by
    rw [Frac.toRF, RatFn.toRatFunc_def, pm_id_eq, pm_id_eq]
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
/-- **K1-L4. pSpecialDenom** (P11b `sdStage`, p.221): `ExpND.alphaSD` from `f` through `expND`. -/
theorem alphaSD_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) {m : ℕ} (f : Lvl (n + 1))
    (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (α : Lvl n) (hα : F.alphaSD = some α) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨ha0, hh0, hFm, hba⟩ := expND_ratio T' b0 f g F hF hf
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  set φ := RingHom.id (Lvl n)
  unfold ExpND.alphaSD at hα
  split_ifs at hα with hnb
  cases hα
  have hbnum : F.bnum ≠ 0 := by
    intro h0; unfold ExpND.nb ordNum at hnb; simp [h0] at hnb
  have hkf : ordX F.bnum = F.kf := by
    unfold ExpND.nb ordNum at hnb; simp only [hbnum, ↓reduceIte, Option.some.injEq] at hnb
    omega
  obtain ⟨hsplit, -⟩ := pm_split_X φ F.bnum hbnum
  rw [hkf] at hsplit
  set Q := pm φ (CPolynomial.divR F.bnum (CPolynomial.X ^ F.kf))
  have hXk : φk (X ^ F.kf) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  set b : RatFunc (Lvl n) := φk (pm φ F.bnum) / φk (X ^ F.kf)
  have hbQ : b = φk Q := by
    simp only [b]; rw [hsplit, map_mul, mul_div_cancel_left₀ _ hXk]
  have hcoef : Q.coeff 0 = F.bnum.coeff F.kf := by
    rw [show F.bnum.coeff F.kf = φ (F.bnum.coeff F.kf) from rfl, ← coeff_pm φ, hsplit,
      coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have hb0 : 0 ≤ ordT b := by
    rw [hbQ, ordT, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
      rootMultiplicity_eq_zero (by simp : ¬ IsRoot (1 : (Lvl n)[X]) 0)]
    omega
  have key := alphaSD_qlog_model (T'.D b0) hη (IsQLogForm.deriv b0) (pm φ F.a) (pm φ F.h) ha0 hh0
    b _ hFm hb0 hba
  convert key using 1
  unfold alphaSD
  rw [hbQ, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, eval_one, div_one,
    ← coeff_zero_eq_eval_zero, hcoef, ← coeff_zero_eq_eval_zero, coeff_pm]
  simp only [φ, RingHom.id_apply, neg_div]

set_option maxHeartbeats 2000000 in
/-- **`expBD`'s entry ratio in the model** (`φ = id`): `B/A = b/a + nS·η₀ = f − Dh/h + nS·Db₀`, of
ℚ-log form for every integer `nS`, and `A ≠ 0`. Used by K1-L5 and by the core's rounds (S4–S6). -/
theorem expBD_ratio_qlog {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m)
    (hF : expND T' b0 f g = some F)
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f) (nS : ℤ) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    letI : Differential (RatFunc (Lvl n)) := ⟨monomialDerivation (φk (C (T'.D b0) * X))⟩
    pm (RingHom.id _) (expBD T' b0 F nS).A ≠ 0 ∧
      IsQLogForm (φk (pm (RingHom.id _) (expBD T' b0 F nS).B) /
        φk (pm (RingHom.id _) (expBD T' b0 F nS).A)) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨ha0, hh0, hFm, hba⟩ := expND_ratio T' b0 f g F hF hf
  set η₀ := T'.D b0
  set φ := RingHom.id (Lvl n)
  letI dR : Differential (RatFunc (Lvl n)) := ⟨monomialDerivation (φk (C η₀ * X))⟩
  obtain ⟨hA, hB, -, -, -⟩ := expBD_fields T' b0 F nS
  set E := expBD T' b0 F nS
  set N : ℕ := (max 0 (-(F.nb.getD 0))).toNat
  have hX : φk X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have ha : pm φ F.a ≠ 0 := fun h0 => ha0 (by rw [h0, eval_zero])
  have hA0 : pm φ E.A ≠ 0 := by
    rw [hA, pm_mul, pm_pow, pm_X]; exact mul_ne_zero ha (pow_ne_zero _ X_ne_zero)
  -- `mulXz` in the model
  have hmx : φk (pm φ (mulXz F.bnum ((N : ℤ) - F.kf))) * φk (X ^ (-((N : ℤ) - F.kf)).toNat) =
      φk (pm φ F.bnum) * φk (X ^ ((N : ℤ) - F.kf).toNat) := by
    refine pm_mulXz φ (fun he hp => ?_)
    have : F.nb.getD 0 = (ordX F.bnum : ℤ) - F.kf := by
      unfold ExpND.nb ordNum; simp [hp]
    omega
  -- `B/A = b/a + nS·η₀`
  have hratio : φk (pm φ E.B) / φk (pm φ E.A) =
      φk (pm φ F.bnum) / φk (X ^ F.kf) / φk (pm φ F.a) +
        ((nS : ℚ) : RatFunc (Lvl n)) * algebraMap (Lvl n) (RatFunc (Lvl n)) η₀ := by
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
    simp only [pm_add, pm_mul, pm_pow, pm_X, pm_C, map_add, map_mul, map_pow,
      Rat.cast_intCast, map_intCast]
    field_simp
    have hc : φk (C (φ (T'.D b0))) = algebraMap (Lvl n) (RatFunc (Lvl n)) η₀ := by
      rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]; rfl
    rw [add_mul, hm, hc]
    ring
  have hQ : IsQLogForm (φk (pm φ E.B) / φk (pm φ E.A)) := by
    rw [hratio, hba]
    refine (hFm.sub_logDeriv (RatFunc.algebraMap_ne_zero hh0)).add ?_
    have hc : (algebraMap (Lvl n) (RatFunc (Lvl n)) b0)′ = algebraMap (Lvl n) (RatFunc (Lvl n)) η₀ :=
      monomialDerivation_algebraMap _ b0
    have := (IsQLogForm.deriv (algebraMap (Lvl n) (RatFunc (Lvl n)) b0)).qsmul (nS : ℚ)
    rw [hc] at this
    exact this
  exact ⟨hA0, hQ⟩

set_option maxHeartbeats 2000000 in
/-- **K1-L5. pDegreeBound** (P11b `bdStage`, p.229): `ExpBD.alphaDB` from `f` and the special
denominator's bound `nS` (any integer; P11b passes `n0` or a checked `yes`). In the model
`B/A = b/a + nS·η₀ = f − Dh/h + nS·Db₀`, of ℚ-log form, and `α = −lc B/lc A` is its value at `∞`
(`lc_ratio_qlog`); any integer `nS` would do. -/
theorem alphaDB_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) {m : ℕ}
    (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (nS : ℤ) (α : Lvl n) (hα : (expBD T' b0 F nS).alphaDB = some α) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨ha0, hh0, hFm, hba⟩ := expND_ratio T' b0 f g F hF hf
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  set η₀ := T'.D b0
  set φ := RingHom.id (Lvl n)
  letI dR : Differential (RatFunc (Lvl n)) := ⟨monomialDerivation (φk (C η₀ * X))⟩
  obtain ⟨hA0, hQ⟩ := expBD_ratio_qlog T' b0 f g F hF hf nS
  set E := expBD T' b0 F nS
  unfold ExpBD.alphaDB at hα
  split_ifs at hα with hask
  cases hα
  obtain ⟨hB0, hdeg⟩ := hask
  have hd : (pm φ E.B).natDegree = (pm φ E.A).natDegree := by
    rw [natDegree_pm, natDegree_pm]
    unfold degZ at hdeg; rw [if_neg hB0] at hdeg; omega
  have := (lc_ratio_qlog η₀ hη (IsQLogForm.deriv b0) (pm φ E.B) (pm φ E.A) hA0 hd hQ).neg
  rw [leadingCoeff_pm, leadingCoeff_pm] at this
  simpa [φ, neg_div] using this

set_option maxHeartbeats 2000000 in
/-- **K1-L6. logDeriv** (P11b `logDeriv3` at an exp level, S8c): `ldAlpha0`. `stripL` gives
`α − Dz₁/z₁ = r` with `r = r₀` constant, so `r₀` has ℚ-log form in `K(t)`; it is its own value at
`t = 0`, which has ℚ-log form in `K` (`ev0_qlog`). -/
theorem ldAlpha0_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) (α : Lvl (n + 1))
    (hα : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm α)
    (α₀ : Lvl n) (h : ldAlpha0 T' b0 α = some α₀) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α₀ := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  set η₀ := T'.D b0
  set tp : Poly (Lvl n) := CPolynomial.C η₀ * CPolynomial.X
  unfold ldAlpha0 at h
  split at h
  · rename_i z₁ r hs
    split_ifs at h with hr
    cases h
    obtain ⟨hz, hrz⟩ := OracleSpec.stripG_some tp (α := ofL α) hs
    have hα' : @IsQLogForm (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ (ofL α) := hα
    have hq : @IsQLogForm (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ (ofP r) := by
      rw [← hrz]; exact @IsQLogForm.sub_logDeriv (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ _ _ _ hα' hz
    letI dR : Differential (RatFunc (Lvl n)) := ⟨monomialDerivation (φk (C η₀ * X))⟩
    have hm : IsQLogForm (Frac.toRF (ofP r)) :=
      @IsQLogForm.map (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ _ _ _ Frac.toRFHom
        (fun y => toRF_derivX η₀ y) _ hq
    have hrC : CPolynomial.toPoly r = C (r.coeff 0) := by
      have hd : (CPolynomial.toPoly r).natDegree = 0 := by
        rw [← CPolynomial.natDegree_toPoly]; exact not_not.mp hr
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, CPolynomial.coeff_toPoly]
    rw [toRF_ofP, hrC] at hm
    obtain ⟨h0, hv⟩ := ev0_const (r.coeff 0)
    have := ev0_qlog η₀ hη (IsQLogForm.deriv b0) _ hm h0
    rwa [hv] at this
  · cases h

end L4

/-! ## K1-L7: the value at `t = ∞` at a primitive level (`Dt = η₀ ∈ k`), through `σ : t ↦ 1/t` -/

section Prim
open Polynomial Risch.Exp
variable {k : Type} [Field k] [CharZero k] [Differential k]

local notation "ι" => algebraMap k[X] (RatFunc k)

/-- `σ(p) = reflect N p · t^{−N}` for `deg p ≤ N`. -/
theorem sig_reflect (p : k[X]) (N : ℕ) (hp : p.natDegree ≤ N) :
    sig (ι p) = ι (p.reflect N) * (RatFunc.X : RatFunc k)⁻¹ ^ N := by
  have hX : ((RatFunc.X : RatFunc k)⁻¹) ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  letI := invertibleOfNonzero hX
  have h := Polynomial.eval₂_reflect_mul_pow (algebraMap k (RatFunc k))
    ((RatFunc.X : RatFunc k)⁻¹) N p hp
  rw [invOf_eq_inv, inv_inv, ← aeval_def, aeval_X_ι, ← aeval_def] at h
  rw [h, ← aeval_X_ι, ← Polynomial.aeval_algHom_apply, sig_X]

/-- **The value at `∞`** of `P/Q` with `deg P ≤ deg Q`: `σ(P/Q)` is regular at `0`, with value
`P_{deg Q}/lc Q`. -/
theorem vinf_div (P Q : k[X]) (hQ : Q ≠ 0) (hP : P.natDegree ≤ Q.natDegree) :
    0 ≤ ordT (sig (ι P / ι Q)) ∧ ev0 (sig (ι P / ι Q)) = P.coeff Q.natDegree / Q.leadingCoeff := by
  have hX : ((RatFunc.X : RatFunc k)⁻¹) ^ Q.natDegree ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
  rw [map_div₀, sig_reflect P _ hP, sig_reflect Q _ le_rfl, mul_div_mul_right _ _ hX]
  have hq0 : (Q.reflect Q.natDegree).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hQ
  obtain ⟨h1, h2⟩ := ev0_div _ _ hq0
  refine ⟨(reg_iff _).2 h1, ?_⟩
  rw [h2, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_reflect, coeff_reflect,
    revAt_le (Nat.zero_le _), Nat.sub_zero]
  rfl

/-- A polynomial regular at `∞` is a constant. -/
theorem natDegree_eq_zero_of_vinf (P : k[X]) (h : 0 ≤ ordT (sig (ι P))) : P.natDegree = 0 := by
  by_contra hd
  have hP : P ≠ 0 := fun h0 => hd (by rw [h0, natDegree_zero])
  have hXN : 0 ≤ ordT (ι (X ^ P.natDegree)) := by
    have := (ev0_div (X ^ P.natDegree) (1 : k[X]) (by rw [eval_one]; exact one_ne_zero)).1
    rw [map_one, div_one] at this; exact (reg_iff _).2 this
  have e : sig (ι P) * ι (X ^ P.natDegree) = ι (P.reflect P.natDegree) := by
    rw [sig_reflect P _ le_rfl, map_pow, RatFunc.algebraMap_X, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ RatFunc.X_ne_zero, one_pow, mul_one]
  obtain ⟨-, hm⟩ := ev0_mul _ _ h hXN
  rw [e] at hm
  have hv : ∀ r : k[X], ev0 (ι r) = r.eval 0 := by
    intro r; have := (ev0_div r (1 : k[X]) (by rw [eval_one]; exact one_ne_zero)).2; rwa [map_one, div_one, eval_one, div_one] at this
  rw [hv, hv, eval_pow, eval_X, zero_pow hd, mul_zero, ← coeff_zero_eq_eval_zero, coeff_reflect,
    revAt_le (Nat.zero_le _), Nat.sub_zero] at hm
  exact leadingCoeff_ne_zero.mpr hP hm

section Deriv
variable (η₀ : k)
local notation "Δp" => monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀))
local notation "𝒟" => Differential.implicitDeriv (C η₀)

theorem coeff_pd (p : k[X]) (n : ℕ) :
    (𝒟 p).coeff n = (p.coeff n)′ + η₀ * (p.coeff (n + 1) * (n + 1)) := by
  simp [Differential.implicitDeriv, coeff_derivative, coeff_C_mul]

theorem natDegree_pd_le (p : k[X]) : (𝒟 p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_pd, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN),
    coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

theorem coeff_pd_top (p : k[X]) : (𝒟 p).coeff p.natDegree = p.leadingCoeff′ := by
  rw [coeff_pd, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, mul_zero, add_zero]
  rfl

theorem Δp_ι (p : k[X]) : Δp (ι p) = ι (𝒟 p) :=
  monomialDerivation_algebraMap_eq_implicitDeriv (C η₀) p

theorem k0log_ld {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) {a : k} (ha : a ≠ 0) :
    IsK₀LogForm ιK (a′ / a) := by
  simpa using (IsK₀LogForm.logDeriv (1 : K₀) ha : IsK₀LogForm ιK (ιK 1 * (a′ / a)))

theorem qlog_ld {a : k} (ha : a ≠ 0) : IsQLogForm (a′ / a) :=
  (isK₀LogForm_ofQ _).1 (k0log_ld (algebraMap ℚ k) ha)

/-- **(A), polynomials.** `σ(Dp/p)` is regular at `0` with value `D(lc p)/lc p`. -/
theorem vinf_logDeriv_poly (p : k[X]) (hp : p ≠ 0) :
    0 ≤ ordT (sig (Δp (ι p) / ι p)) ∧
      ev0 (sig (Δp (ι p) / ι p)) = p.leadingCoeff′ / p.leadingCoeff := by
  rw [Δp_ι, ← coeff_pd_top]
  exact vinf_div _ _ hp (natDegree_pd_le η₀ p)

/-- **(A) over `K₀`.** For `h ≠ 0`, `σ(Dh/h)` is regular at `0` with a `K₀`-log-form value. -/
theorem vinf_logDerivK {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) (h : RatFunc k) (hh : h ≠ 0) :
    0 ≤ ordT (sig (Δp h / h)) ∧ IsK₀LogForm ιK (ev0 (sig (Δp h / h))) := by
  have hn : h.num ≠ 0 := RatFunc.num_ne_zero hh
  have hd : h.denom ≠ 0 := RatFunc.denom_ne_zero h
  have hn' : ι h.num ≠ 0 := RatFunc.algebraMap_ne_zero hn
  have hd' : ι h.denom ≠ 0 := RatFunc.algebraMap_ne_zero hd
  obtain ⟨r1, v1⟩ := vinf_logDeriv_poly η₀ _ hn
  obtain ⟨r2, v2⟩ := vinf_logDeriv_poly η₀ _ hd
  obtain ⟨r3, v3⟩ := ev0_qsmul (-1) _ r2
  have e : sig (Δp h / h) = sig (Δp (ι h.num) / ι h.num) +
      ((-1 : ℚ) : RatFunc k) * sig (Δp (ι h.denom) / ι h.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom h]
    rw [logDeriv_div' _ hn' hd', map_sub]
    push_cast; ring
  obtain ⟨r4, v4⟩ := ev0_add _ _ r1 r3
  rw [e]
  refine ⟨r4, ?_⟩
  rw [v4, v3, v1, v2]
  have := (k0log_ld ιK (leadingCoeff_ne_zero.mpr hn)).add
    ((k0log_ld ιK (leadingCoeff_ne_zero.mpr hd)).zsmul (-1))
  simpa using this

/-- **(A).** For `h ≠ 0`, `σ(Dh/h)` is regular at `0` with a ℚ-log-form value. -/
theorem vinf_logDeriv (h : RatFunc k) (hh : h ≠ 0) :
    0 ≤ ordT (sig (Δp h / h)) ∧ IsQLogForm (ev0 (sig (Δp h / h))) := by
  obtain ⟨h1, h2⟩ := vinf_logDerivK η₀ (algebraMap ℚ k) h hh
  exact ⟨h1, (isK₀LogForm_ofQ _).1 h2⟩

/-- The value at `∞` of a polynomial of degree `≤ 0`. -/
theorem vinf_poly0 (P : k[X]) (hP : P.natDegree = 0) :
    0 ≤ ordT (sig (ι P)) ∧ ev0 (sig (ι P)) = P.coeff 0 := by
  have := vinf_div P 1 one_ne_zero (by rw [hP, natDegree_one])
  rwa [map_one, div_one, natDegree_one, leadingCoeff_one, div_one] at this

/-- **(B) over `K₀`.** If `Dc` is regular at `∞` and the constants of `k(t)` are `ι(K₀)`, the value
of `Dc` at `∞` has `K₀`-log form: `c = c₁t + c₀ + (proper)` with `c₁ ∈ ι(K₀)`, and the value is
`Dc₀ + c₁η₀`. -/
theorem vinf_derivK {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) (hι : ∀ c, (ιK c)′ = 0)
    (hη₀ : IsK₀LogForm ιK η₀)
    (hK : ∀ a : RatFunc k, Δp a = 0 → ∃ c : K₀, a = algebraMap k (RatFunc k) (ιK c))
    (c : RatFunc k) (hc : 0 ≤ ordT (sig (Δp c))) : IsK₀LogForm ιK (ev0 (sig (Δp c))) := by
  -- the constants of `k` are `ι(K₀)`
  have hk : ∀ x : k, x′ = 0 → ∃ q : K₀, x = ιK q := by
    intro x hx
    obtain ⟨q, hq⟩ := hK (algebraMap k (RatFunc k) x)
      (by rw [monomialDerivation_algebraMap, hx, map_zero])
    exact ⟨q, (algebraMap k (RatFunc k)).injective hq⟩
  -- `c = Pp + Rr/Dn`
  set Dn := c.denom
  have hDn : Dn ≠ 0 := RatFunc.denom_ne_zero c
  have hmon : Dn.Monic := RatFunc.monic_denom c
  set Pp := c.num /ₘ Dn
  set Rr := c.num %ₘ Dn
  have hDn' : ι Dn ≠ 0 := RatFunc.algebraMap_ne_zero hDn
  have hsplit : c = ι Pp + ι Rr / ι Dn := by
    have e : ι c.num = ι Rr + ι Dn * ι Pp := by
      rw [← map_mul, ← map_add, modByMonic_add_div]
    calc c = ι c.num / ι Dn := (RatFunc.num_div_denom c).symm
      _ = _ := by rw [e]; field_simp; ring
  -- the proper part's derivative vanishes at `∞`
  set M := 𝒟 Rr * Dn - Rr * 𝒟 Dn
  have hM : M.natDegree ≤ (Dn ^ 2).natDegree ∧ M.coeff (Dn ^ 2).natDegree = 0 := by
    rw [hmon.natDegree_pow]
    by_cases h1 : Dn = 1
    · have : Rr = 0 := by simp only [Rr, h1, modByMonic_one]
      simp [M, this]
    have hlt : Rr.natDegree < Dn.natDegree := natDegree_modByMonic_lt c.num hmon h1
    have hle : M.natDegree < 2 * Dn.natDegree := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt natDegree_mul_le ?_
        have := natDegree_pd_le η₀ Rr; omega
      · refine lt_of_le_of_lt natDegree_mul_le ?_
        have := natDegree_pd_le η₀ Dn; omega
    exact ⟨hle.le, coeff_eq_zero_of_natDegree_lt hle⟩
  have hprop : Δp (ι Rr / ι Dn) = ι M / ι (Dn ^ 2) := by
    rw [Derivation.leibniz_div, Δp_ι, Δp_ι]
    simp only [M, smul_eq_mul, map_sub, map_mul, map_pow]
    ring
  obtain ⟨rP, vP⟩ : 0 ≤ ordT (sig (Δp (ι Rr / ι Dn))) ∧ ev0 (sig (Δp (ι Rr / ι Dn))) = 0 := by
    rw [hprop]
    obtain ⟨r, v⟩ := vinf_div M (Dn ^ 2) (pow_ne_zero _ hDn) hM.1
    rw [hM.2, zero_div] at v
    exact ⟨r, v⟩
  -- the polynomial part's derivative is regular at `∞`, hence a constant
  have hΔc : Δp c = ι (𝒟 Pp) + Δp (ι Rr / ι Dn) := by
    conv_lhs => rw [hsplit]
    rw [map_add, Δp_ι]
  obtain ⟨rn, vn⟩ := ev0_qsmul (-1) _ rP
  have hpoly : sig (ι (𝒟 Pp)) = sig (Δp c) + ((-1 : ℚ) : RatFunc k) * sig (Δp (ι Rr / ι Dn)) := by
    rw [hΔc, map_add]; push_cast; ring
  have hr0 : 0 ≤ ordT (sig (ι (𝒟 Pp))) := by
    rw [hpoly]; exact (ev0_add _ _ hc rn).1
  have hd0 := natDegree_eq_zero_of_vinf _ hr0
  obtain ⟨-, v0⟩ := vinf_poly0 _ hd0
  have hval : ev0 (sig (Δp c)) = (𝒟 Pp).coeff 0 := by
    have e2 : sig (Δp c) = sig (ι (𝒟 Pp)) + sig (Δp (ι Rr / ι Dn)) := by rw [hΔc, map_add]
    rw [e2, (ev0_add _ _ hr0 rP).2, v0, vP, add_zero]
  rw [hval]
  -- the degree argument: `deg Pp ≤ 1`, `lc` rational
  have hz : ∀ n, 1 ≤ n → (𝒟 Pp).coeff n = 0 := fun n hn =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hdeg : Pp.natDegree ≤ 1 := by
    by_contra hd
    set d := Pp.natDegree
    have hP0 : Pp ≠ 0 := fun h0 => hd (by simp [d, h0])
    obtain ⟨q, hq⟩ := hk _ (by rw [← coeff_pd_top]; exact hz d (by omega))
    have hq0 : ιK q ≠ 0 := by rw [← hq]; exact leadingCoeff_ne_zero.mpr hP0
    have h2 := hz (d - 1) (by omega)
    rw [coeff_pd, show d - 1 + 1 = d by omega, show Pp.coeff d = Pp.leadingCoeff from rfl, hq] at h2
    have h1d : 1 ≤ d := by omega
    have ecast : ((d - 1 : ℕ) : k) + 1 = (d : k) := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1d]
    rw [ecast] at h2
    set c1 := Pp.coeff (d - 1)
    set m : K₀ := q * d
    have hm0 : ιK m ≠ 0 := by
      simp only [m, map_mul, map_natCast]
      exact mul_ne_zero hq0 (by exact_mod_cast (show d ≠ 0 by omega))
    have h2' : c1′ + ιK m * η₀ = 0 := by
      simp only [m, map_mul, map_natCast]; rw [← h2]; ring
    set w : RatFunc k := algebraMap k (RatFunc k) c1 + algebraMap k (RatFunc k) (ιK m) * RatFunc.X
    have hw : Δp w = 0 := by
      have hX : Δp RatFunc.X = algebraMap k (RatFunc k) η₀ := by
        rw [monomialDerivation_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      simp only [w, map_add, Derivation.leibniz, monomialDerivation_algebraMap, hι,
        map_zero, smul_eq_mul, hX]
      have := congrArg (algebraMap k (RatFunc k)) h2'
      simp only [map_add, map_mul, map_zero] at this
      rw [mul_zero, add_zero, this]
    obtain ⟨r, hr⟩ := hK w hw
    have hXc : (RatFunc.X : RatFunc k) = RatFunc.C ((ιK r - c1) / ιK m) := by
      have : algebraMap k (RatFunc k) (ιK m) ≠ 0 := (_root_.map_ne_zero _).mpr hm0
      rw [← RatFunc.algebraMap_eq_C, map_div₀, map_sub, ← hr]
      simp only [w]
      field_simp
      ring
    have := congrArg RatFunc.intDegree hXc
    rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
    exact one_ne_zero this
  -- `c₁ ∈ ℚ`, the value is `Dc₀ + c₁η₀`
  have h1 := hz 1 le_rfl
  rw [coeff_pd, coeff_eq_zero_of_natDegree_lt (show Pp.natDegree < 1 + 1 by omega), zero_mul,
    mul_zero, add_zero] at h1
  obtain ⟨q1, hq1⟩ := hk _ h1
  rw [coeff_pd, zero_add, hq1]
  have := (IsK₀LogForm.deriv (Pp.coeff 0)).add (hη₀.smul hι q1)
  convert this using 2
  push_cast; ring

/-- **(B).** If `Dc` is regular at `∞` and the constants of `k(t)` are `ℚ`, the value of `Dc` at
`∞` has ℚ-log form: `c = c₁t + c₀ + (proper)` with `c₁ ∈ ℚ`, and the value is `Dc₀ + c₁η₀`. -/
theorem vinf_deriv (hη₀ : IsQLogForm η₀)
    (hK : ∀ a : RatFunc k, Δp a = 0 → ∃ q : ℚ, a = q) (c : RatFunc k)
    (hc : 0 ≤ ordT (sig (Δp c))) : IsQLogForm (ev0 (sig (Δp c))) := by
  refine (isK₀LogForm_ofQ _).1 (vinf_derivK η₀ (algebraMap ℚ k) (fun c => deriv_ratCast c)
    ((isK₀LogForm_ofQ η₀).2 hη₀) (fun a ha => ?_) c hc)
  obtain ⟨q, hq⟩ := hK a ha
  exact ⟨q, by rw [hq, eq_ratCast (algebraMap ℚ k), map_ratCast]⟩

/-- **The primitive value-at-`∞` core over `K₀`.** A `K₀`-log form regular at `∞` has a
`K₀`-log-form value there, when the constants of `k(t)` are `ι(K₀)` (from (A) and (B)). -/
theorem vinf_k0log {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) (hι : ∀ c, (ιK c)′ = 0)
    (hη₀ : IsK₀LogForm ιK η₀)
    (hK : ∀ a : RatFunc k, Δp a = 0 → ∃ c : K₀, a = algebraMap k (RatFunc k) (ιK c)) (u : RatFunc k)
    (hu : letI : Differential (RatFunc k) := ⟨Δp⟩;
      IsK₀LogForm ((algebraMap k (RatFunc k)).comp ιK) u) (h0 : 0 ≤ ordT (sig u)) :
    IsK₀LogForm ιK (ev0 (sig u)) := by
  letI : Differential (RatFunc k) := ⟨Δp⟩
  obtain ⟨c, hs, h0s, rfl⟩ := hu
  set ι' := (algebraMap k (RatFunc k)).comp ιK
  have hL : ∀ l : List (K₀ × RatFunc k), (∀ p ∈ l, p.2 ≠ 0) →
      0 ≤ ordT (sig (l.map fun p => ι' p.1 * (p.2′ / p.2)).sum) ∧
      IsK₀LogForm ιK (ev0 (sig (l.map fun p => ι' p.1 * (p.2′ / p.2)).sum)) := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨by simp [ordT], ⟨0, [], by simp, ?_⟩⟩
      simp [ev0]
    | cons p l ih =>
      obtain ⟨hr, hq⟩ := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      obtain ⟨h1, h2⟩ := vinf_logDerivK η₀ ιK p.2 (hl p List.mem_cons_self)
      obtain ⟨h3, h4⟩ := ev0_cmul (ιK p.1) _ h1
      simp only [List.map_cons, List.sum_cons, map_add, map_mul]
      rw [show p.2′ = Δp p.2 from rfl,
        show ι' p.1 = algebraMap k (RatFunc k) (ιK p.1) from rfl, sig_C]
      obtain ⟨h5, h6⟩ := ev0_add _ _ h3 hr
      refine ⟨h5, ?_⟩
      rw [h6, h4]
      exact (h2.smul hι p.1).add hq
  obtain ⟨hLr, hLq⟩ := hL hs h0s
  set L := (hs.map fun p => ι' p.1 * (p.2′ / p.2)).sum
  obtain ⟨hnr, -⟩ := ev0_qsmul (-1) (sig L) hLr
  have hcD : 0 ≤ ordT (sig c′) := by
    have := (ev0_add (sig (c′ + L)) _ h0 hnr).1
    rw [map_add] at this
    simpa using this
  obtain ⟨-, hsum⟩ := ev0_add (sig c′) (sig L) hcD hLr
  rw [map_add, hsum]
  exact (vinf_derivK η₀ ιK hι hη₀ hK c hcD).add hLq

/-- **The primitive value-at-`∞` core.** A ℚ-log form regular at `∞` has a ℚ-log-form value
there, when the constants of `k(t)` are `ℚ` (from (A) and (B)). -/
theorem vinf_qlog (hη₀ : IsQLogForm η₀)
    (hK : ∀ a : RatFunc k, Δp a = 0 → ∃ q : ℚ, a = q) (u : RatFunc k)
    (hu : letI : Differential (RatFunc k) := ⟨Δp⟩; IsQLogForm u) (h0 : 0 ≤ ordT (sig u)) :
    IsQLogForm (ev0 (sig u)) := by
  letI : Differential (RatFunc k) := ⟨Δp⟩
  refine (isK₀LogForm_ofQ _).1 (vinf_k0log η₀ (algebraMap ℚ k) (fun c => deriv_ratCast c)
    ((isK₀LogForm_ofQ η₀).2 hη₀) (fun a ha => ?_) u ((isK₀LogForm_ofQ' _ u).2 hu) h0)
  obtain ⟨q, hq⟩ := hK a ha
  exact ⟨q, by rw [hq, eq_ratCast (algebraMap ℚ k), map_ratCast]⟩

end Deriv

end Prim
section L7
open Polynomial Risch.Exp
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "τ" => CPolynomial.toPoly

theorem toRF_derivC (η₀ : K) (y : Frac K) :
    Frac.toRF (Frac.derivation (CPolynomial.C η₀) y) =
      monomialDerivation (ι (C η₀)) (Frac.toRF y) := by
  rw [Frac.toRF_derivation, monomialDerivation_apply, Frac.tpRF, CPolynomial.C_toPoly]

set_option maxHeartbeats 2000000 in
/-- **K1-L7 over `K₀`. `paramPrimX0`'s `r₁`** (generic in the coefficient map `ιK`; `ppR1_qlog` is its
instance at `algebraMap ℚ K`) (the argument `logDeriv3` receives from a log level, p.227):
`ppR1` has ℚ-log form when `f` does, over `K(t)` with `Dt = η₀` primitive (`η₀` of ℚ-log form)
and no new constants. In the model `B/A = f − Dh/h`, of ℚ-log form and regular at `∞`
(`deg B = deg A`), and `−r₁ = lc B/lc A` is its value there (`vinf_qlog`). -/
theorem ppR1_k0log {K₀ : Type*} [Field K₀] (ιK : K₀ →+* K) (hι : ∀ c, (ιK c)′ = 0)
    (η₀ : K) (hη : IsK₀LogForm ιK η₀) {m : ℕ} (f : Frac K) (g : Fin m → Frac K)
    (hreg : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      ∀ a : Frac K, a′ = 0 → ∃ c : K₀, a = Frac.C (ιK c))
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩;
      IsK₀LogForm (Frac.C.comp ιK) f)
    (hb : ppB η₀ f g ≠ 0 ∧ (ppB η₀ f g).natDegree = (ppA f g).natDegree) :
    IsK₀LogForm ιK (ppR1 η₀ f g) := by
  letI dF : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  set Δp := monomialDerivation (ι (C η₀))
  letI dR : Differential (RatFunc K) := ⟨Δp⟩
  -- the model's constants are `ι(K₀)`
  have hK : ∀ a : RatFunc K, Δp a = 0 → ∃ c : K₀, a = algebraMap K (RatFunc K) (ιK c) := by
    intro a ha
    obtain ⟨b, rfl⟩ := Frac.toRFEquiv.surjective a
    rw [Frac.toRFEquiv_apply, ← toRF_derivC] at ha
    have hb0 : b′ = 0 := by
      apply Frac.toRFEquiv.injective
      rw [Frac.toRFEquiv_apply, map_zero]; exact ha
    obtain ⟨q, rfl⟩ := hreg b hb0
    exact ⟨q, by rw [Frac.toRFEquiv_apply, Frac.toRF_C, RatFunc.algebraMap_eq_C]⟩
  -- `f` in the model
  have hcomp : Frac.toRFHom.comp (Frac.C.comp ιK) = (algebraMap K (RatFunc K)).comp ιK :=
    RingHom.ext fun c => by
      simp only [RingHom.comp_apply, Frac.toRFHom_apply, Frac.toRF_C, RatFunc.algebraMap_eq_C]
  have hFm : IsK₀LogForm ((algebraMap K (RatFunc K)).comp ιK) (Frac.toRF f) := by
    have := IsK₀LogForm.map Frac.toRFHom (fun y => toRF_derivC η₀ y) hf
    rw [hcomp] at this
    exact this
  -- `h ≠ 0`, `A ≠ 0`
  have hBd : ppB η₀ f g = ppH f g * f.1.num - f.1.den * Poly.polyDM (CPolynomial.C η₀) (ppH f g) :=
    rfl
  have hAd : ppA f g = f.1.den * ppH f g := rfl
  have hpd : ∀ p : Poly K, ι (τ (Poly.polyDM (CPolynomial.C η₀) p)) = Δp (ι (τ p)) := by
    intro p
    rw [Poly.toPoly_polyDM, CPolynomial.C_toPoly, ← monomialDerivation_algebraMap_eq_implicitDeriv]
  have hh : τ (ppH f g) ≠ 0 := by
    intro h0
    have h0' : ppH f g = 0 := (CPolynomial.toPoly_eq_zero_iff _).mp h0
    apply hb.1
    have h1 : Poly.polyDM (CPolynomial.C η₀) (ppH f g) = 0 := by
      apply (CPolynomial.toPoly_eq_zero_iff _).mp
      apply RatFunc.algebraMap_injective K
      rw [hpd, h0]
      simp only [map_zero]
    rw [hBd, h1, h0', zero_mul, mul_zero, sub_zero]
  have hden : τ f.1.den ≠ 0 :=
    (CPolynomial.toPoly_eq_zero_iff _).not.mpr f.1.den_ne_zero
  have hA : τ (ppA f g) ≠ 0 := by
    rw [hAd, CPolynomial.toPoly_mul]; exact mul_ne_zero hden hh
  -- `B/A = f − Dh/h`
  have hratio : ι (τ (ppB η₀ f g)) / ι (τ (ppA f g)) =
      Frac.toRF f - Δp (ι (τ (ppH f g))) / ι (τ (ppH f g)) := by
    have hfr : Frac.toRF f = ι (τ f.1.num) / ι (τ f.1.den) := by
      rw [Frac.toRF, RatFn.toRatFunc_def]
    have hD' : ι (τ f.1.den) ≠ 0 := RatFunc.algebraMap_ne_zero hden
    have hH' : ι (τ (ppH f g)) ≠ 0 := RatFunc.algebraMap_ne_zero hh
    rw [hfr, ← hpd, hBd, hAd, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul,
      CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, map_sub, map_mul, map_mul, map_mul]
    field_simp
  have hQ : IsK₀LogForm ((algebraMap K (RatFunc K)).comp ιK)
      (ι (τ (ppB η₀ f g)) / ι (τ (ppA f g))) := by
    rw [hratio]; exact hFm.sub_logDeriv (RatFunc.algebraMap_ne_zero hh)
  have hd : (τ (ppB η₀ f g)).natDegree = (τ (ppA f g)).natDegree := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly]; exact hb.2
  obtain ⟨hr, hv⟩ := vinf_div _ _ hA hd.le
  have := (vinf_k0log η₀ ιK hι hη hK _ hQ hr).neg
  rw [hv, ← hd, coeff_natDegree, ← CPolynomial.leadingCoeff_toPoly,
    ← CPolynomial.leadingCoeff_toPoly, ← neg_div] at this
  exact this


set_option maxHeartbeats 2000000 in
/-- **K1-L7. `paramPrimX0`'s `r₁`** (the argument `logDeriv3` receives from a log level, p.227):
`ppR1` has ℚ-log form when `f` does, over `K(t)` with `Dt = η₀` primitive (`η₀` of ℚ-log form)
and no new constants. In the model `B/A = f − Dh/h`, of ℚ-log form and regular at `∞`
(`deg B = deg A`), and `−r₁ = lc B/lc A` is its value there (`vinf_qlog`). -/
theorem ppR1_qlog (η₀ : K) (hη : IsQLogForm η₀) {m : ℕ} (f : Frac K) (g : Fin m → Frac K)
    (hreg : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      ∀ a : Frac K, a′ = 0 → ∃ q : ℚ, a = (q : Frac K))
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩; IsQLogForm f)
    (hb : ppB η₀ f g ≠ 0 ∧ (ppB η₀ f g).natDegree = (ppA f g).natDegree) :
    IsQLogForm (ppR1 η₀ f g) := by
  letI dF : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  refine (isK₀LogForm_ofQ _).1 (ppR1_k0log (algebraMap ℚ K) (fun c => deriv_ratCast c) η₀
    ((isK₀LogForm_ofQ η₀).2 hη) f g (fun a ha => ?_) ((isK₀LogForm_ofQ' _ f).2 hf) hb)
  obtain ⟨q, rfl⟩ := hreg a ha
  exact ⟨q, by rw [eq_ratCast (algebraMap ℚ K), map_ratCast]⟩

end L7

end Risch.QLog
