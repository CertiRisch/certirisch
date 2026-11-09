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

/-- **The special-denominator core, in the model.** `−b(0)/a(0)` has ℚ-log form when `b` is regular
at `t = 0`, `a(0) ≠ 0` and `b/a = F − Dh/h` with `F` of ℚ-log form. -/
theorem alphaSD_qlog_model (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hη₀ : IsQLogForm η₀)
    (a h : k[X]) (ha : a.eval 0 ≠ 0) (hh : h ≠ 0) (b F : RatFunc k)
    (hF : letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩; IsQLogForm F)
    (hb0 : 0 ≤ ordT b) (hba : b / φk a = F - (Δ (C η₀ * X)) (φk h) / φk h) :
    IsQLogForm (alphaSD a b) := by
  letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩
  obtain ⟨hi1, hi2⟩ := ev0_div (1 : k[X]) a ha
  have hir : 0 ≤ ordT (φk 1 / φk a) := (reg_iff _).2 hi1
  obtain ⟨hm1, hm2⟩ := ev0_mul _ _ hb0 hir
  have hq : IsQLogForm (ev0 (b * (φk 1 / φk a))) := by
    apply ev0_qlog η₀ hη hη₀ _ _ hm1
    rw [map_one, mul_one_div, hba]
    exact hF.sub_logDeriv (RatFunc.algebraMap_ne_zero hh)
  rw [hm2, hi2] at hq
  have := hq.neg
  convert this using 1
  unfold alphaSD ev0
  simp only [Polynomial.eval_one]
  ring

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

set_option linter.unusedVariables false in
set_option maxHeartbeats 2000000 in
/-- **K1-L5. pDegreeBound** (P11b `bdStage`, p.229): `ExpBD.alphaDB` from `f` and the special
denominator's bound `nS` (an integer: `n0` or a checked `yes`). In the model
`B/A = b/a + nS·η₀ = f − Dh/h + nS·Db₀`, of ℚ-log form, and `α = −lc B/lc A` is its value at `∞`
(`lc_ratio_qlog`); any integer `nS` would do. -/
theorem alphaDB_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) (orc : ElemOracleFam) {m : ℕ}
    (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (nS : ℤ) (qs₁ : List (PLDQ (T'.snoc (.exp b0)))) (hsd : sdStage orc T' b0 F = some (nS, qs₁))
    (α : Lvl n) (hα : (expBD T' b0 F nS).alphaDB = some α) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  obtain ⟨ha0, hh0, hFm, hba⟩ := expND_ratio T' b0 f g F hF hf
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  set η₀ := T'.D b0
  set φ := RingHom.id (Lvl n)
  letI dR : Differential (RatFunc (Lvl n)) := ⟨monomialDerivation (φk (C η₀ * X))⟩
  obtain ⟨hA, hB, -, -, -⟩ := expBD_fields T' b0 F nS
  set E := expBD T' b0 F nS
  unfold ExpBD.alphaDB at hα
  split_ifs at hα with hask
  cases hα
  obtain ⟨hB0, hdeg⟩ := hask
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
end Risch.QLog
