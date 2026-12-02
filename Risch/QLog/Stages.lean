import Risch.QLog.Drv
import Risch.Exp.Spec.ExpStepSpec
import Risch.Exp.Spec.LogLevelDriverSpec
import Risch.Exp.Spec.OracleNo
import Risch.Exp.Spec.DerivExpSpec
import Risch.Run.IntCheck
import Risch.Run.SqfreeSpec
import Risch.Run.SideSpec
import Risch.Run.ResultantSide
import Risch.Rational.HenselRoots

/-!
# B2-C and B2-D (ADR 0007, K1-B2's stage statements; signed off 2026-11-10)

* **B2-C** `logStage_ok_qlog`, `expLogStage_ok_qlog`, `qlog_ippNextX`: what the stages leave, and
  each IPP step, keep ℚ-log form.
* **B2-D** `qlog_laurent_coeff0`: at an exp level, the `t⁰` coefficient of a ℚ-log-form Laurent
  polynomial has ℚ-log form one level down. Proved without `ev0_qlog`'s hypothesis that `η₀` is
  not a radical's log-derivative: the pole of `c` at `t = 0` is split off first (`pole_split`).
-/

namespace Risch.QLog

section

open Risch Risch.Run Risch.Exp
open scoped Differential

/-- A list of rational log terms has ℚ-log form. -/
theorem qlog_logSum {F : Type*} [Field F] [Differential F] (logs : List (ℚ × F)) :
    IsQLogForm (logs.map fun cu => (cu.1 : F) * (cu.2′ / cu.2)).sum := by
  induction logs with
  | nil => simpa using IsQLogForm.deriv (0 : F)
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (IsQLogForm.qmul_logDeriv a.1 a.2).add ih

section Stages
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

/-- **B2-C (log).** -/
theorem logStage_ok_qlog (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {p : Poly K}
    (h : logStage η₀ f = .ok v₀ logs [] p) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    IsQLogForm (Frac.mk (RatFn.ofPoly p)) := by
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  have e := logStage_ok_eq η₀ f h
  have hp : Frac.mk (RatFn.ofPoly p) =
      f - v₀′ - (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum := by
    rw [e, List.map_nil, List.sum_nil]; ring
  rw [hp]
  exact (hf.sub (IsQLogForm.deriv v₀)).sub (qlog_logSum logs)

/-- **B2-C (exp).** -/
theorem expLogStage_ok_qlog (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {s : Finset ℤ} {a : ℤ → K}
    (h : expLogStage η₀ (fun R => [R]) f = .ok v₀ logs [] s a) :
    letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
    IsQLogForm (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i) := by
  letI : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  have e := expLogStage_ok_eq η₀ (fun R => [R]) f h
  have hp : ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i =
      f - v₀′ - (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum := by
    rw [e, List.map_nil, List.sum_nil]; ring
  rw [hp]
  exact (hf.sub (IsQLogForm.deriv v₀)).sub (qlog_logSum logs)

omit [ToRat K] [FastResultant K] in
/-- **B2-C (IPP step).** -/
theorem qlog_ippNextX (η₀ : K) (p : Poly K) (b c : K)
    (hp : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm (Frac.mk (RatFn.ofPoly p))) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    IsQLogForm (Frac.mk (RatFn.ofPoly (ippNextX η₀ p b c))) := by
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  unfold ippNextX
  change IsQLogForm (Run.ofP _)
  rw [Exp.OracleSpec.ofP_sub', Exp.ofP_polyDM'']
  exact hp.sub (IsQLogForm.deriv _)

end Stages

end

section

open Polynomial Risch.Exp
open scoped Differential

section ModelD
variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- A derivative of an element regular at `0` is regular at `0`. -/
theorem reg_deriv (η₀ : k) (c : RatFunc k) (hc : 0 ≤ ordT c) :
    0 ≤ ordT ((Δ (C η₀ * X)) c) := by
  rw [reg_iff] at hc
  have hq : ι c.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c)
  have e : (Δ (C η₀ * X)) c =
      ι (Differential.implicitDeriv (C η₀ * X) c.num * c.denom -
        c.num * Differential.implicitDeriv (C η₀ * X) c.denom) / ι (c.denom ^ 2) := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    rw [Derivation.leibniz_div, monomialDerivation_algebraMap_eq_implicitDeriv,
      monomialDerivation_algebraMap_eq_implicitDeriv]
    simp only [smul_eq_mul, map_sub, map_mul, map_pow]
    ring
  rw [e]
  exact (reg_iff _).2 (ev0_div _ _ (by rw [eval_pow]; exact pow_ne_zero _ hc)).1

/-- **The polar part at `0`**: `c = c₀ + G/tᵇ` with `c₀` regular at `0` and `deg G < b`. -/
theorem pole_split (c : RatFunc k) : ∃ (c0 : RatFunc k) (G : k[X]) (b : ℕ),
    0 ≤ ordT c0 ∧ G.degree < b ∧ c = c0 + ι G / ι (X ^ b) := by
  obtain ⟨q, hdq, hnd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd c.denom (RatFunc.denom_ne_zero c) 0
  simp only [map_zero, sub_zero] at hdq hnd
  generalize c.denom.rootMultiplicity 0 = b at hdq hnd
  have hq0 : q.eval 0 ≠ 0 := fun h0 => hnd (Polynomial.X_dvd_iff.mpr
    (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0))
  have hcop : IsCoprime (X ^ b : k[X]) q :=
    IsCoprime.pow_left ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hnd)
  obtain ⟨u, v, huv⟩ := hcop
  have hXm : (X ^ b : k[X]).Monic := monic_X_pow b
  have hX : ι (X ^ b) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hq' : ι q ≠ 0 := RatFunc.algebraMap_ne_zero (fun h0 => hq0 (by simp [h0]))
  obtain ⟨N, hN⟩ : ∃ N, N = c.num * v := ⟨_, rfl⟩
  refine ⟨ι (c.num * u) / ι q + ι (N /ₘ X ^ b), N %ₘ X ^ b, b, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ ordT (ι (c.num * u) / ι q) := (reg_iff _).2 (ev0_div _ _ hq0).1
    have h2 : 0 ≤ ordT (ι (N /ₘ X ^ b)) := by
      have := (ev0_div (N /ₘ X ^ b) 1 (by simp)).1
      simp only [map_one, div_one] at this
      exact (reg_iff _).2 this
    exact (ev0_add _ _ h1 h2).1
  · calc (N %ₘ X ^ b).degree < (X ^ b : k[X]).degree := degree_modByMonic_lt N hXm
      _ = b := by rw [degree_X_pow]
  · have hpoly : N /ₘ X ^ b * X ^ b + N %ₘ X ^ b = N := by
      linear_combination modByMonic_add_div N (X ^ b)
    have hNb : ι (N /ₘ X ^ b) + ι (N %ₘ X ^ b) / ι (X ^ b) = ι N / ι (X ^ b) := by
      rw [eq_div_iff hX, add_mul, div_mul_cancel₀ _ hX, ← map_mul, ← map_add, hpoly]
    have key : ι (c.num * u) * ι (X ^ b) + ι q * ι N = ι c.num := by
      have hk : c.num * u * X ^ b + q * N = c.num := by rw [hN]; linear_combination c.num * huv
      rw [← map_mul, ← map_mul, ← map_add, hk]
    conv_lhs => rw [← RatFunc.num_div_denom c, hdq]
    rw [add_assoc, hNb, div_add_div _ _ hq' hX, key, map_mul, mul_comm (ι q)]

/-- The derivative of the polar part `G/tᵇ` (`Dt = η₀·t`) is `H/tᵇ`. -/
theorem deriv_polar (η₀ : k) (G : k[X]) (b : ℕ) :
    (Δ (C η₀ * X)) (ι G / ι (X ^ b)) =
      ι (Differential.implicitDeriv (C η₀ * X) G - C ((b : k) * η₀) * G) / ι (X ^ b) := by
  have hX : ι (X ^ b) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hl := logDeriv_X_pow η₀ b
  rw [div_eq_iff hX] at hl
  rw [Derivation.leibniz_div, monomialDerivation_algebraMap_eq_implicitDeriv, hl]
  simp only [smul_eq_mul, map_sub, map_mul]
  field_simp

/-- `H = DG − b·η₀·G` has no `tᵇ` term when `deg G < b`. -/
theorem coeff_polar (η₀ : k) (G : k[X]) (b : ℕ) (hG : G.degree < b) :
    (Differential.implicitDeriv (C η₀ * X) G - C ((b : k) * η₀) * G).coeff b = 0 := by
  have h0 : ∀ m, b ≤ m → G.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hG (by exact_mod_cast hm))
  rw [show Differential.implicitDeriv (C η₀ * X) G =
      Differential.mapCoeffs G + (C η₀ * X) * derivative G by
    simp [Differential.implicitDeriv, smul_eq_mul]]
  rw [coeff_sub, coeff_add, Differential.coeff_mapCoeffs, coeff_C_mul, h0 b le_rfl, mul_assoc,
    coeff_C_mul]
  cases b with
  | zero => simp
  | succ b => rw [coeff_X_mul, coeff_derivative, h0 (b + 1) le_rfl]; simp

omit [CharZero k] [Differential k] in
/-- The `t^M` coefficient of `R` with `R·q = t^M·p`, `q(0) ≠ 0`, is `p(0)/q(0)`. -/
theorem coeff_of_mul_eq (R p q : k[X]) (M : ℕ) (hq : q.eval 0 ≠ 0)
    (h : R * q = X ^ M * p) : R.coeff M * q.eval 0 = p.eval 0 := by
  have hnd : ¬ X ∣ q := fun hd => hq (by
    rwa [Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero] at hd)
  have hcop : IsCoprime (X ^ M : k[X]) q :=
    IsCoprime.pow_left ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hnd)
  obtain ⟨R', rfl⟩ : X ^ M ∣ R := hcop.dvd_of_dvd_mul_right ⟨p, h⟩
  have h2 : R' * q = p := by
    have : X ^ M * (R' * q) = X ^ M * p := by rw [← h]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, ← h2, eval_mul]

omit [CharZero k] [Differential k] in
/-- `t^M·tⁱ` as a polynomial when `0 ≤ i + M`. -/
theorem X_pow_mul_zpow (M : ℕ) (i : ℤ) (h : 0 ≤ i + M) :
    ι (X ^ M) * (RatFunc.X : RatFunc k) ^ i = ι (X ^ (i + M).toNat) := by
  rw [map_pow, map_pow, RatFunc.algebraMap_X, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero,
    ← zpow_natCast]
  congr 1
  omega

/-- **B2-D in the model, over `K₀`.** -/
theorem k0log_laurent_coeff0_model {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k)
    (hι : ∀ c, (ιK c)′ = 0) (η₀ : k) (hη : IsK₀LogForm ιK η₀) (s : Finset ℤ) (a : ℤ → k)
    (h : letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩
      IsK₀LogForm ((algebraMap k (RatFunc k)).comp ιK)
        (∑ i ∈ insert 0 s, RatFunc.C (a i) * (RatFunc.X : RatFunc k) ^ i)) :
    IsK₀LogForm ιK (a 0) := by
  letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩
  obtain ⟨c, hl, h0l, hP⟩ := h
  -- the log terms: regular at 0, with a ℚ-log-form value (as in `ev0_qlog`)
  set ι' := (algebraMap k (RatFunc k)).comp ιK
  have hL : ∀ l : List (K₀ × RatFunc k), (∀ p ∈ l, p.2 ≠ 0) →
      0 ≤ ordT (l.map fun p => ι' p.1 * (p.2′ / p.2)).sum ∧
      IsK₀LogForm ιK (ev0 (l.map fun p => ι' p.1 * (p.2′ / p.2)).sum) := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨by simp [ordT], ⟨0, [], by simp, ?_⟩⟩
      simp [ev0]
    | cons p l ih =>
      obtain ⟨hr, hq⟩ := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      obtain ⟨h1, h2⟩ := ev0_logDerivK ιK η₀ hη p.2 (hl p List.mem_cons_self)
      obtain ⟨h3, h4⟩ := ev0_cmul (ιK p.1) _ h1
      simp only [List.map_cons, List.sum_cons]
      rw [show p.2′ = (Δ (C η₀ * X)) p.2 from rfl,
        show ι' p.1 = algebraMap k (RatFunc k) (ιK p.1) from rfl]
      obtain ⟨h5, h6⟩ := ev0_add _ _ h3 hr
      refine ⟨h5, ?_⟩
      rw [h6, h4]
      exact (h2.smul hι p.1).add hq
  obtain ⟨hLr, hLq⟩ := hL hl h0l
  set L := (hl.map fun p => ι' p.1 * (p.2′ / p.2)).sum
  obtain ⟨c0, G, b, hc0, hG, rfl⟩ := pole_split c
  set H := Differential.implicitDeriv (C η₀ * X) G - C ((b : k) * η₀) * G
  -- `Q = P − H/tᵇ = Dc₀ + L` is regular, with a ℚ-log-form value
  set Q := (Δ (C η₀ * X)) c0 + L with hQ
  have hDc : (c0 + ι G / ι (X ^ b))′ = (Δ (C η₀ * X)) c0 + ι H / ι (X ^ b) := by
    show (Δ (C η₀ * X)) (c0 + ι G / ι (X ^ b)) = _
    rw [map_add, deriv_polar]
  have hPQ : (∑ i ∈ insert 0 s, RatFunc.C (a i) * (RatFunc.X : RatFunc k) ^ i) =
      Q + ι H / ι (X ^ b) := by rw [hP, hDc, hQ]; ring
  have hQr : 0 ≤ ordT Q := (ev0_add _ _ (reg_deriv η₀ c0 hc0) hLr).1
  have hQv : IsK₀LogForm ιK (ev0 Q) := by
    rw [(ev0_add _ _ (reg_deriv η₀ c0 hc0) hLr).2, ev0_deriv η₀ c0 hc0]
    exact (IsK₀LogForm.deriv _).add hLq
  -- clear denominators: `t^M·Q = R` with `R`'s `t^M` coefficient `a 0`
  set M : ℕ := b + ∑ i ∈ s, i.natAbs
  have hM : ∀ i ∈ insert 0 s, 0 ≤ i + M := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    · have := Finset.single_le_sum (f := fun i : ℤ => i.natAbs) (fun _ _ => Nat.zero_le _) hi
      have h2 : i.natAbs ≤ M := le_trans this (Nat.le_add_left _ _)
      omega
  have hbM : b ≤ M := Nat.le_add_right _ _
  set RP : k[X] := ∑ i ∈ insert 0 s, C (a i) * X ^ (i + M).toNat
  have hRP : ι (X ^ M) * (∑ i ∈ insert 0 s, RatFunc.C (a i) * (RatFunc.X : RatFunc k) ^ i) =
      ι RP := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, ← RatFunc.algebraMap_C, mul_left_comm, X_pow_mul_zpow M i (hM i hi)]
  have hRPc : RP.coeff M = a 0 := by
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl (g := fun i => if i = 0 then a i else 0)]
    · rw [Finset.sum_ite_eq' (insert 0 s) 0, if_pos (Finset.mem_insert_self 0 s)]
    · intro i hi
      have := hM i hi
      by_cases h0 : i = 0
      · subst h0; simp
      · rw [if_neg h0, if_neg]; omega
  set R : k[X] := RP - X ^ (M - b) * H
  have hRc : R.coeff M = a 0 := by
    rw [coeff_sub, hRPc, coeff_X_pow_mul', if_pos (Nat.sub_le _ _),
      show M - (M - b) = b by omega, coeff_polar η₀ G b hG, sub_zero]
  have hXb : ι (X ^ b) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hQR : ι (X ^ M) * Q = ι R := by
    have e1 : ι (X ^ M) * (ι H / ι (X ^ b)) = ι (X ^ (M - b) * H) := by
      rw [show (X ^ M : k[X]) = X ^ (M - b) * X ^ b by rw [← pow_add]; congr 1; omega,
        map_mul, map_mul]
      field_simp
    have := hRP
    rw [hPQ, mul_add, e1] at this
    rw [show R = RP - X ^ (M - b) * H from rfl, map_sub, ← this]
    ring
  -- read off the coefficient: `ev0 Q = a 0`
  rw [reg_iff] at hQr
  have hpoly : R * Q.denom = X ^ M * Q.num := by
    apply RatFunc.algebraMap_injective k
    have hden : ι Q.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero Q)
    have hq1 : ι Q.num = Q * ι Q.denom := (div_eq_iff hden).1 (RatFunc.num_div_denom Q)
    rw [map_mul, map_mul, ← hQR, hq1]
    ring
  have hco := coeff_of_mul_eq R Q.num Q.denom M hQr hpoly
  have hv : ev0 Q = a 0 := by
    unfold ev0; rw [← hco, hRc]; field_simp
  rw [← hv]; exact hQv

/-- **B2-D in the model.** (the instance `ιK = algebraMap ℚ k` of `k0log_laurent_coeff0_model`) -/
theorem qlog_laurent_coeff0_model (η₀ : k) (hη : IsQLogForm η₀) (s : Finset ℤ) (a : ℤ → k)
    (h : letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩
      IsQLogForm (∑ i ∈ insert 0 s, RatFunc.C (a i) * (RatFunc.X : RatFunc k) ^ i)) :
    IsQLogForm (a 0) := by
  letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩
  exact (isK₀LogForm_ofQ _).1 (k0log_laurent_coeff0_model (algebraMap ℚ k)
    (fun c => deriv_ratCast c) η₀ ((isK₀LogForm_ofQ _).2 hη) s a ((isK₀LogForm_ofQ' _ _).2 h))

end ModelD

/-- **B2-D over `K₀`.** At an exp level (`Dt = η₀·t`, `η₀` in `K₀`-log form), the `t⁰` coefficient
of a `K₀`-log-form Laurent polynomial is in `K₀`-log form in `K`. -/
theorem k0log_laurent_coeff0 {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    {K₀ : Type*} [Field K₀] (ιK : K₀ →+* K) (hι : ∀ c, (ιK c)′ = 0)
    (η₀ : K) (hη : IsK₀LogForm ιK η₀) (s : Finset ℤ) (a : ℤ → K)
    (h : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsK₀LogForm (Frac.C.comp ιK) (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i)) :
    IsK₀LogForm ιK (a 0) := by
  letI dF : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  letI dR : Differential (RatFunc K) :=
    ⟨monomialDerivation (algebraMap K[X] (RatFunc K) (C η₀ * X))⟩
  have hD : ∀ y : Frac K, Frac.toRFHom (y′) = (Frac.toRFHom y)′ := fun y => toRF_derivX η₀ y
  have hm := IsK₀LogForm.map Frac.toRFHom hD h
  have hc : Frac.toRFHom.comp (Frac.C.comp ιK) = (algebraMap K (RatFunc K)).comp ιK := by
    ext c
    show Frac.toRF (Frac.C (ιK c)) = _
    rw [Frac.toRF_C, RingHom.comp_apply, RatFunc.algebraMap_eq_C]
  rw [hc, map_sum] at hm
  refine k0log_laurent_coeff0_model ιK hι η₀ hη s a ?_
  convert hm using 2 with i _
  rw [Frac.toRFHom_apply, Frac.toRF_mul, Frac.toRF_C, Frac.toRF_zpow, Frac.toRF_X]

/-- **B2-D.** At an exp level (`Dt = η₀·t`, `η₀` of ℚ-log form: the run's `η₀ = D b₀`), the `t⁰`
coefficient of a ℚ-log-form Laurent polynomial has ℚ-log form in `K` (what `stepExpR` and P11a's
exp step pass `down`). The `t⁰` coefficient of `Dc` is `D c₀`; that of `Dh/h` is
`m·η₀ + Dλ/λ + Σ eⱼ·deg pⱼ·η₀` for `h = λ·tᵐ·∏ pⱼ^eⱼ`. -/
theorem qlog_laurent_coeff0 {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (η₀ : K) (hη : IsQLogForm η₀) (s : Finset ℤ) (a : ℤ → K)
    (h : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsQLogForm (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i)) :
    IsQLogForm (a 0) := by
  letI dF : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  letI dR : Differential (RatFunc K) :=
    ⟨monomialDerivation (algebraMap K[X] (RatFunc K) (C η₀ * X))⟩
  have hD : ∀ y : Frac K, Frac.toRFHom (y′) = (Frac.toRFHom y)′ := fun y => toRF_derivX η₀ y
  have hm := IsQLogForm.map Frac.toRFHom hD h
  rw [map_sum] at hm
  refine qlog_laurent_coeff0_model η₀ hη s a ?_
  convert hm using 2 with i _
  rw [Frac.toRFHom_apply, Frac.toRF_mul, Frac.toRF_C, Frac.toRF_zpow, Frac.toRF_X]


end

end Risch.QLog
