import Risch.QLog.Basic
import Risch.Run.UnknownIff
import Risch.Exp.Spec.WeakNormTotal

/-!
# ℚ-log form at an exp step: K1-L1–L3 (ADR 0007, Conjecture K1)

At an exp step `T'.snoc (.exp b0)` (regular), every question P11a's driver `rdeExp` asks at its
own level (`q.j = n`), at any of its three sites (specialDenom, degreeBound, cancel), has ℚ-log
form when the coefficient `f` does (`rdeExp_qlog_all`; the signed-off K1-L1–L3 are its
corollaries). The `α`s are computed in the model `RatFunc k` with `Dt = η₀·t`:
- specialDenom: the value at `t = 0` (Part 2) and the bridge to `alphaSDX` (Part 3);
- degreeBound: the value at `t = ∞`, through the substitution `σ : t ↦ 1/t` (Parts 5, 6), and the
  bridge to `−lc b′ / lc a′` (Part 7);
- cancel: an invariant of SPDE on `(a, b)` (Parts 8, 9), giving the cancel question's `β`.

Proved in K3 (ADR 0007, "K3: L1–L3 and S1–S3 proved").
-/

namespace Risch.QLog
open scoped Differential

/-! ## Part 2: the value at `t = 0` at an exp step (the model, `RatFunc k`, `Dt = η₀·t`) -/

section Model
open Polynomial Risch.Exp
variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

/-- The value at `t = 0` (as in `alphaSD`). -/
noncomputable def ev0 (u : RatFunc k) : k := u.num.eval 0 / u.denom.eval 0

theorem reg_iff (u : RatFunc k) : 0 ≤ ordT u ↔ u.denom.eval 0 ≠ 0 := by
  unfold ordT
  constructor
  · intro h hd
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom u
    have hn : u.num.eval 0 ≠ 0 := by
      intro hn
      have := congrArg (Polynomial.eval 0) hab
      simp [Polynomial.eval_add, Polynomial.eval_mul, hn, hd] at this
    have h1 : u.num.rootMultiplicity 0 = 0 := rootMultiplicity_eq_zero hn
    have h2 : 0 < u.denom.rootMultiplicity 0 := (rootMultiplicity_pos (RatFunc.denom_ne_zero u)).2 hd
    omega
  · intro hd
    have : u.denom.rootMultiplicity 0 = 0 := rootMultiplicity_eq_zero hd
    omega

theorem ev0_div (p q : k[X]) (hq : q.eval 0 ≠ 0) :
    (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q).denom.eval 0 ≠ 0 ∧
    ev0 (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) = p.eval 0 / q.eval 0 := by
  set u := algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  obtain ⟨r, hr⟩ := (RatFunc.denom_dvd hq0).2 ⟨p, rfl⟩
  have hd : u.denom.eval 0 ≠ 0 := by
    intro h; apply hq; rw [hr, Polynomial.eval_mul, h, zero_mul]
  refine ⟨hd, ?_⟩
  have he := (RatFunc.num_mul_eq_mul_denom_iff (x := u) hq0).2 rfl
  have := congrArg (Polynomial.eval 0) he
  simp only [Polynomial.eval_mul] at this
  unfold ev0
  field_simp
  linear_combination this

/-- **V0.** `ev0` is additive and `ℚ`-linear on elements regular at `0`. -/
theorem ev0_add (u v : RatFunc k) (hu : 0 ≤ ordT u) (hv : 0 ≤ ordT v) :
    0 ≤ ordT (u + v) ∧ ev0 (u + v) = ev0 u + ev0 v := by
  rw [reg_iff] at hu hv
  have e : u + v = algebraMap k[X] (RatFunc k) (u.num * v.denom + v.num * u.denom) /
      algebraMap k[X] (RatFunc k) (u.denom * v.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom u, ← RatFunc.num_div_denom v]
    have h1 : algebraMap k[X] (RatFunc k) u.denom ≠ 0 := by simp [RatFunc.denom_ne_zero]
    have h2 : algebraMap k[X] (RatFunc k) v.denom ≠ 0 := by simp [RatFunc.denom_ne_zero]
    rw [div_add_div _ _ h1 h2]; simp only [map_add, map_mul]; ring
  have hq : (u.denom * v.denom).eval 0 ≠ 0 := by rw [Polynomial.eval_mul]; exact mul_ne_zero hu hv
  obtain ⟨hd, he⟩ := ev0_div _ _ hq
  rw [reg_iff, e]
  refine ⟨hd, ?_⟩
  rw [he]
  unfold ev0
  simp only [Polynomial.eval_add, Polynomial.eval_mul]
  field_simp

theorem ev0_qsmul (q : ℚ) (u : RatFunc k) (hu : 0 ≤ ordT u) :
    0 ≤ ordT ((q : RatFunc k) * u) ∧ ev0 ((q : RatFunc k) * u) = (q : k) * ev0 u := by
  rw [reg_iff] at hu
  have e : (q : RatFunc k) * u = algebraMap k[X] (RatFunc k) (C (q : k) * u.num) /
      algebraMap k[X] (RatFunc k) u.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom u]
    rw [map_mul, mul_div_assoc]
    congr 1
    rw [RatFunc.algebraMap_C]
    exact (map_ratCast (RatFunc.C (K := k)) q).symm
  obtain ⟨hd, he⟩ := ev0_div _ _ hu
  rw [reg_iff, e]
  refine ⟨hd, ?_⟩
  rw [he]
  unfold ev0
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  ring


theorem ev0_mul (u v : RatFunc k) (hu : 0 ≤ ordT u) (hv : 0 ≤ ordT v) :
    0 ≤ ordT (u * v) ∧ ev0 (u * v) = ev0 u * ev0 v := by
  rw [reg_iff] at hu hv
  have e : u * v = algebraMap k[X] (RatFunc k) (u.num * v.num) /
      algebraMap k[X] (RatFunc k) (u.denom * v.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom u, ← RatFunc.num_div_denom v]
    rw [map_mul, map_mul, div_mul_div_comm]
  have hq : (u.denom * v.denom).eval 0 ≠ 0 := by rw [Polynomial.eval_mul]; exact mul_ne_zero hu hv
  obtain ⟨hd, he⟩ := ev0_div _ _ hq
  rw [reg_iff, e]
  refine ⟨hd, ?_⟩
  rw [he]
  unfold ev0
  simp only [Polynomial.eval_mul]
  field_simp

theorem eval_implicitDeriv_zero (η₀ : k) (r : k[X]) :
    ((Differential.implicitDeriv (C η₀ * X)) r).eval 0 = (r.eval 0)′ := by
  rw [show (Differential.implicitDeriv (C η₀ * X)) r =
      Differential.mapCoeffs r + (C η₀ * X) * derivative r by
    simp [Differential.implicitDeriv, smul_eq_mul]]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_X, mul_zero, zero_mul, add_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, Differential.coeff_mapCoeffs]

/-- A unit at `0`: `Dp/p` is regular there, with value `D(p(0))/p(0)`. -/
theorem ev0_logDeriv_unit (η₀ : k) (p : k[X]) (hp : p.eval 0 ≠ 0) :
    0 ≤ ordT ((Δ (C η₀ * X)) (algebraMap k[X] (RatFunc k) p) / algebraMap k[X] (RatFunc k) p) ∧
    ev0 ((Δ (C η₀ * X)) (algebraMap k[X] (RatFunc k) p) / algebraMap k[X] (RatFunc k) p) =
      (p.eval 0)′ / p.eval 0 := by
  rw [monomialDerivation_algebraMap_eq_implicitDeriv]
  obtain ⟨h1, h2⟩ := ev0_div _ _ hp
  rw [reg_iff]
  exact ⟨h1, by rw [h2, eval_implicitDeriv_zero]⟩

theorem ev0_const (c : k) :
    0 ≤ ordT (algebraMap k[X] (RatFunc k) (C c)) ∧ ev0 (algebraMap k[X] (RatFunc k) (C c)) = c := by
  have := ev0_div (C c) 1 (by simp)
  simp only [map_one, div_one, Polynomial.eval_C, Polynomial.eval_one] at this
  exact ⟨(reg_iff _).2 this.1, this.2⟩

/-- `D(tᵃ)/tᵃ = a·η₀`. -/
theorem logDeriv_X_pow (η₀ : k) (a : ℕ) :
    (Δ (C η₀ * X)) (algebraMap k[X] (RatFunc k) (X ^ a)) / algebraMap k[X] (RatFunc k) (X ^ a) =
      algebraMap k[X] (RatFunc k) (C ((a : k) * η₀)) := by
  have hid : (Differential.implicitDeriv (C η₀ * X)) (X ^ a : k[X]) = C ((a : k) * η₀) * X ^ a := by
    rw [show (Differential.implicitDeriv (C η₀ * X)) (X ^ a : k[X]) =
        Differential.mapCoeffs (X ^ a : k[X]) + (C η₀ * X) * derivative (X ^ a : k[X]) by
      simp only [Differential.implicitDeriv, Derivation.add_apply, Derivation.smul_apply,
        smul_eq_mul, Derivation.restrictScalars_apply, Polynomial.derivative'_apply]]
    have h1 : Differential.mapCoeffs (X ^ a : k[X]) = 0 := by
      ext i; rw [Differential.coeff_mapCoeffs, coeff_X_pow]; split_ifs <;> simp
    rw [h1, zero_add, derivative_X_pow]
    rcases a with _ | a
    · simp
    · simp only [Nat.add_sub_cancel, map_mul, pow_succ]; push_cast; ring
  rw [monomialDerivation_algebraMap_eq_implicitDeriv, hid]
  rw [map_mul, mul_div_assoc, div_self (RatFunc.algebraMap_ne_zero
    (pow_ne_zero _ Polynomial.X_ne_zero)), mul_one]

/-- The log-derivative of a product, in a differential field. -/
theorem logDeriv_mul' {F : Type*} [Field F] (δ : Derivation ℤ F F) {u v : F} (hu : u ≠ 0)
    (hv : v ≠ 0) : δ (u * v) / (u * v) = δ u / u + δ v / v := by
  rw [Derivation.leibniz]; simp only [smul_eq_mul]; field_simp; try ring

theorem logDeriv_div' {F : Type*} [Field F] (δ : Derivation ℤ F F) {u v : F} (hu : u ≠ 0)
    (hv : v ≠ 0) : δ (u / v) / (u / v) = δ u / u - δ v / v := by
  rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring

/-- **V1.** On elements regular at `0`, `ev0` commutes with the derivation (`(t)` is a
differential ideal). -/
theorem ev0_deriv (η₀ : k) (c : RatFunc k) (hc : 0 ≤ ordT c) :
    ev0 ((Δ (C η₀ * X)) c) = (ev0 c)′ := by
  rw [reg_iff] at hc
  have hev : ∀ r : k[X], ((Differential.implicitDeriv (C η₀ * X)) r).eval 0 = (r.eval 0)′ := by
    intro r
    rw [show (Differential.implicitDeriv (C η₀ * X)) r =
        Differential.mapCoeffs r + (C η₀ * X) * derivative r by
      simp [Differential.implicitDeriv, smul_eq_mul]]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_X, mul_zero, zero_mul, add_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, Differential.coeff_mapCoeffs]
  have e : (Δ (C η₀ * X)) c = algebraMap k[X] (RatFunc k)
      (Differential.implicitDeriv (C η₀ * X) c.num * c.denom -
        c.num * Differential.implicitDeriv (C η₀ * X) c.denom) /
      algebraMap k[X] (RatFunc k) (c.denom ^ 2) := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    rw [Derivation.leibniz_div, monomialDerivation_algebraMap_eq_implicitDeriv,
      monomialDerivation_algebraMap_eq_implicitDeriv]
    simp only [smul_eq_mul, map_sub, map_mul, map_pow]
    rw [div_eq_mul_inv, inv_pow]
    ring
  have hq2 : (c.denom ^ 2).eval 0 ≠ 0 := by rw [Polynomial.eval_pow]; exact pow_ne_zero _ hc
  rw [e, (ev0_div _ _ hq2).2]
  unfold ev0
  rw [Derivation.leibniz_div, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, hev, hev]
  simp only [smul_eq_mul]
  field_simp

/-- **V2.** No pole at `0` appears in `Dc` unless `c` has one (needs `η₀` not the log-derivative
of a radical: the lowest term `c₋ₘt⁻ᵐ` maps to `(Dc₋ₘ − mη₀c₋ₘ)t⁻ᵐ ≠ 0`). -/
theorem ordT_nonneg_of_deriv (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (c : RatFunc k)
    (hc : 0 ≤ ordT ((Δ (C η₀ * X)) c)) : 0 ≤ ordT c := by
  by_contra hneg
  have hd0 : c.denom.eval 0 = 0 := by
    by_contra h; exact hneg ((reg_iff c).2 h)
  have hn0 : c.num.eval 0 ≠ 0 := by
    intro hn
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom c
    have := congrArg (Polynomial.eval 0) hab
    simp [Polynomial.eval_add, Polynomial.eval_mul, hn, hd0] at this
  obtain ⟨q, hdq, hnd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd c.denom (RatFunc.denom_ne_zero c) 0
  simp only [map_zero, sub_zero] at hdq hnd
  set b := c.denom.rootMultiplicity 0
  have hb : 0 < b := (rootMultiplicity_pos (RatFunc.denom_ne_zero c)).2 hd0
  have hq0 : q.eval 0 ≠ 0 := fun h0 => hnd (Polynomial.X_dvd_iff.mpr
    (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0))
  have hqne : q ≠ 0 := fun h0 => hq0 (by simp [h0])
  set v := algebraMap k[X] (RatFunc k) c.num / algebraMap k[X] (RatFunc k) q
  obtain ⟨hvd, hvv⟩ := ev0_div c.num q hq0
  have hvr : 0 ≤ ordT v := (reg_iff _).2 hvd
  have hXb : algebraMap k[X] (RatFunc k) (X ^ b) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
  have hcv : c = v / algebraMap k[X] (RatFunc k) (X ^ b) := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    rw [hdq, map_mul, div_div, mul_comm (algebraMap k[X] (RatFunc k) q)]
  -- `tᵇ·Dc = Dv − b·η₀·v`
  have hkey : (Δ (C η₀ * X)) c * algebraMap k[X] (RatFunc k) (X ^ b) =
      (Δ (C η₀ * X)) v - algebraMap k[X] (RatFunc k) (C ((b : k) * η₀)) * v := by
    have hl := logDeriv_X_pow η₀ b
    rw [hcv, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    rw [div_eq_iff hXb] at hl
    rw [hl]
    field_simp
    try ring
  -- the left side vanishes at `0` (`b ≥ 1`); the right side has value `D v₀ − b·η₀·v₀`
  obtain ⟨-, hX0⟩ := ev0_div (X ^ b : k[X]) 1 (by simp)
  simp only [map_one, div_one, Polynomial.eval_one, div_one, Polynomial.eval_pow,
    Polynomial.eval_X, zero_pow hb.ne'] at hX0
  have hXr : 0 ≤ ordT (algebraMap k[X] (RatFunc k) (X ^ b)) := by
    have := (ev0_div (X ^ b : k[X]) 1 (by simp)).1
    simp only [map_one, div_one] at this
    exact (reg_iff _).2 this
  obtain ⟨-, hL⟩ := ev0_mul _ _ hc hXr
  obtain ⟨hc1, hc2⟩ := ev0_const ((b : k) * η₀)
  obtain ⟨hm1, hm2⟩ := ev0_mul _ v hc1 hvr
  obtain ⟨hn1, hn2⟩ := ev0_qsmul (-1) _ hm1
  have hDv : 0 ≤ ordT ((Δ (C η₀ * X)) v) := by
    have e1 : (Δ (C η₀ * X)) v = (Δ (C η₀ * X)) c * algebraMap k[X] (RatFunc k) (X ^ b) +
        algebraMap k[X] (RatFunc k) (C ((b : k) * η₀)) * v := by rw [hkey]; ring
    rw [e1]; exact (ev0_add _ _ (ev0_mul _ _ hc hXr).1 hm1).1
  obtain ⟨-, hs⟩ := ev0_add _ _ hDv hn1
  have hR : ev0 ((Δ (C η₀ * X)) v - algebraMap k[X] (RatFunc k) (C ((b : k) * η₀)) * v) =
      (ev0 v)′ - (b : k) * η₀ * ev0 v := by
    have e2 : (Δ (C η₀ * X)) v - algebraMap k[X] (RatFunc k) (C ((b : k) * η₀)) * v =
        (Δ (C η₀ * X)) v + ((-1 : ℚ) : RatFunc k) *
          (algebraMap k[X] (RatFunc k) (C ((b : k) * η₀)) * v) := by push_cast; ring
    rw [e2, hs, hn2, hm2, hc2, ev0_deriv η₀ v hvr]
    push_cast; ring
  rw [← hkey, hL, hX0, mul_zero] at hR
  apply hη
  refine ⟨b, ev0 v, by exact_mod_cast hb.ne', ?_, ?_⟩
  · rw [hvv]; exact div_ne_zero hn0 hq0
  · have hv0 : ev0 v ≠ 0 := by rw [hvv]; exact div_ne_zero hn0 hq0
    rw [Differential.logDeriv]
    field_simp
    push_cast
    linear_combination hR

/-- `ev0` is `k`-linear: a constant multiple's value. -/
theorem ev0_cmul (c : k) (u : RatFunc k) (hu : 0 ≤ ordT u) :
    0 ≤ ordT (algebraMap k (RatFunc k) c * u) ∧
      ev0 (algebraMap k (RatFunc k) c * u) = c * ev0 u := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  obtain ⟨c1, c2⟩ := ev0_const c
  obtain ⟨m1, m2⟩ := ev0_mul _ u c1 hu
  exact ⟨m1, by rw [m2, c2]⟩

/-- **V3 over `K₀`.** A log-derivative is regular at `0`, with value `ordT h·η₀ + Du/u` (`u` the
part of `h` prime to `t`, evaluated at `0`): of `K₀`-log form when `η₀` is. -/
theorem ev0_logDerivK {K₀ : Type*} [Field K₀] (ι : K₀ →+* k) (η₀ : k) (hη₀ : IsK₀LogForm ι η₀)
    (h : RatFunc k) (hh : h ≠ 0) :
    0 ≤ ordT ((Δ (C η₀ * X)) h / h) ∧
    IsK₀LogForm ι (ev0 ((Δ (C η₀ * X)) h / h)) := by
  -- `t`-adic factorization of a nonzero polynomial: `r = tᵃ·p`, `p(0) ≠ 0`, and its log-derivative
  have hfac : ∀ r : k[X], r ≠ 0 → 0 ≤ ordT ((Δ (C η₀ * X)) (algebraMap k[X] (RatFunc k) r) /
        algebraMap k[X] (RatFunc k) r) ∧ ∃ (a : ℕ) (p : k[X]), p.eval 0 ≠ 0 ∧
        ev0 ((Δ (C η₀ * X)) (algebraMap k[X] (RatFunc k) r) / algebraMap k[X] (RatFunc k) r) =
          (a : k) * η₀ + (p.eval 0)′ / p.eval 0 := by
    intro r hr
    obtain ⟨p, hrp, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr 0
    simp only [map_zero, sub_zero] at hrp hnd
    have hp0 : p.eval 0 ≠ 0 := fun h0 => hnd (Polynomial.X_dvd_iff.mpr
      (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0))
    have hpne : p ≠ 0 := fun h0 => hp0 (by simp [h0])
    have hX : algebraMap k[X] (RatFunc k) (X ^ r.rootMultiplicity 0) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    have hP : algebraMap k[X] (RatFunc k) p ≠ 0 := RatFunc.algebraMap_ne_zero hpne
    rw [hrp, show algebraMap k[X] (RatFunc k) (X ^ r.rootMultiplicity 0 * p) =
      algebraMap k[X] (RatFunc k) (X ^ r.rootMultiplicity 0) * algebraMap k[X] (RatFunc k) p
      from map_mul _ _ _, logDeriv_mul' _ hX hP, logDeriv_X_pow]
    obtain ⟨c1, c2⟩ := ev0_const ((r.rootMultiplicity 0 : k) * η₀)
    obtain ⟨u1, u2⟩ := ev0_logDeriv_unit η₀ p hp0
    obtain ⟨s1, s2⟩ := ev0_add _ _ c1 u1
    exact ⟨s1, r.rootMultiplicity 0, p, hp0, by rw [s2, c2, u2]⟩
  have hn0 : h.num ≠ 0 := RatFunc.num_ne_zero hh
  obtain ⟨n1, a, p, hp, n2⟩ := hfac _ hn0
  obtain ⟨d1, b, q, hq, d2⟩ := hfac _ (RatFunc.denom_ne_zero h)
  have hN : algebraMap k[X] (RatFunc k) h.num ≠ 0 := RatFunc.algebraMap_ne_zero hn0
  have hD : algebraMap k[X] (RatFunc k) h.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero h)
  conv => enter [1, 2, 1]; rw [← RatFunc.num_div_denom h]
  conv => enter [2, 2, 1]; rw [← RatFunc.num_div_denom h]
  rw [logDeriv_div' _ hN hD, sub_eq_add_neg, show ∀ y : RatFunc k, -y = ((-1 : ℚ) : RatFunc k) * y
    from fun y => by simp]
  obtain ⟨m1, m2⟩ := ev0_qsmul (-1) _ d1
  obtain ⟨t1, t2⟩ := ev0_add _ _ n1 m1
  refine ⟨t1, ?_⟩
  rw [t2, m2, n2, d2]
  have hq' : IsK₀LogForm ι (((a : ℤ) : k) * η₀) := hη₀.zsmul a
  have hb' : IsK₀LogForm ι (((b : ℤ) : k) * η₀) := hη₀.zsmul b
  push_cast at hq' hb'
  have hlp : IsK₀LogForm ι ((p.eval 0)′ / p.eval 0) := by
    simpa using IsK₀LogForm.logDeriv_int (ι := ι) 1 hp
  have hlq : IsK₀LogForm ι ((q.eval 0)′ / q.eval 0) := by
    simpa using IsK₀LogForm.logDeriv_int (ι := ι) 1 hq
  have := (hq'.add hlp).add ((hb'.add hlq).neg)
  simpa [sub_eq_add_neg] using this

/-- **V3** (K1, ℚ; the instance `ι = algebraMap ℚ k` of `ev0_logDerivK`). -/
theorem ev0_logDeriv (η₀ : k) (hη₀ : IsQLogForm η₀) (h : RatFunc k) (hh : h ≠ 0) :
    0 ≤ ordT ((Δ (C η₀ * X)) h / h) ∧
    IsQLogForm (ev0 ((Δ (C η₀ * X)) h / h)) := by
  obtain ⟨h1, h2⟩ := ev0_logDerivK (algebraMap ℚ k) η₀ ((isK₀LogForm_ofQ η₀).2 hη₀) h hh
  exact ⟨h1, (isK₀LogForm_ofQ _).1 h2⟩

/-- **The specialDenom core over `K₀`.** A `K₀`-log form regular at `t = 0` (coefficients through
`k ⊂ RatFunc k`) has a `K₀`-log-form value there (V0–V3; `ι`'s image constant). -/
theorem ev0_k0log {K₀ : Type*} [Field K₀] (ι : K₀ →+* k) (hι : ∀ c, (ι c)′ = 0) (η₀ : k)
    (hη : ¬ IsLogDerivRadical η₀) (hη₀ : IsK₀LogForm ι η₀) (u : RatFunc k)
    (hu : letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩;
      IsK₀LogForm ((algebraMap k (RatFunc k)).comp ι) u) (h0 : 0 ≤ ordT u) :
    IsK₀LogForm ι (ev0 u) := by
  letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩
  obtain ⟨c, hs, h0s, rfl⟩ := hu
  set ι' := (algebraMap k (RatFunc k)).comp ι
  -- the log terms: regular at 0, with a `K₀`-log-form value
  have hL : ∀ l : List (K₀ × RatFunc k), (∀ p ∈ l, p.2 ≠ 0) →
      0 ≤ ordT (l.map fun p => ι' p.1 * (p.2′ / p.2)).sum ∧
      IsK₀LogForm ι (ev0 (l.map fun p => ι' p.1 * (p.2′ / p.2)).sum) := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨by simp [ordT], ⟨0, [], by simp, ?_⟩⟩
      simp [ev0]
    | cons p l ih =>
      obtain ⟨hr, hq⟩ := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      obtain ⟨h1, h2⟩ := ev0_logDerivK ι η₀ hη₀ p.2 (hl p List.mem_cons_self)
      obtain ⟨h3, h4⟩ := ev0_cmul (ι p.1) _ h1
      simp only [List.map_cons, List.sum_cons]
      rw [show p.2′ = (Δ (C η₀ * X)) p.2 from rfl,
        show ι' p.1 = algebraMap k (RatFunc k) (ι p.1) from rfl]
      obtain ⟨h5, h6⟩ := ev0_add _ _ h3 hr
      refine ⟨h5, ?_⟩
      rw [h6, h4]
      exact (h2.smul hι p.1).add hq
  obtain ⟨hLr, hLq⟩ := hL hs h0s
  set L := (hs.map fun p => ι' p.1 * (p.2′ / p.2)).sum
  -- `Dc = u − L` is regular, hence so is `c`
  obtain ⟨hnr, hnv⟩ := ev0_qsmul (-1) L hLr
  have hcD : 0 ≤ ordT c′ := by
    have := (ev0_add (c′ + L) _ h0 hnr).1
    simpa using this
  have hc : 0 ≤ ordT c := ordT_nonneg_of_deriv η₀ hη c hcD
  obtain ⟨-, hsum⟩ := ev0_add c′ L hcD hLr
  rw [hsum, show c′ = (Δ (C η₀ * X)) c from rfl, ev0_deriv η₀ c hc]
  exact (IsK₀LogForm.deriv _).add hLq

/-- **The specialDenom core** (K1, ℚ; the instance `ι = algebraMap ℚ k` of `ev0_k0log`). -/
theorem ev0_qlog (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hη₀ : IsQLogForm η₀) (u : RatFunc k)
    (hu : letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩; IsQLogForm u) (h0 : 0 ≤ ordT u) :
    IsQLogForm (ev0 u) := by
  letI : Differential (RatFunc k) := ⟨Δ (C η₀ * X)⟩
  refine (isK₀LogForm_ofQ _).1 (ev0_k0log (algebraMap ℚ k) (fun c => deriv_ratCast c) η₀ hη
    ((isK₀LogForm_ofQ η₀).2 hη₀) u ?_ h0)
  exact (isK₀LogForm_ofQ' _ u).2 hu

end Model
/-! ## Part 3: the bridge to `rdeExp`'s `α₁ = alphaSDX a b` -/

section Bridge
open Polynomial Risch.Exp Risch.Run
local notation "τ" => CompPoly.CPolynomial.toPoly

set_option maxHeartbeats 2000000 in
/-- **K2-B.** The special-denominator question's `α` (as `rdeExp` computes it from `f`, the weak
normalization `q₀` and the normal denominator `dn·h`) has ℚ-log form when `f` does. No check
hypotheses: if `a(0) = 0` the executable `α` is `0`. -/
theorem qlog_alphaSDX {n : ℕ} (T' : Tower n) (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (q₀ dn h : Poly (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    let tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X
    let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
    let b : Frac (Lvl n) := ofP (dn * h) * fb - ofP (dn * Poly.polyDM tp h)
    decide (b ≠ 0 ∧ ordTX b = 0) = true → IsQLogForm (alphaSDX (dn * h) b) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro tp fb b hask
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  set η₀ := T'.D b0
  letI dR : Differential (RatFunc (Lvl n)) := ⟨monomialDerivation (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (C η₀ * X))⟩
  have hD : ∀ y : Frac (Lvl n), Frac.toRF (Frac.derivation tp y) = (Frac.toRF y)′ :=
    fun y => toRF_derivX η₀ y
  have hDP : ∀ p : Poly (Lvl n), Frac.toRF (ofP (Poly.polyDM tp p)) = (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ p))′ := by
    intro p
    rw [toRF_ofP, Poly.toPoly_polyDM, toPoly_tpX]
    exact (monomialDerivation_algebraMap_eq_implicitDeriv (C η₀ * X) (τ p)).symm
  -- `f` in the model
  have hf' : @IsQLogForm (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ (ofL f) := hf
  have hF : IsQLogForm (Frac.toRF (ofL f)) :=
    @IsQLogForm.map (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ _ _ _ (Frac.toRFHom) (fun y => hD y) _ hf'
  -- `fb` in the model
  have hFB : IsQLogForm (Frac.toRF fb) := by
    show IsQLogForm (Frac.toRFHom fb)
    simp only [fb, map_sub, map_div₀]
    show IsQLogForm (Frac.toRF (ofL f) - Frac.toRF (ofP (Poly.polyDM tp q₀)) / Frac.toRF (ofP q₀))
    rw [hDP, toRF_ofP]
    by_cases hq : algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ q₀) = 0
    · rw [hq, div_zero, sub_zero]; exact hF
    · exact hF.sub_logDeriv hq
  rw [alphaSDX_eq]
  unfold alphaSD
  by_cases ha : (τ (dn * h)).eval 0 = 0
  · rw [ha, div_zero]; simpa using IsQLogForm.deriv (0 : Lvl n)
  have hdn : (τ dn).eval 0 ≠ 0 := by
    intro h0; apply ha; rw [CompPoly.CPolynomial.toPoly_mul, Polynomial.eval_mul, h0, zero_mul]
  have hh : (τ h).eval 0 ≠ 0 := by
    intro h0; apply ha; rw [CompPoly.CPolynomial.toPoly_mul, Polynomial.eval_mul, h0, mul_zero]
  have hdn' : algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ dn) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h0 => hdn (by rw [h0, Polynomial.eval_zero]))
  have hh' : algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h0 => hh (by rw [h0, Polynomial.eval_zero]))
  -- `b/a = fb − Dh/h`
  have hba : Frac.toRF b / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ (dn * h)) = Frac.toRF fb - (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h))′ / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h) := by
    have hR : ∀ x : Frac (Lvl n), Frac.toRFHom x = Frac.toRF x := fun _ => rfl
    rw [show Frac.toRF b = Frac.toRFHom (ofP (dn * h) * fb - ofP (dn * Poly.polyDM tp h)) from rfl,
      map_sub, map_mul]
    simp only [hR]
    rw [toRF_ofP, toRF_ofP, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_mul,
      Poly.toPoly_polyDM, toPoly_tpX, map_mul, map_mul,
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
    show _ = _ - monomialDerivation (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (C η₀ * X)) (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h)) / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h)
    field_simp
    ring
  -- regularity: `ν(b) = 0`, `a(0) ≠ 0`
  have hb0 : 0 ≤ ordT (Frac.toRF b) := by
    have := (of_decide_eq_true hask).2; rw [ordTX_eq] at this; omega
  obtain ⟨hi1, hi2⟩ := ev0_div (1 : (Lvl n)[X]) (τ (dn * h)) ha
  have hir : 0 ≤ ordT (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) 1 / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ (dn * h))) := (reg_iff _).2 hi1
  obtain ⟨hm1, hm2⟩ := ev0_mul _ _ hb0 hir
  have hq : IsQLogForm (ev0 (Frac.toRF b * (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) 1 / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ (dn * h))))) := by
    apply ev0_qlog η₀ hη (IsQLogForm.deriv b0) _ _ hm1
    rw [map_one, mul_one_div, hba]
    exact hFB.sub_logDeriv hh'
  rw [hm2, hi2] at hq
  have := hq.neg
  convert this using 1
  unfold ev0
  simp only [Polynomial.eval_one]
  ring

end Bridge

section L1
open Risch.Exp Risch.Run

theorem qlog_askAt {n : ℕ} (T : Tower n) (b α : Lvl n) (site : Site) (bound : ℤ)
    (inst : Option (Poly (Lvl n) × Poly (Lvl n) × Poly (Lvl n))) :
    (askAt T b α site bound inst).QLog ↔
      (letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm α) := by
  unfold PLDQ.QLog askAt
  simp only
  rw [Tower.prefix_snoc_of_le T (.exp b) n le_rfl, Tower.prefix_self]

end L1

/-! ## Part 5 (K3): the substitution `t ↦ 1/t`, which turns `Dt = η₀·t` into `Dt = −η₀·t` -/

section Sigma
open Polynomial

variable {k : Type} [Field k] [Differential k]

theorem X_inv_not_const : ¬∃ c, (RatFunc.X : RatFunc k)⁻¹ = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h1 : (RatFunc.X : RatFunc k) = RatFunc.C c⁻¹ := by
    rw [map_inv₀, ← hc, inv_inv]
  have := congrArg RatFunc.intDegree h1
  rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
  exact one_ne_zero this

/-- `σ : t ↦ 1/t`. -/
noncomputable def sig : RatFunc k →ₐ[k] RatFunc k := Risch.G0.substRF _ (X_inv_not_const (k := k))

theorem sig_X : sig (RatFunc.X : RatFunc k) = RatFunc.X⁻¹ := Risch.G0.substRF_X _ _

theorem sig_X_inv : sig ((RatFunc.X : RatFunc k)⁻¹) = RatFunc.X := by
  rw [map_inv₀, sig_X, inv_inv]

theorem sig_sig (f : RatFunc k) : sig (sig f) = f := by
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    rw [RatFunc.mk_eq_div, sig, Risch.G0.substRF_div, ← sig, map_div₀,
      ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, sig_X_inv]
    have ha : ∀ r : k[X], aeval (RatFunc.X : RatFunc k) r = algebraMap k[X] (RatFunc k) r := by
      intro r; rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
    rw [ha, ha]

theorem sig_C (c : k) : sig (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c :=
  AlgHom.commutes _ c

/-- The conjugate `σ ∘ Δ ∘ σ` of a derivation, again a derivation. -/
noncomputable def conjD (Δ : @Derivation ℤ (RatFunc k) (RatFunc k) _ _ _
      (Ring.toIntAlgebra (RatFunc k)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc k))) :
    @Derivation ℤ (RatFunc k) (RatFunc k) _ _ _
      (Ring.toIntAlgebra (RatFunc k)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc k)) :=
  @Derivation.mk ℤ (RatFunc k) (RatFunc k) _ _ _
      (Ring.toIntAlgebra (RatFunc k)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc k))
      (AddMonoidHom.mk' (fun f => sig (Δ (sig f))) (by
        intro f g; simp only [map_add])).toIntLinearMap
      (by
        show sig (Δ (sig 1)) = 0
        rw [map_one, Δ.map_one_eq_zero, map_zero])
      (by
        intro f g
        show sig (Δ (sig (f * g))) = f • sig (Δ (sig g)) + g • sig (Δ (sig f))
        rw [map_mul, Δ.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, sig_sig, sig_sig,
          smul_eq_mul, smul_eq_mul])

theorem conjD_apply (Δ : @Derivation ℤ (RatFunc k) (RatFunc k) _ _ _
      (Ring.toIntAlgebra (RatFunc k)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc k))) (f : RatFunc k) :
    conjD Δ f = sig (Δ (sig f)) := rfl

/-- **K3-σ.** `σ ∘ Δ_{η₀·t} ∘ σ = Δ_{−η₀·t}`. -/
theorem conjD_monomial (η₀ : k) :
    conjD (monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X))) =
      monomialDerivation (algebraMap k[X] (RatFunc k) (C (-η₀) * X)) := by
  apply monomialDerivation_unique
  · intro c
    rw [conjD_apply, sig_C, monomialDerivation_algebraMap, sig_C]
  · have hC : ∀ c : k, sig (RatFunc.C c) = RatFunc.C c := by
      intro c; rw [← RatFunc.algebraMap_eq_C]; exact sig_C c
    rw [conjD_apply, sig_X, Derivation.leibniz_inv, monomialDerivation_X, smul_eq_mul]
    simp only [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_neg, map_pow, sig_X_inv,
      sig_X, hC]
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    field_simp

/-- The intertwining: `σ (Δ_{η₀} u) = Δ_{−η₀} (σ u)`. -/
theorem sig_deriv (η₀ : k) (u : RatFunc k) :
    sig (monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X)) u) =
      monomialDerivation (algebraMap k[X] (RatFunc k) (C (-η₀) * X)) (sig u) := by
  rw [← conjD_monomial, conjD_apply, sig_sig]

end Sigma

/-! ## Part 6 (K3): the value at `t = ∞`, through `σ` -/

section Infty
open Polynomial Risch.Exp
variable {k : Type} [Field k] [CharZero k] [Differential k]

local notation "ι" => algebraMap k[X] (RatFunc k)

theorem aeval_X_ι (r : k[X]) : aeval (RatFunc.X : RatFunc k) r = ι r := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem aeval_Xinv (p : k[X]) :
    aeval ((RatFunc.X : RatFunc k)⁻¹) p = ι p.reverse * (RatFunc.X : RatFunc k)⁻¹ ^ p.natDegree := by
  have hX : ((RatFunc.X : RatFunc k)⁻¹) ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  letI := invertibleOfNonzero hX
  have h := Polynomial.eval₂_reverse_mul_pow (algebraMap k (RatFunc k)) ((RatFunc.X : RatFunc k)⁻¹) p
  rw [invOf_eq_inv, inv_inv, ← aeval_def, aeval_X_ι, ← aeval_def] at h
  exact h.symm

/-- `σ(p/q) = rev p / rev q` when `deg p = deg q`. -/
theorem sig_div_rev (p q : k[X]) (hd : p.natDegree = q.natDegree) :
    sig (ι p / ι q) = ι p.reverse / ι q.reverse := by
  rw [sig, Risch.G0.substRF_div, aeval_Xinv, aeval_Xinv, hd]
  have : ((RatFunc.X : RatFunc k)⁻¹) ^ q.natDegree ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
  exact mul_div_mul_right _ _ this

/-- **K3-∞.** For `deg p = deg q`, `σ(p/q)` is regular at `t = 0` with value `lc p / lc q`. -/
theorem ev0_sig (p q : k[X]) (hq : q ≠ 0) (hd : p.natDegree = q.natDegree) :
    0 ≤ ordT (sig (ι p / ι q)) ∧ ev0 (sig (ι p / ι q)) = p.leadingCoeff / q.leadingCoeff := by
  rw [sig_div_rev p q hd]
  have hq0 : q.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hq
  obtain ⟨h1, h2⟩ := ev0_div p.reverse q.reverse hq0
  refine ⟨(reg_iff _).2 h1, ?_⟩
  rw [h2, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_zero_reverse,
    coeff_zero_reverse]

theorem not_radical_neg {η₀ : k} (hη : ¬ IsLogDerivRadical η₀) : ¬ IsLogDerivRadical (-η₀) := by
  rintro ⟨n, v, hn, hv, h⟩
  exact hη ⟨-n, v, neg_ne_zero.mpr hn, hv, by rw [← h]; push_cast; ring⟩

/-- **K3-∞ over `K₀`.** If `F = p/q` (`deg p = deg q`) has `K₀`-log form for `Dt = η₀·t`, then
`lc p / lc q` has `K₀`-log form in `k`. -/
theorem lc_ratio_k0log {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) (hι : ∀ c, (ιK c)′ = 0) (η₀ : k)
    (hη : ¬ IsLogDerivRadical η₀) (hη₀ : IsK₀LogForm ιK η₀)
    (p q : k[X]) (hq : q ≠ 0) (hd : p.natDegree = q.natDegree)
    (hF : letI : Differential (RatFunc k) :=
      ⟨monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X))⟩;
      IsK₀LogForm ((algebraMap k (RatFunc k)).comp ιK) (ι p / ι q)) :
    IsK₀LogForm ιK (p.leadingCoeff / q.leadingCoeff) := by
  obtain ⟨hreg, hval⟩ := ev0_sig p q hq hd
  rw [← hval]
  refine ev0_k0log ιK hι (-η₀) (not_radical_neg hη) hη₀.neg _ ?_ hreg
  have hσ : ((sig (k := k)).toRingHom).comp ((algebraMap k (RatFunc k)).comp ιK) =
      (algebraMap k (RatFunc k)).comp ιK :=
    RingHom.ext fun c => (sig (k := k)).commutes (ιK c)
  have := @IsK₀LogForm.map K₀ _ (RatFunc k) _
    ⟨monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X))⟩ _ _ _
    ⟨monomialDerivation (algebraMap k[X] (RatFunc k) (C (-η₀) * X))⟩
    (sig (k := k)).toRingHom (fun x => sig_deriv η₀ x) _ hF
  rw [hσ] at this
  exact this

/-- **K3-∞Q.** If `F = p/q` (`deg p = deg q`) has ℚ-log form for `Dt = η₀·t`, then
`lc p / lc q` has ℚ-log form in `k` (the instance `ι = algebraMap ℚ k` of `lc_ratio_k0log`). -/
theorem lc_ratio_qlog (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hη₀ : IsQLogForm η₀)
    (p q : k[X]) (hq : q ≠ 0) (hd : p.natDegree = q.natDegree)
    (hF : letI : Differential (RatFunc k) :=
      ⟨monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X))⟩; IsQLogForm (ι p / ι q)) :
    IsQLogForm (p.leadingCoeff / q.leadingCoeff) := by
  letI : Differential (RatFunc k) :=
    ⟨monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X))⟩
  refine (isK₀LogForm_ofQ _).1 (lc_ratio_k0log (algebraMap ℚ k) (fun c => deriv_ratCast c) η₀ hη
    ((isK₀LogForm_ofQ η₀).2 hη₀) p q hq hd ?_)
  exact (isK₀LogForm_ofQ' _ _).2 hF

end Infty

/-! ## Part 7 (K3): the bridge to `rdeExp`'s degree-bound question `α₂ = −lc b′ / lc a′` -/

section BridgeDB
open Polynomial Risch.Exp Risch.Run Risch.Exp.OracleSpec.GD
local notation "τ" => CompPoly.CPolynomial.toPoly

set_option maxHeartbeats 4000000 in
/-- **K3-B2.** The degree-bound question's `α` (computed by `rdeExp` from `f` through the
special-denominator stage) has ℚ-log form when `f` does. -/
theorem qlog_alphaDB {n : ℕ} (T' : Tower n) (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (q₀ dn h : Poly (Lvl n)) (c : Frac (Lvl n)) (ans : ExpLogDerivAns (Lvl n))
    (a' : Poly (Lvl n)) (b' c' : Frac (Lvl n)) (nsd : ℤ) (bP : Poly (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    let tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X
    let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
    let b : Frac (Lvl n) := ofP (dn * h) * fb - ofP (dn * Poly.polyDM tp h)
    specialDenomExpX (T'.D b0) (dn * h) b c ans = some (a', b', c', nsd) →
    asPoly b' = some bP →
    decide (bP ≠ 0 ∧ a'.natDegree = bP.natDegree) = true →
    IsQLogForm (-bP.leadingCoeff / a'.leadingCoeff) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro tp fb b hsd hbP hask
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  set η₀ := T'.D b0
  letI dR : Differential (RatFunc (Lvl n)) :=
    ⟨monomialDerivation (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (C η₀ * X))⟩
  have hD : ∀ y : Frac (Lvl n), Frac.toRF (Frac.derivation tp y) = (Frac.toRF y)′ :=
    fun y => toRF_derivX η₀ y
  have hDP : ∀ p : Poly (Lvl n), Frac.toRF (ofP (Poly.polyDM tp p)) =
      (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ p))′ := by
    intro p
    rw [toRF_ofP, Poly.toPoly_polyDM, toPoly_tpX]
    exact (monomialDerivation_algebraMap_eq_implicitDeriv (C η₀ * X) (τ p)).symm
  have hf' : @IsQLogForm (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ (ofL f) := hf
  have hF : IsQLogForm (Frac.toRF (ofL f)) :=
    @IsQLogForm.map (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ _ _ _ (Frac.toRFHom) (fun y => hD y) _ hf'
  have hFB : IsQLogForm (Frac.toRF fb) := by
    show IsQLogForm (Frac.toRFHom fb)
    simp only [fb, map_sub, map_div₀]
    show IsQLogForm (Frac.toRF (ofL f) - Frac.toRF (ofP (Poly.polyDM tp q₀)) / Frac.toRF (ofP q₀))
    rw [hDP, toRF_ofP]
    by_cases hq : algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ q₀) = 0
    · rw [hq, div_zero, sub_zero]; exact hF
    · exact hF.sub_logDeriv hq
  -- the stage's output
  obtain ⟨N, nn, ha', hb'⟩ : ∃ (N : ℕ) (nn : ℤ), a' = dn * h * CompPoly.CPolynomial.X ^ N ∧
      b' = (b + (nn : Frac (Lvl n)) * ofP (dn * h) * Frac.C η₀) * ofP (CompPoly.CPolynomial.X ^ N) := by
    unfold specialDenomExpX at hsd
    simp only at hsd
    split at hsd
    · simp at hsd
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsd
      exact ⟨_, _, hsd.1.symm, hsd.2.1.symm⟩
  -- the degenerate case `a = 0`
  by_cases ha : τ (dn * h) = 0
  · have : a'.leadingCoeff = 0 := by
      rw [ha', CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_mul, ha,
        zero_mul, Polynomial.leadingCoeff_zero]
    rw [this, div_zero]; simpa using IsQLogForm.deriv (0 : Lvl n)
  have hh : τ h ≠ 0 := by
    intro h0; apply ha; rw [CompPoly.CPolynomial.toPoly_mul, h0, mul_zero]
  have hι : ∀ p : Poly (Lvl n), τ p ≠ 0 → algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ p) ≠ 0 :=
    fun p hp => RatFunc.algebraMap_ne_zero hp
  have hdn : τ dn ≠ 0 := by
    intro h0; apply ha; rw [CompPoly.CPolynomial.toPoly_mul, h0, zero_mul]
  -- `b/a = fb − Dh/h`
  have hba : Frac.toRF b / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ (dn * h)) =
      Frac.toRF fb - (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h))′ /
        algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h) := by
    have hR : ∀ x : Frac (Lvl n), Frac.toRFHom x = Frac.toRF x := fun _ => rfl
    rw [show Frac.toRF b = Frac.toRFHom (ofP (dn * h) * fb - ofP (dn * Poly.polyDM tp h)) from rfl,
      map_sub, map_mul]
    simp only [hR]
    rw [toRF_ofP, toRF_ofP, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_mul,
      Poly.toPoly_polyDM, toPoly_tpX, map_mul, map_mul,
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
    show _ = _ - monomialDerivation (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (C η₀ * X))
      (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h)) / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h)
    have := hι dn hdn
    have := hι h hh
    field_simp
    ring
  -- `b′/a′ = b/a + n·η₀`
  have hXN : algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ (CompPoly.CPolynomial.X ^ N)) ≠ 0 :=
    hι _ (by rw [CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]; exact pow_ne_zero _ X_ne_zero)
  have hratio : algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ bP) / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ a') =
      Frac.toRF b / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ (dn * h)) +
        (nn : RatFunc (Lvl n)) * algebraMap (Lvl n) (RatFunc (Lvl n)) η₀ := by
    rw [← toRF_of_asPoly hbP, hb', ha']
    rw [show Frac.toRF ((b + (nn : Frac (Lvl n)) * ofP (dn * h) * Frac.C η₀) * ofP (CompPoly.CPolynomial.X ^ N))
        = Frac.toRFHom ((b + (nn : Frac (Lvl n)) * ofP (dn * h) * Frac.C η₀) * ofP (CompPoly.CPolynomial.X ^ N)) from rfl]
    simp only [map_mul, map_add, map_intCast, Frac.toRFHom_apply, toRF_ofP, Frac.toRF_C,
      CompPoly.CPolynomial.toPoly_mul, RatFunc.algebraMap_eq_C]
    have := hι dn hdn
    have := hι h hh
    field_simp
  -- assemble
  have hd : (τ bP).natDegree = (τ a').natDegree := by
    have := (of_decide_eq_true hask).2
    rw [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.natDegree_toPoly]; exact this.symm
  have hq : τ a' ≠ 0 := by
    rw [ha', CompPoly.CPolynomial.toPoly_mul]
    exact mul_ne_zero ha (by rw [CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]; exact pow_ne_zero _ X_ne_zero)
  have hQ : IsQLogForm (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ bP) /
      algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ a')) := by
    rw [hratio, hba]
    refine (hFB.sub_logDeriv (hι h hh)).add ?_
    have hc : (algebraMap (Lvl n) (RatFunc (Lvl n)) b0)′ = algebraMap (Lvl n) (RatFunc (Lvl n)) η₀ :=
      monomialDerivation_algebraMap _ b0
    have := (IsQLogForm.deriv (algebraMap (Lvl n) (RatFunc (Lvl n)) b0)).qsmul (nn : ℚ)
    rw [hc] at this
    simpa using this
  have := (lc_ratio_qlog η₀ hη (IsQLogForm.deriv b0) (τ bP) (τ a') hq hd hQ).neg
  rw [CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.leadingCoeff_toPoly, neg_div]
  exact this

set_option maxHeartbeats 4000000 in
/-- **K3-R.** The SPDE entry ratio `bP/a′` (after the special-denominator stage) has ℚ-log form in
the model `k(t)` when `f` does (for `a = 0` it is `0`). -/
theorem qlog_ratioDB {n : ℕ} (T' : Tower n) (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (q₀ dn h : Poly (Lvl n)) (c : Frac (Lvl n)) (ans : ExpLogDerivAns (Lvl n))
    (a' : Poly (Lvl n)) (b' c' : Frac (Lvl n)) (nsd : ℤ) (bP : Poly (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    let tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X
    let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
    let b : Frac (Lvl n) := ofP (dn * h) * fb - ofP (dn * Poly.polyDM tp h)
    specialDenomExpX (T'.D b0) (dn * h) b c ans = some (a', b', c', nsd) →
    asPoly b' = some bP →
    @IsQLogForm (RatFunc (Lvl n)) _
      ⟨monomialDerivation (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (C (T'.D b0) * X))⟩
      (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ bP) / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ a')) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  intro tp fb b hsd hbP
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  set η₀ := T'.D b0
  letI dR : Differential (RatFunc (Lvl n)) :=
    ⟨monomialDerivation (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (C η₀ * X))⟩
  have hD : ∀ y : Frac (Lvl n), Frac.toRF (Frac.derivation tp y) = (Frac.toRF y)′ :=
    fun y => toRF_derivX η₀ y
  have hDP : ∀ p : Poly (Lvl n), Frac.toRF (ofP (Poly.polyDM tp p)) =
      (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ p))′ := by
    intro p
    rw [toRF_ofP, Poly.toPoly_polyDM, toPoly_tpX]
    exact (monomialDerivation_algebraMap_eq_implicitDeriv (C η₀ * X) (τ p)).symm
  have hf' : @IsQLogForm (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ (ofL f) := hf
  have hF : IsQLogForm (Frac.toRF (ofL f)) :=
    @IsQLogForm.map (Frac (Lvl n)) _ ⟨Frac.derivation tp⟩ _ _ _ (Frac.toRFHom) (fun y => hD y) _ hf'
  have hFB : IsQLogForm (Frac.toRF fb) := by
    show IsQLogForm (Frac.toRFHom fb)
    simp only [fb, map_sub, map_div₀]
    show IsQLogForm (Frac.toRF (ofL f) - Frac.toRF (ofP (Poly.polyDM tp q₀)) / Frac.toRF (ofP q₀))
    rw [hDP, toRF_ofP]
    by_cases hq : algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ q₀) = 0
    · rw [hq, div_zero, sub_zero]; exact hF
    · exact hF.sub_logDeriv hq
  -- the stage's output
  obtain ⟨N, nn, ha', hb'⟩ : ∃ (N : ℕ) (nn : ℤ), a' = dn * h * CompPoly.CPolynomial.X ^ N ∧
      b' = (b + (nn : Frac (Lvl n)) * ofP (dn * h) * Frac.C η₀) * ofP (CompPoly.CPolynomial.X ^ N) := by
    unfold specialDenomExpX at hsd
    simp only at hsd
    split at hsd
    · simp at hsd
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsd
      exact ⟨_, _, hsd.1.symm, hsd.2.1.symm⟩
  -- the degenerate case `a = 0`
  by_cases ha : τ (dn * h) = 0
  · have : τ a' = 0 := by rw [ha', CompPoly.CPolynomial.toPoly_mul, ha, zero_mul]
    rw [this, map_zero, div_zero]; simpa using IsQLogForm.deriv (0 : RatFunc (Lvl n))
  have hh : τ h ≠ 0 := by
    intro h0; apply ha; rw [CompPoly.CPolynomial.toPoly_mul, h0, mul_zero]
  have hι : ∀ p : Poly (Lvl n), τ p ≠ 0 → algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ p) ≠ 0 :=
    fun p hp => RatFunc.algebraMap_ne_zero hp
  have hdn : τ dn ≠ 0 := by
    intro h0; apply ha; rw [CompPoly.CPolynomial.toPoly_mul, h0, zero_mul]
  -- `b/a = fb − Dh/h`
  have hba : Frac.toRF b / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ (dn * h)) =
      Frac.toRF fb - (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h))′ /
        algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h) := by
    have hR : ∀ x : Frac (Lvl n), Frac.toRFHom x = Frac.toRF x := fun _ => rfl
    rw [show Frac.toRF b = Frac.toRFHom (ofP (dn * h) * fb - ofP (dn * Poly.polyDM tp h)) from rfl,
      map_sub, map_mul]
    simp only [hR]
    rw [toRF_ofP, toRF_ofP, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_mul,
      Poly.toPoly_polyDM, toPoly_tpX, map_mul, map_mul,
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
    show _ = _ - monomialDerivation (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (C η₀ * X))
      (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h)) / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ h)
    have := hι dn hdn
    have := hι h hh
    field_simp
    ring
  -- `b′/a′ = b/a + n·η₀`
  have hXN : algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ (CompPoly.CPolynomial.X ^ N)) ≠ 0 :=
    hι _ (by rw [CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]; exact pow_ne_zero _ X_ne_zero)
  have hratio : algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ bP) / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ a') =
      Frac.toRF b / algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (τ (dn * h)) +
        (nn : RatFunc (Lvl n)) * algebraMap (Lvl n) (RatFunc (Lvl n)) η₀ := by
    rw [← toRF_of_asPoly hbP, hb', ha']
    rw [show Frac.toRF ((b + (nn : Frac (Lvl n)) * ofP (dn * h) * Frac.C η₀) * ofP (CompPoly.CPolynomial.X ^ N))
        = Frac.toRFHom ((b + (nn : Frac (Lvl n)) * ofP (dn * h) * Frac.C η₀) * ofP (CompPoly.CPolynomial.X ^ N)) from rfl]
    simp only [map_mul, map_add, map_intCast, Frac.toRFHom_apply, toRF_ofP, Frac.toRF_C,
      CompPoly.CPolynomial.toPoly_mul, RatFunc.algebraMap_eq_C]
    have := hι dn hdn
    have := hι h hh
    field_simp
  rw [hratio, hba]
  refine (hFB.sub_logDeriv (hι h hh)).add ?_
  have hc : (algebraMap (Lvl n) (RatFunc (Lvl n)) b0)′ = algebraMap (Lvl n) (RatFunc (Lvl n)) η₀ :=
    monomialDerivation_algebraMap _ b0
  have := (IsQLogForm.deriv (algebraMap (Lvl n) (RatFunc (Lvl n)) b0)).qsmul (nn : ℚ)
  rw [hc] at this
  simpa using this

end BridgeDB

/-! ## Part 8 (K3): SPDE with an invariant on `(a, b)` -/

section SpdeInv
open Risch.Exp Risch.Run

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q' : Type} (P' : Q' → Prop)

/-- **K3-SPDE.** `spdeLoop_Q` with an invariant `I` on `(a, b)`, preserved by the recursive step,
and a property `J` of the terminal call's `b`. -/
theorem spdeLoop_inv (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q')
    (I : Poly K → Poly K → Prop) (J : Poly K → Prop)
    (hrec : ∀ a b c, I a b → (spdeWit a b c).check a b c = true →
      (spdeWit a b c).g.qa.natDegree ≠ 0 →
      I (spdeWit a b c).g.qa ((spdeWit a b c).g.qb + Poly.polyDM tp (spdeWit a b c).g.qa))
    (hterm : ∀ a b c, I a b → (spdeWit a b c).check a b c = true →
      (spdeWit a b c).g.qa.natDegree = 0 →
      J (CompPoly.CPolynomial.C ((spdeWit a b c).g.qa.coeff 0)⁻¹ * (spdeWit a b c).g.qb))
    (ht : ∀ b c m, J b → AllS P' (term b c m)) :
    ∀ fuel a b c n, I a b → AllS P' (spdeLoop tp term fuel a b c n)
  | 0, a, b, c, n, _, qs, h => by simp [spdeLoop] at h
  | fuel + 1, a, b, c, n, hI, qs, h => by
    unfold spdeLoop at h
    dsimp only at h
    split_ifs at h
    all_goals first
      | (simp at h; done)
      | (exact ht _ _ _ (hterm a b c hI
          (by simpa using ‹¬(!SpdeEvX.check a b c (spdeWit a b c)) = true›)
          ‹(spdeWit a b c).g.qa.natDegree = 0›) _ h)
      | (split at h <;> first
         | exact SolOutU.noConfusion h
         | (simp at h; done)
         | exact spdeLoop_inv tp term I J hrec hterm ht fuel _ _ _ _
             (hrec a b c hI (by simpa using ‹¬(!SpdeEvX.check a b c (spdeWit a b c)) = true›)
               ‹¬(spdeWit a b c).g.qa.natDegree = 0›) _ h)

end SpdeInv

/-! ## Part 9 (K3): the SPDE invariant in the model, and the cancel question's `β` -/

section CancelInv
open Polynomial Risch.Exp Risch.Run
local notation "τ" => CompPoly.CPolynomial.toPoly
variable {k : Type} [Field k] [DecidableEq k] [CharZero k] [Differential k]
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- The invariant: `b/a` has ℚ-log form for `Dt = η₀·t` (trivial when `a = 0`). -/
def RatQ (η₀ : k) (a b : Poly k) : Prop :=
  @IsQLogForm (RatFunc k) _ ⟨monomialDerivation (ι (C η₀ * X))⟩ (ι (τ b) / ι (τ a))

/-- The terminal property: `b` has ℚ-log form for `Dt = η₀·t`. -/
def PolQ (η₀ : k) (b : Poly k) : Prop :=
  @IsQLogForm (RatFunc k) _ ⟨monomialDerivation (ι (C η₀ * X))⟩ (ι (τ b))

theorem gcd_parts {a b c : Poly k} {e : SpdeEvX k} (h : e.check a b c = true) :
    a = e.g.g * e.g.qa ∧ b = e.g.g * e.g.qb := by
  simp only [SpdeEvX.check, GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩

theorem qa_zero_of_a_zero {a b c : Poly k} (ha : τ a = 0) : τ (spdeWit a b c).g.qa = 0 := by
  show τ (CompPoly.CPolynomial.divR a _) = 0
  rw [toPoly_divR, ha, EuclideanDomain.zero_div]

theorem ratio_cancel {a b c : Poly k} (h : (spdeWit a b c).check a b c = true)
    (hqa : τ (spdeWit a b c).g.qa ≠ 0) :
    ι (τ b) / ι (τ a) = ι (τ (spdeWit a b c).g.qb) / ι (τ (spdeWit a b c).g.qa) := by
  have hg : τ (spdeWit a b c).g.g ≠ 0 := by
    intro hg0; apply hqa
    have : τ a = 0 := by rw [(gcd_parts h).1, CompPoly.CPolynomial.toPoly_mul, hg0, zero_mul]
    exact qa_zero_of_a_zero this
  obtain ⟨ha, hb⟩ := gcd_parts h
  generalize spdeWit a b c = e at ha hb hg ⊢
  rw [ha, hb, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_mul, map_mul, map_mul]
  exact mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hg)

/-- The invariant over `K₀`: `b/a` has `K₀`-log form for `Dt = η₀·t` (trivial when `a = 0`). -/
def RatQK {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) (η₀ : k) (a b : Poly k) : Prop :=
  @IsK₀LogForm K₀ _ (RatFunc k) _ ⟨monomialDerivation (ι (C η₀ * X))⟩
    ((algebraMap k (RatFunc k)).comp ιK) (ι (τ b) / ι (τ a))

/-- The terminal property over `K₀`: `b` has `K₀`-log form for `Dt = η₀·t`. -/
def PolQK {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) (η₀ : k) (b : Poly k) : Prop :=
  @IsK₀LogForm K₀ _ (RatFunc k) _ ⟨monomialDerivation (ι (C η₀ * X))⟩
    ((algebraMap k (RatFunc k)).comp ιK) (ι (τ b))

theorem ratQK_ofQ (η₀ : k) (a b : Poly k) : RatQK (algebraMap ℚ k) η₀ a b ↔ RatQ η₀ a b :=
  @isK₀LogForm_ofQ' (RatFunc k) _ ⟨monomialDerivation (ι (C η₀ * X))⟩ _ _ _

theorem polQK_ofQ (η₀ : k) (b : Poly k) : PolQK (algebraMap ℚ k) η₀ b ↔ PolQ η₀ b :=
  @isK₀LogForm_ofQ' (RatFunc k) _ ⟨monomialDerivation (ι (C η₀ * X))⟩ _ _ _

section K0
variable {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k)

/-- The recursive step keeps `RatQK`. -/
theorem ratQK_step (η₀ : k) (a b c : Poly k) (hI : RatQK ιK η₀ a b)
    (h : (spdeWit a b c).check a b c = true) (hdeg : (spdeWit a b c).g.qa.natDegree ≠ 0) :
    RatQK ιK η₀ (spdeWit a b c).g.qa
      ((spdeWit a b c).g.qb + Poly.polyDM (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)
        (spdeWit a b c).g.qa) := by
  letI : Differential (RatFunc k) := ⟨monomialDerivation (ι (C η₀ * X))⟩
  have hqa : τ (spdeWit a b c).g.qa ≠ 0 := by
    intro h0; apply hdeg; rw [CompPoly.CPolynomial.natDegree_toPoly, h0, natDegree_zero]
  have hqa' : ι (τ (spdeWit a b c).g.qa) ≠ 0 := RatFunc.algebraMap_ne_zero hqa
  unfold RatQK at hI ⊢
  rw [ratio_cancel h hqa] at hI
  rw [CompPoly.CPolynomial.toPoly_add, map_add, Poly.toPoly_polyDM, toPoly_tpX, add_div,
    ← monomialDerivation_algebraMap_eq_implicitDeriv]
  have := hI.add (IsK₀LogForm.logDeriv (1 : K₀) hqa' :
    IsK₀LogForm ((algebraMap k (RatFunc k)).comp ιK) _)
  rw [map_one, one_mul] at this
  exact this

/-- The terminal call's `b` has `PolQK`. -/
theorem polQK_term (η₀ : k) (a b c : Poly k) (hI : RatQK ιK η₀ a b)
    (h : (spdeWit a b c).check a b c = true) (hdeg : (spdeWit a b c).g.qa.natDegree = 0) :
    PolQK ιK η₀ (CompPoly.CPolynomial.C ((spdeWit a b c).g.qa.coeff 0)⁻¹ * (spdeWit a b c).g.qb) := by
  letI : Differential (RatFunc k) := ⟨monomialDerivation (ι (C η₀ * X))⟩
  unfold PolQK
  set qa := (spdeWit a b c).g.qa
  have hC : τ qa = Polynomial.C (qa.coeff 0) := by
    rw [CompPoly.CPolynomial.natDegree_toPoly] at hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, CompPoly.CPolynomial.coeff_toPoly]
  have e : ι (τ (CompPoly.CPolynomial.C (qa.coeff 0)⁻¹ * (spdeWit a b c).g.qb)) =
      ι (τ (spdeWit a b c).g.qb) / ι (Polynomial.C (qa.coeff 0)) := by
    rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly, map_mul,
      RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_inv₀, div_eq_inv_mul]
  rw [e]
  by_cases hv : qa.coeff 0 = 0
  · rw [hv, Polynomial.C_0, map_zero, div_zero]
    simpa using (IsK₀LogForm.deriv (0 : RatFunc k) :
      IsK₀LogForm ((algebraMap k (RatFunc k)).comp ιK) _)
  have hqa : τ qa ≠ 0 := by rw [hC]; exact Polynomial.C_ne_zero.mpr hv
  unfold RatQK at hI
  rw [ratio_cancel h hqa, hC] at hI
  exact hI

/-- **K3-β over `K₀`.** The cancel question's `β = b(0)`, for a degree-0 `b` with `PolQK`, has
`K₀`-log form in `k`. -/
theorem k0log_beta (hι : ∀ c, (ιK c)′ = 0) (η₀ : k) (hη : ¬ IsLogDerivRadical η₀)
    (hη₀ : IsK₀LogForm ιK η₀) (b : Poly k) (hb : PolQK ιK η₀ b) (hdeg : b.natDegree = 0) :
    IsK₀LogForm ιK (b.coeff 0) := by
  have hC : τ b = Polynomial.C (b.coeff 0) := by
    rw [CompPoly.CPolynomial.natDegree_toPoly] at hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, CompPoly.CPolynomial.coeff_toPoly]
  have e : ι (τ b) = ι (τ b) / ι 1 := by rw [map_one, div_one]
  obtain ⟨h1, h2⟩ := ev0_div (τ b) (1 : k[X]) (by simp)
  have hq := ev0_k0log ιK hι η₀ hη hη₀ (ι (τ b) / ι 1) (by rw [← e]; exact hb) ((reg_iff _).2 h1)
  rw [h2, hC, Polynomial.eval_C, Polynomial.eval_one, div_one] at hq
  exact hq

end K0

/-- The recursive step keeps `RatQ` (the instance `ι = algebraMap ℚ k` of `ratQK_step`). -/
theorem ratQ_step (η₀ : k) (a b c : Poly k) (hI : RatQ η₀ a b) (h : (spdeWit a b c).check a b c = true)
    (hdeg : (spdeWit a b c).g.qa.natDegree ≠ 0) :
    RatQ η₀ (spdeWit a b c).g.qa
      ((spdeWit a b c).g.qb + Poly.polyDM (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)
        (spdeWit a b c).g.qa) :=
  (ratQK_ofQ _ _ _).1 (ratQK_step _ η₀ a b c ((ratQK_ofQ _ _ _).2 hI) h hdeg)

/-- The terminal call's `b` has `PolQ` (the instance of `polQK_term`). -/
theorem polQ_term (η₀ : k) (a b c : Poly k) (hI : RatQ η₀ a b) (h : (spdeWit a b c).check a b c = true)
    (hdeg : (spdeWit a b c).g.qa.natDegree = 0) :
    PolQ η₀ (CompPoly.CPolynomial.C ((spdeWit a b c).g.qa.coeff 0)⁻¹ * (spdeWit a b c).g.qb) :=
  (polQK_ofQ _ _).1 (polQK_term _ η₀ a b c ((ratQK_ofQ _ _ _).2 hI) h hdeg)

/-- **K3-β.** The cancel question's `β = b(0)`, for a degree-0 `b` with `PolQ`, has ℚ-log form in `k`
(the instance of `k0log_beta`). -/
theorem qlog_beta (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hη₀ : IsQLogForm η₀) (b : Poly k)
    (hb : PolQ η₀ b) (hdeg : b.natDegree = 0) : IsQLogForm (b.coeff 0) :=
  (isK₀LogForm_ofQ _).1 (k0log_beta _ (fun c => deriv_ratCast c) η₀ hη
    ((isK₀LogForm_ofQ η₀).2 hη₀) b ((polQK_ofQ _ _).2 hb) hdeg)

end CancelInv

/-! ## Part 10 (K3): L1–L3 at once, `rdeExp`'s own questions at all three sites -/

section L123
open Polynomial Risch.Exp Risch.Run

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- K3's predicate: a question at the level itself has ℚ-log form (any site). -/
def PA (q : PLDQ (T'.snoc (.exp b0))) : Prop := q.j = n → q.QLog

theorem pa_lift (q₀ : PLDQ T') : PA T' b0 (q₀.lift (.exp b0)) := by
  intro hj; have := q₀.hj; simp [PLDQ.lift] at hj; omega

theorem rdeAns_PA (o : RdeOutX T') : AllQ (PA T' b0) (rdeAns (.exp b0) o) := by
  intro qs h
  cases o <;> simp [rdeAns] at h
  subst h
  intro q hq
  obtain ⟨q₀, -, rfl⟩ := List.mem_map.mp hq
  exact pa_lift T' b0 q₀

theorem derivAns_PA (o : Ans3 (Lvl n) (PLDQ T')) : AllQ (PA T' b0) (derivAns (.exp b0) o) := by
  intro qs h
  cases o <;> simp [derivAns] at h
  subst h
  intro q hq
  obtain ⟨q₀, -, rfl⟩ := List.mem_map.mp hq
  exact pa_lift T' b0 q₀

set_option maxHeartbeats 8000000 in
/-- **K1-L1, L2, L3** (signed-off statements, proved here at once): every question `rdeExp` asks
at its own level, at any of its three sites, has ℚ-log form when `f` does. -/
theorem rdeExp_qlog_all (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, PA T' b0 q := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hη₀ : IsQLogForm (T'.D b0) := IsQLogForm.deriv b0
  have hr' := fun x y => rdeAns_PA T' b0 (rdeBelow x y)
  have hd' := fun x => derivAns_PA T' b0 (derivBelow x)
  have hpend1 : ∀ (q₀ dn hh : Poly (Lvl n)) (B : ℤ) (u : Bool),
      (let tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X
       let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
       let b : Frac (Lvl n) := ofP (dn * hh) * fb - ofP (dn * Poly.polyDM tp hh)
       (decide (b ≠ 0 ∧ ordTX b = 0) && u) = true →
       PA T' b0 (askAt T' b0 (alphaSDX (dn * hh) b) .specialDenom B)) := by
    intro q₀ dn hh B u
    dsimp only
    intro hu _
    rw [qlog_askAt]
    exact qlog_alphaSDX T' b0 hreg f hf q₀ dn hh (Bool.and_eq_true _ _ ▸ hu).1
  have hpend2 : ∀ (q₀ dn hh : Poly (Lvl n)) (c : Frac (Lvl n)) (ans : ExpLogDerivAns (Lvl n))
      (a' : Poly (Lvl n)) (b' c' : Frac (Lvl n)) (nsd : ℤ) (bP : Poly (Lvl n)) (B : ℤ) inst (u : Bool),
      (let tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X
       let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
       let b : Frac (Lvl n) := ofP (dn * hh) * fb - ofP (dn * Poly.polyDM tp hh)
       specialDenomExpX (T'.D b0) (dn * hh) b c ans = some (a', b', c', nsd) →
       asPoly b' = some bP →
       (decide (bP ≠ 0 ∧ a'.natDegree = bP.natDegree) && u) = true →
       PA T' b0 (askAt T' b0 (-bP.leadingCoeff / a'.leadingCoeff) .degreeBound B inst)) := by
    intro q₀ dn hh c ans a' b' c' nsd bP B inst u
    dsimp only
    intro hsd hbP hu _
    rw [qlog_askAt]
    exact qlog_alphaDB T' b0 hreg f hf q₀ dn hh c ans a' b' c' nsd bP hsd hbP
      (Bool.and_eq_true _ _ ▸ hu).1
  have hcan : ∀ (b : Poly (Lvl n)) (m : ℤ), PolQ (T'.D b0) b → b.natDegree = 0 →
      PA T' b0 (askAt T' b0 (b.coeff 0) .cancel m) := by
    intro b m hb hdeg _
    rw [qlog_askAt]
    exact qlog_beta (T'.D b0) hη hη₀ b hb hdeg
  unfold rdeExp at h
  iterate 30 (all_goals (try cq_step h))
  all_goals
    cases h
    rename_i hfin
    refine finishWith_Q (PA T' b0) _ ?_ _ ?_ _ hfin
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      all_goals
        simp +zetaDelta only at hq
        first
          | exact (List.not_mem_nil hq).elim
          | (rw [List.mem_singleton] at hq; subst hq; exact hpend1 _ _ _ _ _ ‹_›)
          | (rw [List.mem_singleton] at hq; subst hq
             exact hpend2 _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_›)
    refine spdeLoop_inv (PA T' b0) _ _ (RatQ (T'.D b0)) (PolQ (T'.D b0))
      (fun a b c hI hc hd => ratQ_step (T'.D b0) a b c hI hc hd)
      (fun a b c hI hc hd => polQ_term (T'.D b0) a b c hI hc hd) ?_ _ _ _ _ _
      (qlog_ratioDB T' b0 hreg f hf _ _ _ _ _ _ _ _ _ _ ‹_› ‹_›)
    intro b c m hJ qs hq
    try simp +zetaDelta only at hq
  iterate 12 (all_goals (try cq_step hq))
  all_goals first
    | exact cancelExpZeroX_Q (PA T' b0) _ _ _ _ _ hr' hd' _ hq
    | (refine cancelExpStageX_Q (PA T' b0) _ _ _ _ ?_ _ _ _ _
        (intExpX_Q (PA T' b0) _ _ _ _ _ _ _ _ hr' hd') hr' _ hq
       intro _; exact hcan _ _ hJ ‹_›)
    | (refine cancelExpStageX_Q (PA T' b0) _ _ _ _ ?_ _ _ _ _ (by intro qs h; cases h) hr' _ hq
       intro _; exact hcan _ _ hJ ‹_›)

end L123

section L123'
open Risch.Exp Risch.Run
variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- **K1-L1. specialDenom** (P11a driver `rdeExp`, p.190): its own questions (`q.j = n`) at the
special-denominator site. -/
theorem rdeExp_qlog_specialDenom (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, q.j = n → q.site = .specialDenom → q.QLog :=
  fun q hq hj _ => rdeExp_qlog_all T' b0 hreg orc rdeBelow derivBelow f g hf qs h q hq hj

/-- **K1-L2. degreeBound** (`rdeExp`, p.200). -/
theorem rdeExp_qlog_degreeBound (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, q.j = n → q.site = .degreeBound → q.QLog :=
  fun q hq hj _ => rdeExp_qlog_all T' b0 hreg orc rdeBelow derivBelow f g hf qs h q hq hj

/-- **K1-L3. cancel** (`rdeExp`, p.213; covers the `b = 0` branch `cancelExpZeroX`, which asks
no question at level `n` itself: its questions are lifts, `q.j < n`). -/
theorem rdeExp_qlog_cancel (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, q.j = n → q.site = .cancel → q.QLog :=
  fun q hq hj _ => rdeExp_qlog_all T' b0 hreg orc rdeBelow derivBelow f g hf qs h q hq hj

end L123'

end Risch.QLog
