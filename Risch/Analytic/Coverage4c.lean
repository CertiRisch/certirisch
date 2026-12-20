import Risch.C7a.AC4
import Risch.C7a.Run
import Risch.Analytic.Coverage4b
import Risch.Printed.Semantics

/-!
# ADR 0068 AC-4 P3: the interval readings read back to the user's `y` through C7a's forms

Frozen draft (§17.9), for sign-off; proofs complete.

- **Form 3** (`p(x)^(k/n)`, `p > 0`, the tool's input reading): on a computed gap of `inpOf3 p` where `a = p.a > 0` at
  the sample, `a > 0` on the whole gap and AC-4's branch is `Y = Q·a^(1/n)` (`Q` the reduced denominator of `a`): the
  user's principal root, scaled. The integrand there is the user's expression's real value wherever it is defined
  (F1's `DefinedAt`), and AC4-RF's real reading holds (P3-3); for `notElementary`, no elementary antiderivative on the
  gap (P3-3N).
- **Forms 1–2** (`r(x, y) where F(x, y) = 0`, `RootOf`): on a gap avoiding the zeros of `a_F` (the leading
  coefficient), through a real root `c` of `F(sample, ·)`, a continuous real branch `y` of `F` with `Y = a_F·y` AC-4's
  branch, and the value of `r(x, y)` as the integrand wherever `r` is defined (`XYDef`), including the zeros of
  `rOfXY`'s denominator, by continuity (P3-12).

The real value at a point is read with `realExpLog`, the exp/log structure on `ℝ` for the zero derivation (a `def`
with a local instance, not a global `Differential ℝ`), so C7a's `toXY_g0_root` names the user's `y` there as
`exp((1/n)·log A(t))`.
-/

noncomputable section

namespace Risch.Analytic.AC4.P3

open Risch Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.Analytic.A8 Risch.Analytic.AC1 Risch.C7a Risch.Sturm Risch.Interval Risch.G0 Risch.GCRoute
open Polynomial Filter Topology
open scoped Differential

/-- **D-P3a.** `a = p.a` at a real point: `P(t)/Q(t)`. -/
def aAt (p : XYProblem) (t : ℝ) : ℝ := (toR p.a.1.num).eval t / (toR p.a.1.den).eval t

/-- **D-P3q.** `Q`, the reduced denominator of `a`, at a real point. -/
def qAt (p : XYProblem) (t : ℝ) : ℝ := (toR p.a.1.den).eval t

/-! ## The real line as an exp/log structure (zero derivation, a local instance) -/

/-- The real structure: `A = ℝ`, `P = (0, ∞)`, `E = exp`, `Lg = log`, for the zero derivation on `ℝ`. -/
def realExpLog : @ExpLog ℝ _ ⟨0⟩ :=
  letI : Differential ℝ := ⟨0⟩
  { A := ⊤
    P := Set.Ioi 0
    E := Real.exp
    Lg := Real.log
    P_ne_zero := fun p hp => ne_of_gt hp
    E_mem := fun a _ => Real.exp_pos a
    Lg_mem := fun _ _ => trivial
    E_add := fun a _ b _ => Real.exp_add a b
    E_Lg := fun p hp => Real.exp_log hp
    Lg_E := fun a _ => Real.log_exp a
    deriv_E := fun a _ => by
      show (0 : Derivation ℤ ℝ ℝ) _ = (0 : Derivation ℤ ℝ ℝ) a * _
      simp }

theorem eval_realExpLog (t : ℝ) (e : Expr) : letI : Differential ℝ := ⟨0⟩; e.eval realExpLog t = realValAt t e := by
  induction e <;> simp_all [Expr.eval, realValAt, realExpLog]

theorem defined_realExpLog (t : ℝ) (e : Expr) (h : (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t) :
    letI : Differential ℝ := ⟨0⟩; e.Defined realExpLog t := by
  induction e with
  | x => trivial
  | rat q => trivial
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | neg a ih => exact ih h
  | inv a ih =>
    refine ⟨ih h.1, ?_⟩
    have := h.2
    rw [Risch.Printed.val_ofExpr] at this
    rw [eval_realExpLog]; exact this
  | zpow a k ih =>
    refine ⟨ih h.1, fun hk => ?_⟩
    rcases h.2 with h0 | h0
    · omega
    · rw [Risch.Printed.val_ofExpr] at h0; rw [eval_realExpLog]; exact h0
  | exp a ih => exact ⟨ih h, trivial⟩
  | log a ih =>
    refine ⟨ih h.1, ?_⟩
    have := h.2
    rw [Risch.Printed.val_ofExpr] at this
    rw [eval_realExpLog]; exact this

/-! ## `ℚ(x)` at a real point, through any representation `p/q` with `q(t) ≠ 0` -/

local notation "ι" => algebraMap ℚ[X] (RatFunc ℚ)
local notation "evR" t => Polynomial.eval₂ (algebraMap ℚ ℝ) t

theorem ratEval_of_eq_div {x : RatFunc ℚ} {p q : ℚ[X]} (hq : q ≠ 0) {t : ℝ} (hqt : (evR t) q ≠ 0)
    (hx : x = ι p / ι q) : (evR t) x.denom ≠ 0 ∧ RatFunc.eval (algebraMap ℚ ℝ) t x = (evR t) p / (evR t) q := by
  obtain ⟨r, hr⟩ : x.denom ∣ q := hx ▸ RatFunc.denom_div_dvd p q
  have hd : (evR t) x.denom ≠ 0 := fun h0 => hqt (by rw [hr, eval₂_mul, h0, zero_mul])
  refine ⟨hd, ?_⟩
  have hιq : ι q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 hq
  have hιd : ι x.denom ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 x.denom_ne_zero
  have hc : x.num * q = p * x.denom := by
    apply RatFunc.algebraMap_injective ℚ
    have h1 : ι x.num = x * ι x.denom := (div_eq_iff hιd).1 (RatFunc.num_div_denom x)
    rw [map_mul, map_mul, h1, hx]
    field_simp
  have he := congrArg (evR t) hc
  simp only [eval₂_mul] at he
  rw [RatFunc.eval, div_eq_div_iff hd hqt]
  linear_combination he

/-- `aAt` is the rational function `a` read at `t`. -/
theorem aAt_eq (p : XYProblem) (t : ℝ) :
    aAt p t = RatFunc.eval (algebraMap ℚ ℝ) t (toR0 p.a) := by
  obtain ⟨h1, h2⟩ := toR0_num_denom p.a
  rw [aAt, RatFunc.eval, h1, h2]
  simp only [toR, Polynomial.eval_map]

/-- **The radicand at a real point.** Where an `exp`/`log`-free expression is defined, its real value is its
rational function's value, through a representation `p/q` with `q(t) ≠ 0`. -/
theorem toLvl0_real (t : ℝ) : ∀ (A : Expr) (v : Lvl 0), toLvl0 (some (Lvl.x 0)) (fun _ => none) A = some v →
    (letI : Differential ℝ := ⟨0⟩; A.Defined realExpLog t) →
    ∃ p q : ℚ[X], q ≠ 0 ∧ (evR t) q ≠ 0 ∧ toR0 v = ι p / ι q ∧ realValAt t A = (evR t) p / (evR t) q := by
  intro A
  induction A with
  | x =>
    intro v h _
    simp only [toLvl0, Option.orElse, Option.some.injEq] at h
    subst h
    refine ⟨Polynomial.X, 1, one_ne_zero, by simp, ?_, by simp [realValAt]⟩
    rw [toR0_x, map_one, div_one, RatFunc.algebraMap_X]
  | rat c =>
    intro v h _
    simp only [toLvl0, Option.orElse, Option.some.injEq] at h
    subst h
    refine ⟨C c, 1, one_ne_zero, by simp, ?_, by simp [realValAt]⟩
    rw [map_ratCast, map_one, div_one, RatFunc.algebraMap_C, RatFunc.C, eq_ratCast]
  | add a b iha ihb =>
    intro v h hd
    simp only [toLvl0, Option.orElse, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    obtain ⟨pa, qa, hqa, hqat, hva, hra⟩ := iha va ha hd.1
    obtain ⟨pb, qb, hqb, hqbt, hvb, hrb⟩ := ihb vb hb hd.2
    refine ⟨pa * qb + pb * qa, qa * qb, mul_ne_zero hqa hqb, by rw [eval₂_mul]; exact mul_ne_zero hqat hqbt, ?_, ?_⟩
    · have h1 : ι qa ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 hqa
      have h2 : ι qb ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 hqb
      rw [map_add, hva, hvb, map_add, map_mul, map_mul, map_mul]
      field_simp
    · simp only [realValAt, hra, hrb, eval₂_add, eval₂_mul]
      field_simp
  | mul a b iha ihb =>
    intro v h hd
    simp only [toLvl0, Option.orElse, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    obtain ⟨pa, qa, hqa, hqat, hva, hra⟩ := iha va ha hd.1
    obtain ⟨pb, qb, hqb, hqbt, hvb, hrb⟩ := ihb vb hb hd.2
    refine ⟨pa * pb, qa * qb, mul_ne_zero hqa hqb, by rw [eval₂_mul]; exact mul_ne_zero hqat hqbt, ?_, ?_⟩
    · rw [map_mul, hva, hvb, map_mul, map_mul]
      field_simp
    · simp only [realValAt, hra, hrb, eval₂_mul]
      field_simp
  | neg a iha =>
    intro v h hd
    simp only [toLvl0, Option.orElse, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    obtain ⟨pa, qa, hqa, hqat, hva, hra⟩ := iha va ha hd
    refine ⟨-pa, qa, hqa, hqat, ?_, ?_⟩
    · rw [map_neg, hva, map_neg, neg_div]
    · simp only [realValAt, hra, eval₂_neg, neg_div]
  | inv a iha =>
    intro v h hd
    simp only [toLvl0, Option.orElse, Bind.bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨va, ha, h⟩ := h
    split_ifs at h with h0
    cases h
    obtain ⟨pa, qa, hqa, hqat, hva, hra⟩ := iha va ha hd.1
    have hv0 : realValAt t a ≠ 0 := by have := hd.2; rwa [eval_realExpLog] at this
    have hpat : (evR t) pa ≠ 0 := fun h' => hv0 (by rw [hra, h', zero_div])
    have hpa : pa ≠ 0 := fun h' => hpat (by rw [h', eval₂_zero])
    refine ⟨qa, pa, hpa, hpat, ?_, ?_⟩
    · rw [map_inv₀, hva, inv_div]
    · simp only [realValAt, hra, inv_div]
  | zpow a k iha =>
    intro v h hd
    simp only [toLvl0, Option.orElse, Bind.bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨va, ha, h⟩ := h
    split_ifs at h with h0
    cases h
    obtain ⟨pa, qa, hqa, hqat, hva, hra⟩ := iha va ha hd.1
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      refine ⟨pa ^ m, qa ^ m, pow_ne_zero _ hqa, by rw [eval₂_pow]; exact pow_ne_zero _ hqat, ?_, ?_⟩
      · rw [zpow_natCast, map_pow, hva, map_pow, map_pow, div_pow]
      · simp only [realValAt, hra, zpow_natCast, eval₂_pow, div_pow]
    · have hv0 : realValAt t a ≠ 0 := by
        have := hd.2 hk; rwa [eval_realExpLog] at this
      have hpat : (evR t) pa ≠ 0 := fun h' => hv0 (by rw [hra, h', zero_div])
      have hpa : pa ≠ 0 := fun h' => hpat (by rw [h', eval₂_zero])
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨k.natAbs, by omega⟩
      subst hm
      refine ⟨qa ^ m, pa ^ m, pow_ne_zero _ hpa, by rw [eval₂_pow]; exact pow_ne_zero _ hpat, ?_, ?_⟩
      · rw [map_zpow₀, hva, zpow_neg, zpow_natCast, map_pow, map_pow, div_pow, inv_div]
      · simp only [realValAt, hra, zpow_neg, zpow_natCast, eval₂_pow, div_pow, inv_div]
  | exp a _ => intro v h _; simp [toLvl0] at h
  | log a _ => intro v h _; simp [toLvl0] at h

/-! ## `fracGC`'s fraction at a real point (its coefficients are polynomials, `fracGC_lifts`) -/

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "evP" t => Polynomial.eval₂RingHom (algebraMap ℚ ℝ) t

theorem wP_w' : wP toR0 [0, 1] = (Polynomial.X : (RatFunc ℚ)[X]) := by
  simp [wP, wGet, Finset.sum_range_succ, Polynomial.monomial_one_one_eq_X]

/-- **`fracGC` at a real point.** With `Q(t) ≠ 0` and `w` any real: where the source is defined at `(t, w/Q(t))`, its
value is `N(t, w)/M(t, w)` with `M(t, w) ≠ 0` (`N`, `M` read through `ℚ[x]`, as lifts of `fracGC`'s `ℚ(x)`-lists). -/
theorem fracGC_real {n : ℕ} {T : Lvl 0} {Qp : PQ} {t : ℝ} (hQ : (evR t) (τ Qp) ≠ 0) (w : ℝ) (θ : ℕ → ℝ) :
    ∀ (f : XYExpr) (N M : WP), XYDef t (w / (evR t) (τ Qp)) θ f → fracGC n T (Frac.ofP Qp) f = some (N, M) →
      ∃ PN PM : ℚ[X][X], wP toR0 N = PN.map ι ∧ wP toR0 M = PM.map ι ∧ PM.eval₂ (evP t) w ≠ 0 ∧
        f.eval t (w / (evR t) (τ Qp)) θ = PN.eval₂ (evP t) w / PM.eval₂ (evP t) w := by
  intro f
  induction f with
  | x =>
    intro N M _ h
    simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Polynomial.C Polynomial.X, 1, ?_, ?_, by simp, by simp [XYExpr.eval]⟩
    · rw [wP_single, toR0_x, Polynomial.map_C, RatFunc.algebraMap_X]
    · rw [wP_single, map_one, Polynomial.map_one, Polynomial.C_1]
  | y =>
    intro N M _ h
    simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Polynomial.X, Polynomial.C (τ Qp), ?_, ?_, by simpa using hQ, by simp [XYExpr.eval]⟩
    · rw [wP_w', Polynomial.map_X]
    · rw [wP_single_ofP, ρ_ofP, Polynomial.map_C]
  | gen i => intro N M _ h; simp [fracGC] at h
  | rat q =>
    intro N M _ h
    simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Polynomial.C (Polynomial.C q), 1, ?_, ?_, by simp, by simp [XYExpr.eval]⟩
    · rw [wP_single, map_ratCast, Polynomial.map_C, RatFunc.algebraMap_C, ← eq_ratCast RatFunc.C]
    · rw [wP_single, map_one, Polynomial.map_one, Polynomial.C_1]
  | add a b iha ihb =>
    intro N M hd h
    rcases ha : fracGC n T (Frac.ofP Qp) a with _ | ⟨na, ma⟩ <;>
      rcases hb : fracGC n T (Frac.ofP Qp) b with _ | ⟨nb, mb⟩ <;> simp [fracGC, ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨Pa, Ma, hPa, hMa, hma, ea⟩ := iha na ma hd.1 ha
    obtain ⟨Pb, Mb, hPb, hMb, hmb, eb⟩ := ihb nb mb hd.2 hb
    refine ⟨Pa * Mb + Pb * Ma, Ma * Mb, ?_, ?_, ?_, ?_⟩
    · rw [wP_wAdd, wP_wMul, wP_wMul, hPa, hPb, hMa, hMb, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
    · rw [wP_wMul, hMa, hMb, Polynomial.map_mul]
    · rw [eval₂_mul]; exact mul_ne_zero hma hmb
    · rw [XYExpr.eval, ea, eb, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]
      field_simp
  | neg a iha =>
    intro N M hd h
    rcases ha : fracGC n T (Frac.ofP Qp) a with _ | ⟨na, ma⟩ <;> simp [fracGC, ha] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨Pa, Ma, hPa, hMa, hma, ea⟩ := iha na ma hd ha
    refine ⟨-Pa, Ma, ?_, hMa, hma, ?_⟩
    · rw [wP_wNeg, hPa, Polynomial.map_neg]
    · rw [XYExpr.eval, ea, eval₂_neg, neg_div]
  | mul a b iha ihb =>
    intro N M hd h
    rcases ha : fracGC n T (Frac.ofP Qp) a with _ | ⟨na, ma⟩ <;>
      rcases hb : fracGC n T (Frac.ofP Qp) b with _ | ⟨nb, mb⟩ <;> simp [fracGC, ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨Pa, Ma, hPa, hMa, hma, ea⟩ := iha na ma hd.1 ha
    obtain ⟨Pb, Mb, hPb, hMb, hmb, eb⟩ := ihb nb mb hd.2 hb
    refine ⟨Pa * Pb, Ma * Mb, ?_, ?_, ?_, ?_⟩
    · rw [wP_wMul, hPa, hPb, Polynomial.map_mul]
    · rw [wP_wMul, hMa, hMb, Polynomial.map_mul]
    · rw [eval₂_mul]; exact mul_ne_zero hma hmb
    · rw [XYExpr.eval, ea, eb, eval₂_mul, eval₂_mul]
      field_simp
  | inv a iha =>
    intro N M hd h
    rcases ha : fracGC n T (Frac.ofP Qp) a with _ | ⟨na, ma⟩
    · simp [fracGC, ha] at h
    cases hz : wZero n T na
    · simp [fracGC, ha, hz] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨Pa, Ma, hPa, hMa, hma, ea⟩ := iha na ma hd.1 ha
      have hna : Pa.eval₂ (evP t) w ≠ 0 := fun h0 => hd.2 (by rw [ea, h0, zero_div])
      exact ⟨Ma, Pa, hMa, hPa, hna, by rw [XYExpr.eval, ea, inv_div]⟩
    · simp [fracGC, ha, hz] at h
  | pow a k iha =>
    intro N M hd h
    rcases ha : fracGC n T (Frac.ofP Qp) a with _ | ⟨na, ma⟩ <;> simp [fracGC, ha] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨Pa, Ma, hPa, hMa, hma, ea⟩ := iha na ma hd ha
    refine ⟨Pa ^ k, Ma ^ k, ?_, ?_, ?_, ?_⟩
    · rw [wP_wPow, hPa, Polynomial.map_pow]
    · rw [wP_wPow, hMa, Polynomial.map_pow]
    · rw [eval₂_pow]; exact pow_ne_zero _ hma
    · rw [XYExpr.eval, ea, eval₂_pow, eval₂_pow, div_pow]

/-! ## Form 3: `p.a` is the radicand's rational function -/

theorem assemble_a {e : Expr} {kind : RouteKind} {n : ℕ} {a : Lvl 0} {atoms : List (Expr × XYExpr)}
    {θ₀ : Option SrcStep} {extra : Option Expr} {p : XYProblem}
    (hp : assemble e kind n a atoms θ₀ extra = some p) : p.a = a := by
  unfold assemble at hp
  simp only [Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨_, _, _, _, rfl⟩ := hp
  rfl

theorem toXY_g0_a {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0) {A : Expr} {m : ℕ}
    (hr : radicand e = some (some (A, m))) : toLvl0 (some (Lvl.x 0)) (fun _ => none) A = some p.a := by
  unfold toXY at hp
  simp only [hr, Bind.bind, Option.bind_some] at hp
  split_ifs at hp
  · simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, hav, hp⟩ := hp
    rw [assemble_a hp]; exact hav
  · simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, hav, hp⟩ := hp
    rw [assemble_kind hp] at hk; cases hk
  · simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨av, hav, hp⟩ := hp
    rw [assemble_kind hp] at hk; cases hk

/-! ## Form 3: the curve and its fibre -/

theorem form3_facts {p : XYProblem} {inp : AlgInput} (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) :
    p.kind = .g0 ∧ 2 ≤ p.n ∧ inp.C = curveOf p := by
  have h1 : p.kind = .g0 ∧ 2 ≤ p.n := by
    unfold inpOf3 at hi
    split_ifs at hi with hc
    · cases hi
    · push Not at hc
      exact ⟨hc.1, by omega⟩
  refine ⟨h1.1, h1.2, ?_⟩
  simp only [checkSrc3, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hn, hl⟩, -⟩ := hs
  rcases hC : inp.C with ⟨n, low⟩
  rw [hC] at hn hl
  simp only at hn hl
  rw [hn, hl]

theorem valid_curveOf {p : XYProblem} (hn : 2 ≤ p.n) : (curveOf p).Valid = true := by
  simp [Curve.Valid, curveOf, hn]
  omega

theorem fibreC_curveOf {p : XYProblem} (hn : 1 ≤ p.n) (z : ℂ) :
    fibreC (curveOf p) z = Polynomial.X ^ p.n - Polynomial.C (polyFn (curveT p) z) := by
  rw [fibreC, curveOf_toPoly p hn]
  simp [polyFn, Polynomial.eval_map]

theorem fibre_curveOf {p : XYProblem} (hn : 1 ≤ p.n) (z y : ℂ) :
    (fibreC (curveOf p) z).eval y = y ^ p.n - polyFn (curveT p) z := by
  rw [fibreC_curveOf hn]; simp

theorem curveT_real (p : XYProblem) (t : ℝ) :
    (toR (curveT p)).eval t = (toR p.a.1.num).eval t * qAt p t ^ (p.n - 1) := by
  rw [(curveOf_spec p).2, qAt]
  simp [toR, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_pow]

theorem not_separable_X_pow {n : ℕ} (hn : 2 ≤ n) : ¬ ((Polynomial.X : ℂ[X]) ^ n).Separable := by
  intro h
  have hu := h.squarefree Polynomial.X (by
    rw [← pow_two]; exact pow_dvd_pow _ hn)
  exact Polynomial.not_isUnit_X hu

/-- On a computed gap of form 3, `T`, `P` and `Q` have no zeros. -/
theorem form3_nonzero {p : XYProblem} {inp : AlgInput} (hn : 2 ≤ p.n) (hC : inp.C = curveOf p)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {t : ℝ} (ht : t ∈ g.set E) : (toR p.a.1.num).eval t ≠ 0 ∧ qAt p t ≠ 0 := by
  have hsep := (ac4Gaps_gap hw hg).2.2.2.1 t ht
  have hT : (toR (curveT p)).eval t ≠ 0 := by
    intro h0
    apply not_separable_X_pow hn
    rw [hC, fibreC_curveOf (by omega), polyFn_real] at hsep
    have h0' : ((CompPoly.CPolynomial.toPoly (curveT p)).map (algebraMap ℚ ℝ)).eval t = 0 := h0
    simpa [h0'] using hsep
  rw [curveT_real] at hT
  exact ⟨left_ne_zero_of_mul hT, fun h => hT (by rw [h, zero_pow (by omega), mul_zero])⟩

/-! ## Form 3: `a > 0` on the gap, and the branch `Q·a^(1/n)` -/

theorem form3_branch {p : XYProblem} {inp : AlgInput} (hn : 2 ≤ p.n) (hC : inp.C = curveOf p)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :
    (∀ t ∈ g.set E, 0 < aAt p t) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ) := by
  obtain ⟨ho, hcn, hs, hsep, -⟩ := ac4Gaps_gap hw hg
  set J := g.set E
  set s : ℝ := ((g.sample : ℚ) : ℝ)
  have hnz : ∀ t ∈ J, (toR p.a.1.num).eval t ≠ 0 ∧ qAt p t ≠ 0 := fun t ht => form3_nonzero hn hC hw hg ht
  have hQc : ContinuousOn (qAt p) J := (Polynomial.continuous _).continuousOn
  have hac : ContinuousOn (aAt p) J :=
    (Polynomial.continuous _).continuousOn.div hQc (fun t ht => (hnz t ht).2)
  have ha0 : ∀ t ∈ J, aAt p t ≠ 0 := fun t ht => div_ne_zero (hnz t ht).1 (hnz t ht).2
  have hapos : ∀ t ∈ J, 0 < aAt p t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨u, hu, hu0⟩ := hcn.intermediate_value ht hs hac ⟨hle, hpos.le⟩
    exact ha0 u hu hu0
  refine ⟨hapos, ?_⟩
  have hnr : (0 : ℝ) < p.n := by exact_mod_cast (show 0 < p.n by omega)
  set Yr : ℝ → ℝ := fun t => qAt p t * aAt p t ^ ((1 : ℝ) / p.n) with hYr
  have hYrn : ∀ t ∈ J, Yr t ^ p.n = (toR (curveT p)).eval t := by
    intro t ht
    have h1 : (aAt p t ^ ((1 : ℝ) / p.n)) ^ p.n = aAt p t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hapos t ht).le, one_div_mul_cancel hnr.ne', Real.rpow_one]
    obtain ⟨k, hk⟩ : ∃ k, p.n = k + 1 := ⟨p.n - 1, by omega⟩
    rw [hYr, mul_pow, h1, curveT_real, aAt, hk, Nat.add_sub_cancel, pow_succ]
    have hq := (hnz t ht).2
    rw [qAt] at hq ⊢
    field_simp
  have hroot : ∀ t ∈ J, (fibreC inp.C t).eval (Yr t : ℂ) = 0 := by
    intro t ht
    rw [hC, fibre_curveOf (by omega), polyFn_real, ← Complex.ofReal_pow, hYrn t ht]
    simp [toR]
  have hv : inp.C.Valid = true := hC ▸ valid_curveOf hn
  obtain ⟨Y, hY, hYs, hre⟩ := real_branch_exists inp hv ho hcn hsep hs (c := Yr s) (hroot s hs)
  refine ⟨Y, hY, hre, ?_⟩
  have hYc : ContinuousOn (fun t : ℝ => Y t) J := fun t ht =>
    ((hY t ht).1.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hYrc : ContinuousOn (fun t : ℝ => (Yr t : ℂ)) J :=
    Complex.continuous_ofReal.comp_continuousOn (hQc.mul (hac.rpow_const fun t ht => Or.inl (ha0 t ht)))
  exact rootOn_unique inp.C hcn hsep hYc hYrc (fun t ht => (hY t ht).2.self_of_nhds) hroot hs hYs

/-! ## Form 3: the integrand is the user's expression's real value where it is defined -/

theorem defined_sub {t : ℝ} {e s : Expr} (hs : s ∈ e.subterms) :
    (letI : Differential ℝ := ⟨0⟩; e.Defined realExpLog t) → (letI : Differential ℝ := ⟨0⟩; s.Defined realExpLog t) := by
  let _ : Differential ℝ := ⟨0⟩
  intro hd
  rw [Expr.defined_iff] at hd ⊢
  intro s' hs'
  apply hd
  rw [Expr.mem_subterms] at hs hs' ⊢
  exact Expr.allSub_trans hs' hs

theorem form3_value {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hapos : ∀ t ∈ g.set E, 0 < aAt p t) {Y : ℂ → ℂ}
    (hYeq : ∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) :
    ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t → (gFn inp Y t).re = realValAt t e := by
  intro t ht hD
  obtain ⟨hk, hn, hC⟩ := form3_facts hi hs
  have hden := (ac4Gaps_gap hw hg).2.2.2.2 t ht
  have hnz := form3_nonzero hn hC hw hg ht
  let _ : Differential ℝ := ⟨0⟩
  have hdef := defined_realExpLog t e hD
  obtain ⟨A, hrad, hAsub, y, θ, hy, ⟨-, -, -, -, hf, -, -⟩, hxyd⟩ := toXY_g0_root e p hp hk realExpLog t hdef
  -- the radicand's value is `a(t)`
  obtain ⟨pa, qa, hqa, hqat, hva, hra⟩ := toLvl0_real t A p.a (toXY_g0_a hp hk hrad) (defined_sub hAsub hdef)
  have hAa : realValAt t A = aAt p t := by
    rw [aAt_eq, (ratEval_of_eq_div hqa hqat hva).2, hra]
  -- so `y = a(t)^(1/n)`
  have hya : y = aAt p t ^ ((1 : ℝ) / p.n) := by
    rw [hy, Real.rpow_def_of_pos (hapos t ht), ← hAa]
    show Real.exp _ = _
    rw [eval_realExpLog]; push_cast; ring_nf; rfl
  -- `fracGC` at `(t, w)`, `w = Q(t)·y`
  obtain ⟨Np, Mp, q, hNM, hq⟩ := checkSrc3_quot hs
  set wv : ℝ := qAt p t * y with hwv
  have hQ : (evR t) (τ p.a.1.den) ≠ 0 := by
    have := hnz.2; rwa [qAt, toR, Polynomial.eval_map] at this
  have hyw : y = wv / (evR t) (τ p.a.1.den) := by
    rw [hwv, qAt, toR, Polynomial.eval_map]; field_simp
  rw [hyw] at hxyd hf
  obtain ⟨PN, PM, hPN, hPM, hPM0, hfv⟩ := fracGC_real (n := p.n) (T := Frac.ofP (curveT p)) hQ wv θ p.src.f _ _
    hxyd hNM
  have e1 : PN = K.toPolyY Np := Polynomial.map_injective _ (RatFunc.algebraMap_injective ℚ)
    (by rw [← hPN]; exact wP_ρ_map Np)
  have e2 : PM = K.toPolyY Mp := Polynomial.map_injective _ (RatFunc.algebraMap_injective ℚ)
    (by rw [← hPM]; exact wP_ρ_map Mp)
  subst e1; subst e2
  -- the source check at `(t, w)`: `num(w)·Mp(w) = den(t)·Np(w)`
  have hyn : y ^ p.n = (τ p.a.1.num).eval₂ (algebraMap ℚ ℝ) t / (τ p.a.1.den).eval₂ (algebraMap ℚ ℝ) t := by
    have hnr : (0 : ℝ) < p.n := by exact_mod_cast (show 0 < p.n by omega)
    rw [hyw, ← hyw, hya, ← Real.rpow_natCast, ← Real.rpow_mul (hapos t ht).le, one_div_mul_cancel hnr.ne',
      Real.rpow_one, aAt, toR, toR, Polynomial.eval_map, Polynomial.eval_map]
  have hwT : wv ^ p.n = (τ (curveT p)).eval₂ (algebraMap ℚ ℝ) t := by
    have h := pow_Qy_eq_T p (by omega) t (y := y) hQ (by rw [hyw, ← hyw]; exact hyn)
    rw [hwv, qAt, toR, Polynomial.eval_map]; exact h
  have hcurve : (curveOf p).toPoly.eval₂ (evP t) wv = 0 := by
    rw [curveOf_toPoly p (by omega)]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, coe_eval₂RingHom]
    rw [hwT, sub_self]
  have hchk := congrArg (fun P => P.eval₂ (evP t) wv) hq
  simp only [eval₂_sub, eval₂_mul, eval₂_C, hcurve, mul_zero] at hchk
  rw [coe_eval₂RingHom] at hchk
  -- the integrand at `t`
  have hdenR : (τ inp.den).eval₂ (algebraMap ℚ ℝ) t ≠ 0 := by
    intro h0; apply hden; rw [polyFn_real]; simp [Polynomial.eval_map, h0]
  have hYt : Y t = (wv : ℂ) := by rw [hYeq t ht, hwv, hya]
  have hg : gFn inp Y t = (((K.toPolyY inp.num).eval₂ (evP t) wv / (τ inp.den).eval₂ (algebraMap ℚ ℝ) t : ℝ) : ℂ) := by
    rw [gFn, hYt, eval_toPolyY]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [polyFn_real, Polynomial.eval_map]
    · rw [polyFn_real, Polynomial.eval_map]
  rw [hg, Complex.ofReal_re, ← eval_realExpLog, ← hf, hfv, div_eq_div_iff hdenR hPM0]
  linear_combination hchk

/-! ## Forms 1–2: continuity of `r(x, y)` along a continuous `y`, where `r` is defined -/

theorem xy_cont {y : ℝ → ℝ} {t : ℝ} (hy : ContinuousAt y t) :
    ∀ r : XYExpr, XYDef t (y t) (fun _ => 0) r →
      ContinuousAt (fun s => r.eval s (y s) (fun _ => 0)) t ∧ ∀ᶠ s in 𝓝 t, XYDef s (y s) (fun _ => 0) r := by
  intro r
  induction r with
  | x => intro _; exact ⟨continuousAt_id, Filter.Eventually.of_forall fun _ => trivial⟩
  | y => intro _; exact ⟨hy, Filter.Eventually.of_forall fun _ => trivial⟩
  | gen i => intro _; exact ⟨continuousAt_const, Filter.Eventually.of_forall fun _ => trivial⟩
  | rat q => intro _; exact ⟨continuousAt_const, Filter.Eventually.of_forall fun _ => trivial⟩
  | add a b iha ihb =>
    intro hd
    obtain ⟨ca, ea⟩ := iha hd.1
    obtain ⟨cb, eb⟩ := ihb hd.2
    exact ⟨ca.add cb, ea.and eb⟩
  | mul a b iha ihb =>
    intro hd
    obtain ⟨ca, ea⟩ := iha hd.1
    obtain ⟨cb, eb⟩ := ihb hd.2
    exact ⟨ca.mul cb, ea.and eb⟩
  | neg a iha =>
    intro hd
    obtain ⟨ca, ea⟩ := iha hd
    exact ⟨ca.neg, ea⟩
  | inv a iha =>
    intro hd
    obtain ⟨ca, ea⟩ := iha hd.1
    exact ⟨ca.inv₀ hd.2, ea.and (ca.eventually_ne hd.2)⟩
  | pow a k iha =>
    intro hd
    obtain ⟨ca, ea⟩ := iha hd
    exact ⟨ca.pow k, ea⟩

/-- A nonzero real polynomial has no zeros near `t`, off `t`. -/
theorem poly_eventually_ne {P : ℝ[X]} (hP : P ≠ 0) (t : ℝ) : ∀ᶠ s in 𝓝[≠] t, P.eval s ≠ 0 := by
  set S : Set ℝ := (P.roots.toFinset : Set ℝ) \ {t}
  have hS : IsClosed S := (P.roots.toFinset.finite_toSet.sdiff).isClosed
  have ht : t ∉ S := fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds (hS.isOpen_compl.mem_nhds ht), self_mem_nhdsWithin] with s hs hst h0
  exact hs ⟨by simp [Polynomial.mem_roots hP, h0], hst⟩

/-! ## Forms 1–2: the curve at a real point -/

/-- **D-P3f.** A list of polynomials in `x` (coefficients in `y`) at a real point and a real `y`. -/
def evalXY (F : List PQ) (t c : ℝ) : ℝ := ((List.range F.length).map fun i => (toR (F.getD i 0)).eval t * c ^ i).sum

theorem evalXY_eq (F : List PQ) (t c : ℝ) : evalXY F t c = (K.toPolyY F).eval₂ (evP t) c := by
  rw [evalXY, eval_toPolyY, lsum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toR, Polynomial.eval_map]

theorem fibre_real (C : Curve) (t r : ℝ) : (fibreC C t).eval (r : ℂ) = ((C.toPoly.eval₂ (evP t) r : ℝ) : ℂ) := by
  rw [eval_fibreC, eval_curve]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyFn_real, Polynomial.eval_map]

theorem eval₂_comp_aX (P : ℚ[X][X]) (a : PQ) (t r : ℝ) :
    (P.comp (Polynomial.C (τ a) * Polynomial.X)).eval₂ (evP t) r = P.eval₂ (evP t) ((evR t) (τ a) * r) := by
  rw [Polynomial.eval₂_comp]
  simp

/-- **P3-12's pointwise core.** At a real point `s` of the gap with `F(s, y) = 0`, `r` defined at `(s, y)` and
`rDen(s) ≠ 0`, the integrand at `Y = a_F(s)·y` is `r(s, y)`. -/
theorem form12_point {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) {s yv : ℝ}
    (hden : (evR s) (τ inp.den) ≠ 0) (haF : (evR s) (τ aF) ≠ 0) (hF : evalXY F s yv = 0)
    (hd : XYDef s yv (fun _ => 0) r) (hrd : (evR s) (τ rDen) ≠ 0) :
    (K.toPolyY inp.num).eval₂ (evP s) ((evR s) (τ aF) * yv) / (evR s) (τ inp.den) = r.eval s yv (fun _ => 0) := by
  obtain ⟨-, -, -, -, -, -, hcv, hsc, q, hq⟩ := monicModel_spec hm
  have hC0 : inp.C.toPoly.eval₂ (evP s) ((evR s) (τ aF) * yv) = 0 := by
    rw [← eval₂_comp_aX, hcv, eval₂_mul, eval₂_C, ← evalXY_eq, hF, mul_zero]
  have hS : (K.toPolyY (scaledNum rNum aF)).eval₂ (evP s) ((evR s) (τ aF) * yv) =
      (evR s) (τ aF) ^ (rNum.length - 1) * (K.toPolyY rNum).eval₂ (evP s) yv := by
    rw [← eval₂_comp_aX, hsc, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow]
  have hchk := congrArg (fun P => P.eval₂ (evP s) ((evR s) (τ aF) * yv)) hq
  simp only [eval₂_sub, eval₂_mul, eval₂_C, hC0, mul_zero, hS] at hchk
  rw [coe_eval₂RingHom, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_pow, eval₂_mul, eval₂_pow] at hchk
  have hFs : ((List.range F.length).map fun i => (τ (F.getD i 0)).eval₂ (algebraMap ℚ ℝ) s * yv ^ i).sum = 0 := by
    rw [← hF, evalXY]; congr 1; refine List.map_congr_left fun i _ => ?_; rw [toR, Polynomial.eval_map]
  rw [rOfXY_value hr s yv _ hFs hd hrd, lsum_range, ← eval_toPolyY, div_eq_div_iff hden hrd]
  have hpow : (evR s) (τ aF) ^ (rNum.length - 1) ≠ 0 := pow_ne_zero _ haF
  apply mul_left_cancel₀ hpow
  linear_combination hchk

theorem evR_toR (P : PQ) (t : ℝ) : (toR P).eval t = (evR t) (τ P) := by rw [toR, Polynomial.eval_map]

/-- The integrand at a point where the branch is real. -/
theorem gFn_real (inp : AlgInput) {Y : ℂ → ℂ} {t u : ℝ} (hYt : Y t = (u : ℂ)) :
    gFn inp Y t = (((K.toPolyY inp.num).eval₂ (evP t) u / (evR t) (τ inp.den) : ℝ) : ℂ) := by
  rw [gFn, hYt, eval_toPolyY]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [polyFn_real, Polynomial.eval_map]
  · rw [polyFn_real, Polynomial.eval_map]

/-! ## The statements -/

/-- **P3-3 (form 3).** -/
theorem real_reading_form3 {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) (a : AlgAntider2) (ha : runC7a inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :
    (∀ t ∈ g.set E, 0 < aAt p t) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧
      (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t →
          (gFn inp Y t).re = realValAt t e) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a := by
  obtain ⟨-, hn, hC⟩ := form3_facts hi hs
  obtain ⟨hapos, Y, hY, hre, hYeq⟩ := form3_branch hn hC hw hg hpos
  obtain ⟨-, F, hF, hθ⟩ := real_interval_gap a (fun Ck L _ _ _ _ _ _ _ R => ha ▸ runC7a_sound inp Ck L R) hw hg hY hre
  exact ⟨hapos, Y, hY, hYeq, F, hF, form3_value hp hi hs hw hg hapos hYeq, fun θ hθ' => (hθ θ hθ').2⟩

/-- **P3-3N (form 3, `notElementary`).** -/
theorem notElementary_form3 {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧
      (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t →
          (gFn inp Y t).re = realValAt t e) ∧
      ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z := by
  obtain ⟨-, hn, hC⟩ := form3_facts hi hs
  obtain ⟨hapos, Y, hY, -, hYeq⟩ := form3_branch hn hC hw hg hpos
  exact ⟨Y, hY, hYeq, form3_value hp hi hs hw hg hapos hYeq,
    notElementary_gap (fun Ck L _ _ _ _ _ _ _ R => ha ▸ runC7a_sound inp Ck L R) hw hg hY⟩

/-- **P3-12's branch and value (forms 1–2).** Through a real root `c` of `F` at a gap's sample: a continuous real `y`
on the gap with `F(t, y t) = 0`, the continued branch `Y = a_F·y` of the monic model (real on the gap), and the
integrand `r(t, y t)` along it wherever `r` is defined. No run answer is used. -/
theorem form12_branch {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) {w : SepWit} {E : PQ} {gs : List Gap}
    (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ}
    (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      ∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0) := by
  obtain ⟨h3, -, -, hC, -, hrDen0, hcv, -, -⟩ := monicModel_spec hm
  obtain ⟨ho, hcn, hs, hsep, hden⟩ := ac4Gaps_gap hw hg
  set J := g.set E
  set s : ℝ := ((g.sample : ℚ) : ℝ)
  have hv : inp.C.Valid = true := by
    rw [hC]; simp [Curve.Valid, monicLow]; omega
  -- `F̃(a·y) = a^(n−1)·F(y)` at a real point
  have hcurve : ∀ t u : ℝ, inp.C.toPoly.eval₂ (evP t) ((toR aF).eval t * u) =
      (toR aF).eval t ^ (F.length - 2) * evalXY F t u := by
    intro t u
    rw [evR_toR, ← eval₂_comp_aX, hcv, eval₂_mul, eval₂_C, evalXY_eq, coe_eval₂RingHom, eval₂_pow]
  have hroot : (fibreC inp.C s).IsRoot (((toR aF).eval s * c : ℝ) : ℂ) := by
    rw [Polynomial.IsRoot, fibre_real, hcurve, hc, mul_zero, Complex.ofReal_zero]
  obtain ⟨Y, hY, hYs, hre⟩ := real_branch_exists inp hv ho hcn hsep hs hroot
  have hYre : ∀ t ∈ J, Y t = ((Y t).re : ℂ) := fun t ht => Complex.ext rfl (by simp [hre t ht])
  set y : ℝ → ℝ := fun t => (Y t).re / (toR aF).eval t with hydef
  have haY : ∀ t ∈ J, (toR aF).eval t * y t = (Y t).re := fun t ht => mul_div_cancel₀ _ (haF t ht)
  have hYc : ContinuousOn (fun t : ℝ => Y t) J := fun t ht =>
    ((hY t ht).1.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hyc : ContinuousOn y J :=
    (Complex.continuous_re.comp_continuousOn hYc).div (Polynomial.continuous _).continuousOn haF
  have hys : y s = c := by
    simp only [hydef, hYs, Complex.ofReal_re]
    exact mul_div_cancel_left₀ c (haF s hs)
  have hyF : ∀ t ∈ J, evalXY F t (y t) = 0 := by
    intro t ht
    have h0 : (fibreC inp.C t).eval (Y t) = 0 := (hY t ht).2.self_of_nhds
    rw [hYre t ht, fibre_real, Complex.ofReal_eq_zero, ← haY t ht, hcurve] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (haF t ht))
  have hYa : ∀ t ∈ J, Y t = (((toR aF).eval t * y t : ℝ) : ℂ) := fun t ht => by rw [haY t ht, ← hYre t ht]
  refine ⟨y, hyc, hys, hyF, Y, hY, hre, hYa, ?_⟩
  -- the value of `r`
  have hdenR : ∀ t ∈ J, (evR t) (τ inp.den) ≠ 0 := fun t ht h0 => hden t ht (by
    rw [polyFn_real, ← toR, evR_toR, h0, Complex.ofReal_zero])
  have key : ∀ u ∈ J, (evR u) (τ rDen) ≠ 0 → XYDef u (y u) (fun _ => 0) r →
      (gFn inp Y u).re = r.eval u (y u) (fun _ => 0) := by
    intro u hu hrd hd
    rw [gFn_real inp (hYa u hu), Complex.ofReal_re, evR_toR]
    exact form12_point hr hm (hdenR u hu) (by rw [← evR_toR]; exact haF u hu) (hyF u hu) hd hrd
  intro t ht hd
  by_cases hrt : (evR t) (τ rDen) = 0
  · -- `rDen(t) = 0`: both sides are continuous at `t` and agree near `t`, off `t`
    obtain ⟨hrc, hev⟩ := xy_cont ((hyc t ht).continuousAt (ho.mem_nhds ht)) r hd
    have hgc : ContinuousAt (fun u : ℝ => (gFn inp Y u).re) t :=
      Complex.continuous_re.continuousAt.comp
        ((gFn_analytic inp (hY t ht).1 (hden t ht)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have hP : toR rDen ≠ 0 := (toR_eq_zero_iff rDen).not.2 hrDen0
    have heq : (fun u : ℝ => (gFn inp Y u).re) =ᶠ[𝓝[≠] t] fun u => r.eval u (y u) (fun _ => 0) := by
      filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds ht), nhdsWithin_le_nhds hev, poly_eventually_ne hP t]
        with u hu hdu hru
      exact key u hu (by rwa [← evR_toR]) hdu
    exact tendsto_nhds_unique (hgc.tendsto.mono_left nhdsWithin_le_nhds)
      ((hrc.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  · exact key t ht hrt hd


/-- **P3-12 (forms 1–2).** -/
theorem real_reading_form12 {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) (a : AlgAntider2)
    (ha : runC7a inp = .integral a) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ}
    (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      ∃ Fn : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt Fn (gFn inp Y t).re t) ∧
        (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (Fn t₂ - realAlgFn a Y θ t₂) - (Fn t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a := by
  obtain ⟨y, hyc, hys, hyF, Y, hY, hre, hYa, hv⟩ := form12_branch hr hm hw hg haF hc
  obtain ⟨-, Fn, hFn, hθ⟩ := real_interval_gap a (fun Ck L _ _ _ _ _ _ _ R => ha ▸ runC7a_sound inp Ck L R) hw hg hY hre
  exact ⟨y, hyc, hys, hyF, Y, hY, hYa, Fn, hFn, hv, fun θ hθ' => (hθ θ hθ').2⟩

/-- **P3-12N (forms 1–2, `notElementary`).** Along the real branch through `c` on a gap, no function elementary on
the gap is an antiderivative of the integrand. -/
theorem notElementary_form12 {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ} (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧
        ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z := by
  obtain ⟨y, hyc, hys, hyF, Y, hY, -, hYa, hv⟩ := form12_branch hr hm hw hg haF hc
  exact ⟨y, hyc, hys, hyF, Y, hY, hYa, hv,
    notElementary_gap (fun Ck L _ _ _ _ _ _ _ R => ha ▸ runC7a_sound inp Ck L R) hw hg hY⟩

end Risch.Analytic.AC4.P3
