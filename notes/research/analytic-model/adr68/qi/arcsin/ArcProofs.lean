import DraftArcsin
import Risch.Analytic.QI.RealNV

/-!
# ADR 0076 §16, draft v2: the proofs (AS-S0, AS-S1′, AS-S2, AS-S3; no `sorry`)
-/

set_option autoImplicit false

namespace Risch.Analytic.ArcG0

/-! ## AS-S0 -/

theorem arcsin_eq_two_arctan {v : ℝ} (hv : |v| < 1) :
    Real.arcsin v = 2 * Real.arctan (v / (1 + Real.sqrt (1 - v ^ 2))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  have ha : Real.arcsin v ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.2 h1, Real.arcsin_lt_pi_div_two.2 h2⟩
  have hs : v = Real.sin (2 * (Real.arcsin v / 2)) := by rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_arcsin h1.le h2.le]
  have hc : Real.sqrt (1 - v ^ 2) = Real.cos (2 * (Real.arcsin v / 2)) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arcsin]
  have hp : 0 < Real.cos (Real.arcsin v / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2, Real.pi_pos]⟩
  have ht : v / (1 + Real.sqrt (1 - v ^ 2)) = Real.tan (Real.arcsin v / 2) := by
    rw [hc]; nth_rewrite 1 [hs]
    rw [Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]; field_simp; ring
  rw [ht, Real.arctan_tan (by linarith [ha.1, Real.pi_pos]) (by linarith [ha.2, Real.pi_pos])]; ring

theorem arccos_eq_two_arctan {v : ℝ} (hv : |v| < 1) :
    Real.arccos v = 2 * Real.arctan (Real.sqrt (1 - v ^ 2) / (1 + v)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  have h0 : 0 < Real.arccos v := Real.arccos_pos.2 h2
  have hpi : Real.arccos v < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi v) fun h => by
    linarith [Real.arccos_eq_pi.1 h]
  have hc : v = Real.cos (2 * (Real.arccos v / 2)) := by rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos h1.le h2.le]
  have hs : Real.sqrt (1 - v ^ 2) = Real.sin (2 * (Real.arccos v / 2)) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_arccos]
  have hp : 0 < Real.cos (Real.arccos v / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : Real.sqrt (1 - v ^ 2) / (1 + v) = Real.tan (Real.arccos v / 2) := by
    rw [hs]; conv_lhs => rw [show (1 : ℝ) + v = 1 + Real.cos (2 * (Real.arccos v / 2)) by rw [← hc]]
    rw [Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]; field_simp; ring
  rw [ht, Real.arctan_tan (by linarith) (by linarith)]; ring

open Risch Risch.Printed

/-- The analytic core of AS-S1′: what is left is the algebra (`checkRight` gives `hinv` off finitely many points). -/
theorem compose_core {f g G σ X : ℝ → ℝ} {x X₁ σ₁ : ℝ} (hσ : HasDerivAt σ σ₁ x) (hX : HasDerivAt X X₁ (σ x))
    (hinv : ∀ᶠ t in nhdsWithin x {x}ᶜ, X (σ t) = t) (hg : g (σ x) = f (X (σ x)) * X₁)
    (hG : HasDerivAt G (g (σ x)) (σ x)) : HasDerivAt (G ∘ σ) (f x) x ∧ X₁ ≠ 0 := by
  have hc := hX.comp x hσ
  have hx : X (σ x) = x := tendsto_nhds_unique
    ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hinv)
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ t in nhds x, (X ∘ σ) t = id t := by
    rw [eventually_nhdsWithin_iff] at hinv
    filter_upwards [hinv] with t ht
    by_cases h : t = x
    · subst h; exact hx
    · exact ht h
  have h1 : X₁ * σ₁ = 1 := hc.unique ((hasDerivAt_id x).congr_of_eventuallyEq hev)
  refine ⟨?_, left_ne_zero_of_mul_eq_one h1⟩
  have := hG.comp x hσ
  rwa [hg, hx, mul_assoc, h1, mul_one] at this


open Filter Topology

/-! ## The bridge: the exact checks read at real points, off finitely many -/

/-- The value of an element of `ℚ(t)` at a real point. -/
noncomputable def ev (t : ℝ) (r : RatFunc ℚ) : ℝ := RatFunc.eval (algebraMap ℚ ℝ) t r

theorem poly_ne {p : Polynomial ℚ} (hp : p ≠ 0) (x : ℝ) :
    ∀ᶠ t in 𝓝[≠] x, Polynomial.eval₂ (algebraMap ℚ ℝ) t p ≠ 0 := by
  have hp' : p.map (algebraMap ℚ ℝ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).2 hp
  have hf : ({t : ℝ | (p.map (algebraMap ℚ ℝ)).IsRoot t} \ {x}).Finite :=
    (Polynomial.finite_setOf_isRoot hp').subset Set.diff_subset
  have hm : ({t : ℝ | (p.map (algebraMap ℚ ℝ)).IsRoot t} \ {x})ᶜ ∈ 𝓝 x := hf.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hm, self_mem_nhdsWithin] with t ht hne h0
  exact ht ⟨by simpa [Polynomial.IsRoot, Polynomial.eval_map] using h0, hne⟩

theorem ev_add (r s : RatFunc ℚ) (x : ℝ) : ∀ᶠ t in 𝓝[≠] x, ev t (r + s) = ev t r + ev t s := by
  filter_upwards [poly_ne (RatFunc.denom_ne_zero r) x, poly_ne (RatFunc.denom_ne_zero s) x] with t h1 h2
  exact RatFunc.eval_add _ _ h1 h2
theorem ev_mul (r s : RatFunc ℚ) (x : ℝ) : ∀ᶠ t in 𝓝[≠] x, ev t (r * s) = ev t r * ev t s := by
  filter_upwards [poly_ne (RatFunc.denom_ne_zero r) x, poly_ne (RatFunc.denom_ne_zero s) x] with t h1 h2
  exact RatFunc.eval_mul _ _ h1 h2
theorem ev_zero (t : ℝ) : ev t 0 = 0 := by simp [ev]
theorem ev_one (t : ℝ) : ev t 1 = 1 := by simp [ev]
theorem ev_neg (r : RatFunc ℚ) (x : ℝ) : ∀ᶠ t in 𝓝[≠] x, ev t (-r) = -ev t r := by
  filter_upwards [ev_add (-r) r x] with t h
  rw [neg_add_cancel, ev_zero] at h; linarith
theorem ev_inv {r : RatFunc ℚ} (hr : r ≠ 0) (x : ℝ) : ∀ᶠ t in 𝓝[≠] x, ev t r ≠ 0 ∧ ev t r⁻¹ = (ev t r)⁻¹ := by
  filter_upwards [ev_mul r r⁻¹ x] with t h
  rw [mul_inv_cancel₀ hr, ev_one] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

theorem toRF_ne {r : RatFn ℚ} (h : (r.num == 0) = false) : r.toRatFunc ≠ 0 := by
  have hn : r.num ≠ 0 := by simpa using h
  rw [RatFn.toRatFunc_def]
  exact div_ne_zero (RatFn.ι_ne_zero hn) (RatFn.ι_ne_zero r.den_ne_zero)

theorem ev_C (t : ℝ) (q : ℚ) : ev t (RatFn.ofPoly (CompPoly.CPolynomial.C q)).toRatFunc = q := by
  rw [RatFn.toRatFunc_ofPoly, CompPoly.CPolynomial.C_toPoly, RatFunc.algebraMap_C, ev, RatFunc.eval_C]; simp
theorem ev_X (t : ℝ) : ev t (RatFn.ofPoly (CompPoly.CPolynomial.X (R := ℚ))).toRatFunc = t := by
  rw [RatFn.toRatFunc_ofPoly, CompPoly.CPolynomial.X_toPoly, RatFunc.algebraMap_X, ev, RatFunc.eval_X]

/-- The value of `a + b·y` at `t`. -/
noncomputable def rd (y : ℝ → ℝ) (t : ℝ) (z : QY) : ℝ := ev t z.a.toRatFunc + ev t z.b.toRatFunc * y t

section QYval
variable {y : ℝ → ℝ} {q : RatFn ℚ} {x : ℝ}

theorem rd_add (u v : QY) : ∀ᶠ t in 𝓝[≠] x, rd y t ⟨u.a + v.a, u.b + v.b⟩ = rd y t u + rd y t v := by
  filter_upwards [ev_add u.a.toRatFunc v.a.toRatFunc x, ev_add u.b.toRatFunc v.b.toRatFunc x] with t h1 h2
  simp only [rd, RatFn.toRatFunc_add, h1, h2]; ring
theorem rd_neg (u : QY) : ∀ᶠ t in 𝓝[≠] x, rd y t ⟨-u.a, -u.b⟩ = -rd y t u := by
  filter_upwards [ev_neg u.a.toRatFunc x, ev_neg u.b.toRatFunc x] with t h1 h2
  simp only [rd, RatFn.toRatFunc_neg, h1, h2]; ring
theorem rd_mul (hy : ∀ᶠ t in 𝓝[≠] x, y t ^ 2 = ev t q.toRatFunc) (u v : QY) :
    ∀ᶠ t in 𝓝[≠] x, rd y t (mulQY q u v) = rd y t u * rd y t v := by
  filter_upwards [hy, ev_add (u.a.toRatFunc * v.a.toRatFunc) (u.b.toRatFunc * v.b.toRatFunc * q.toRatFunc) x,
    ev_add (u.a.toRatFunc * v.b.toRatFunc) (u.b.toRatFunc * v.a.toRatFunc) x, ev_mul u.a.toRatFunc v.a.toRatFunc x,
    ev_mul (u.b.toRatFunc * v.b.toRatFunc) q.toRatFunc x, ev_mul u.b.toRatFunc v.b.toRatFunc x,
    ev_mul u.a.toRatFunc v.b.toRatFunc x, ev_mul u.b.toRatFunc v.a.toRatFunc x] with t h0 h1 h2 h3 h4 h5 h6 h7
  simp only [rd, mulQY, RatFn.toRatFunc_add, RatFn.toRatFunc_mul, h1, h2, h3, h4, h5, h6, h7, ← h0]; ring
theorem rd_inv (hy : ∀ᶠ t in 𝓝[≠] x, y t ^ 2 = ev t q.toRatFunc) (u v : QY) (h : invQY q u = some v) :
    ∀ᶠ t in 𝓝[≠] x, rd y t v = (rd y t u)⁻¹ := by
  simp only [invQY] at h
  split at h
  · exact absurd h (by simp)
  rename_i hn
  have hn' := toRF_ne (by simpa using hn)
  obtain rfl : (⟨u.a * (u.a * u.a - u.b * u.b * q)⁻¹, -u.b * (u.a * u.a - u.b * u.b * q)⁻¹⟩ : QY) = v := by simpa using h
  set n := u.a * u.a - u.b * u.b * q with hnd
  have e : n.toRatFunc = u.a.toRatFunc * u.a.toRatFunc + -(u.b.toRatFunc * u.b.toRatFunc * q.toRatFunc) := by
    rw [hnd, RatFn.toRatFunc_sub, sub_eq_add_neg]; simp
  filter_upwards [hy, ev_inv hn' x, ev_mul u.a.toRatFunc n.toRatFunc⁻¹ x, ev_mul (-u.b.toRatFunc) n.toRatFunc⁻¹ x,
    ev_neg u.b.toRatFunc x, ev_add (u.a.toRatFunc * u.a.toRatFunc) (-(u.b.toRatFunc * u.b.toRatFunc * q.toRatFunc)) x,
    ev_neg (u.b.toRatFunc * u.b.toRatFunc * q.toRatFunc) x, ev_mul (u.b.toRatFunc * u.b.toRatFunc) q.toRatFunc x,
    ev_mul u.b.toRatFunc u.b.toRatFunc x, ev_mul u.a.toRatFunc u.a.toRatFunc x] with t h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hN : ev t n.toRatFunc = (ev t u.a.toRatFunc + ev t u.b.toRatFunc * y t) * (ev t u.a.toRatFunc - ev t u.b.toRatFunc * y t) := by
    rw [e, h5, h6, h7, h8, h9, ← h0]; ring
  have hne := h1.1
  rw [hN] at hne
  simp only [rd, RatFn.toRatFunc_mul, RatFn.toRatFunc_inv, RatFn.toRatFunc_neg, h2, h3, h4, h1.2, hN]
  have h10 := left_ne_zero_of_mul hne
  have h11 := right_ne_zero_of_mul hne
  field_simp; ring
theorem rd_pow (hy : ∀ᶠ t in 𝓝[≠] x, y t ^ 2 = ev t q.toRatFunc) (u : QY) :
    ∀ n : ℕ, ∀ᶠ t in 𝓝[≠] x, rd y t (powQY q u n) = rd y t u ^ n
  | 0 => Eventually.of_forall fun t => by simp [powQY, rd, ev_one, ev_zero]
  | n + 1 => by
    filter_upwards [rd_mul hy u (powQY q u n), rd_pow hy u n] with t h1 h2
    rw [powQY, h1, h2, pow_succ']
theorem rd_zpow (hy : ∀ᶠ t in 𝓝[≠] x, y t ^ 2 = ev t q.toRatFunc) (u v : QY) (k : ℤ) (h : zpowQY q u k = some v) :
    ∀ᶠ t in 𝓝[≠] x, rd y t v = rd y t u ^ k := by
  simp only [zpowQY] at h
  split at h
  · rename_i hk
    obtain rfl : powQY q u k.toNat = v := by simpa using h
    filter_upwards [rd_pow hy u k.toNat] with t h1
    rw [h1, ← zpow_natCast, Int.toNat_of_nonneg hk]
  · rename_i hk
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    filter_upwards [rd_pow hy w k.natAbs, rd_inv hy u w hw] with t h1 h2
    rw [h1, h2, inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega

/-- `evalQY` read at real points. -/
theorem evalQY_val (hy : ∀ᶠ t in 𝓝[≠] x, y t ^ 2 = ev t q.toRatFunc) {env : ℝ → ℕ → ℝ} (he : ∀ t, env t 0 = y t) :
    ∀ (e : DExpr) (z : QY), evalQY q e = some z → ∀ᶠ t in 𝓝[≠] x, e.val (env t) t = rd y t z := by
  intro e
  induction e with
  | x => intro z h; obtain rfl := by simpa [evalQY] using h
         exact Eventually.of_forall fun t => by simp only [rd, DExpr.val, ev_X, RatFn.toRatFunc_zero, ev_zero]; ring
  | param i => intro z h
               cases i with
               | zero => obtain rfl := by simpa [evalQY] using h
                         exact Eventually.of_forall fun t => by simp [rd, DExpr.val, ev_one, ev_zero, he]
               | succ i => simp [evalQY] at h
  | rat r => intro z h; obtain rfl := by simpa [evalQY] using h
             exact Eventually.of_forall fun t => by simp only [rd, DExpr.val, ev_C]; simp [ev_zero]
  | add a b iha ihb =>
    intro z h; simp only [evalQY, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    filter_upwards [iha u hu, ihb v hv, rd_add u v] with t h1 h2 h3
    rw [DExpr.val, h1, h2, h3]
  | mul a b iha ihb =>
    intro z h; simp only [evalQY, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    filter_upwards [iha u hu, ihb v hv, rd_mul hy u v] with t h1 h2 h3
    rw [DExpr.val, h1, h2]; exact h3.symm
  | neg a iha =>
    intro z h; simp only [evalQY, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    filter_upwards [iha u hu, rd_neg u] with t h1 h3
    rw [DExpr.val, h1, h3]
  | inv a iha =>
    intro z h; simp only [evalQY, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    filter_upwards [iha u hu, rd_inv hy u z h] with t h1 h3
    rw [DExpr.val, h1, h3]
  | zpow a k iha =>
    intro z h; simp only [evalQY, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    filter_upwards [iha u hu, rd_zpow hy u z k h] with t h1 h3
    rw [DExpr.val, h1, h3]
  | _ => intro z h; simp [evalQY] at h

/-- `composeQY` read at real points: `F(Z t)` where `Z` is `z`'s value. -/
theorem composeQY_val (hy : ∀ᶠ t in 𝓝[≠] x, y t ^ 2 = ev t q.toRatFunc) {Z : ℝ → ℝ} {z₀ : QY}
    (hZ : ∀ᶠ t in 𝓝[≠] x, Z t = rd y t z₀) {env : ℕ → ℝ} :
    ∀ (e : DExpr) (z : QY), composeQY q e z₀ = some z → ∀ᶠ t in 𝓝[≠] x, e.val env (Z t) = rd y t z := by
  intro e
  simp only [composeQY]
  induction e with
  | x => intro z h; obtain rfl := by simpa [composeQY.go] using h
         filter_upwards [hZ] with t h; rw [DExpr.val, h]
  | rat r => intro z h; obtain rfl := by simpa [composeQY.go] using h
             exact Eventually.of_forall fun t => by simp only [rd, DExpr.val, ev_C]; simp [ev_zero]
  | add a b iha ihb =>
    intro z h; simp only [composeQY.go, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    filter_upwards [iha u hu, ihb v hv, rd_add u v] with t h1 h2 h3
    rw [DExpr.val, h1, h2, h3]
  | mul a b iha ihb =>
    intro z h; simp only [composeQY.go, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    filter_upwards [iha u hu, ihb v hv, rd_mul hy u v] with t h1 h2 h3
    rw [DExpr.val, h1, h2]; exact h3.symm
  | neg a iha =>
    intro z h; simp only [composeQY.go, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    filter_upwards [iha u hu, rd_neg u] with t h1 h3
    rw [DExpr.val, h1, h3]
  | inv a iha =>
    intro z h; simp only [composeQY.go, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    filter_upwards [iha u hu, rd_inv hy u z h] with t h1 h3
    rw [DExpr.val, h1, h3]
  | zpow a k iha =>
    intro z h; simp only [composeQY.go, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    filter_upwards [iha u hu, rd_zpow hy u z k h] with t h1 h3
    rw [DExpr.val, h1, h3]
  | _ => intro z h; simp [composeQY.go] at h
end QYval

/-- `powR` in `ℚ(t)`. -/
theorem powR_toRF (v : RatFn ℚ) : ∀ n, (powR v n).toRatFunc = v.toRatFunc ^ n
  | 0 => by simp [powR]
  | n + 1 => by rw [powR, RatFn.toRatFunc_mul, powR_toRF v n, pow_succ']
theorem ev_pow (r : RatFunc ℚ) (x : ℝ) : ∀ n : ℕ, ∀ᶠ t in 𝓝[≠] x, ev t (r ^ n) = ev t r ^ n
  | 0 => Eventually.of_forall fun t => by simp [ev_one]
  | n + 1 => by filter_upwards [ev_mul r (r ^ n) x, ev_pow r x n] with t h1 h2; rw [pow_succ', h1, h2, pow_succ']

/-- `evalR` read at real points: `e` at `Z t` (the value of `vx`), with `y` the value of `vy`. -/
theorem evalR_val {x : ℝ} {vx vy : RatFn ℚ} {Z : ℝ → ℝ} {env : ℝ → ℕ → ℝ} (hZ : ∀ᶠ t in 𝓝[≠] x, Z t = ev t vx.toRatFunc)
    (he : ∀ᶠ t in 𝓝[≠] x, env t 0 = ev t vy.toRatFunc) :
    ∀ (e : DExpr) (r : RatFn ℚ), evalR vx vy e = some r → ∀ᶠ t in 𝓝[≠] x, e.val (env t) (Z t) = ev t r.toRatFunc := by
  intro e
  induction e with
  | x => intro z h; obtain rfl := by simpa [evalR] using h
         exact hZ
  | param i => intro z h
               cases i with
               | zero => obtain rfl := by simpa [evalR] using h
                         exact he
               | succ i => simp [evalR] at h
  | rat r => intro z h; obtain rfl := by simpa [evalR] using h
             exact Eventually.of_forall fun t => by rw [ev_C, DExpr.val]
  | add a b iha ihb =>
    intro z h; simp only [evalR, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    filter_upwards [iha u hu, ihb v hv, ev_add u.toRatFunc v.toRatFunc x] with t h1 h2 h3
    rw [DExpr.val, h1, h2, RatFn.toRatFunc_add, h3]
  | mul a b iha ihb =>
    intro z h; simp only [evalR, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    filter_upwards [iha u hu, ihb v hv, ev_mul u.toRatFunc v.toRatFunc x] with t h1 h2 h3
    rw [DExpr.val, h1, h2, RatFn.toRatFunc_mul, h3]
  | neg a iha =>
    intro z h; simp only [evalR, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hu, rfl⟩ := h
    filter_upwards [iha u hu, ev_neg u.toRatFunc x] with t h1 h3
    rw [DExpr.val, h1, RatFn.toRatFunc_neg, h3]
  | inv a iha =>
    intro z h; simp only [evalR, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    split at h
    · simp at h
    rename_i hn
    obtain rfl := by simpa using h
    filter_upwards [iha u hu, ev_inv (toRF_ne (by simpa using hn)) x] with t h1 h3
    rw [DExpr.val, h1, RatFn.toRatFunc_inv, h3.2]
  | zpow a k iha =>
    intro z h; simp only [evalR, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    split at h
    · rename_i hk
      obtain rfl := by simpa using h
      filter_upwards [iha u hu, ev_pow u.toRatFunc x k.toNat] with t h1 h3
      rw [DExpr.val, h1, powR_toRF, h3, ← zpow_natCast, Int.toNat_of_nonneg hk]
    · rename_i hk
      split at h
      · simp at h
      rename_i hn
      obtain rfl := by simpa using h
      filter_upwards [iha u hu, ev_pow u⁻¹.toRatFunc x k.natAbs, ev_inv (toRF_ne (by simpa using hn)) x] with t h1 h3 h4
      rw [DExpr.val, h1, powR_toRF, h3, RatFn.toRatFunc_inv, h4.2, inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
  | _ => intro z h; simp [evalR] at h

/-! ## Differentiability of a rational expression in `x` and `y` where it is defined -/

/-- Rational in `x` and `y`. -/
def RatY : DExpr → Bool
  | .x | .param 0 | .rat _ => true
  | .add a b | .mul a b => RatY a && RatY b
  | .neg a | .inv a | .zpow a _ => RatY a
  | _ => false

theorem ratY_evalR {vx vy : RatFn ℚ} : ∀ (e : DExpr) (r : RatFn ℚ), evalR vx vy e = some r → RatY e = true := by
  intro e
  induction e with
  | param i => cases i <;> simp [evalR, RatY]
  | add a b iha ihb | mul a b iha ihb =>
    intro z h; simp only [evalR, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, -⟩ := h; simp [RatY, iha u hu, ihb v hv]
  | neg a iha | inv a iha | zpow a k iha =>
    intro z h; simp only [evalR, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, -⟩ := h; simp [RatY, iha u hu]
  | x | rat _ => intro _ _; rfl
  | _ => intro z h; simp [evalR] at h
theorem ratY_evalQY {q : RatFn ℚ} : ∀ (e : DExpr) (r : QY), evalQY q e = some r → RatY e = true := by
  intro e
  induction e with
  | param i => cases i <;> simp [evalQY, RatY]
  | add a b iha ihb | mul a b iha ihb =>
    intro z h; simp only [evalQY, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, -⟩ := h; simp [RatY, iha u hu, ihb v hv]
  | neg a iha | inv a iha | zpow a k iha =>
    intro z h; simp only [evalQY, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, -⟩ := h; simp [RatY, iha u hu]
  | x | rat _ => intro _ _; rfl
  | _ => intro z h; simp [evalQY] at h
theorem ratY_composeQY {q : RatFn ℚ} {z₀ : QY} : ∀ (e : DExpr) (r : QY), composeQY q e z₀ = some r → RatY e = true := by
  intro e; simp only [composeQY]
  induction e with
  | add a b iha ihb | mul a b iha ihb =>
    intro z h; simp only [composeQY.go, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, -⟩ := h; simp [RatY, iha u hu, ihb v hv]
  | neg a iha | inv a iha | zpow a k iha =>
    intro z h; simp only [composeQY.go, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, -⟩ := h; simp [RatY, iha u hu]
  | x | rat _ => intro _ _; rfl
  | _ => intro z h; simp [composeQY.go] at h

theorem ratY_diff {Z : ℝ → ℝ} {env : ℝ → ℕ → ℝ} {x : ℝ} (hZ : DifferentiableAt ℝ Z x)
    (he : DifferentiableAt ℝ (fun t => env t 0) x) : ∀ e : DExpr, RatY e = true → e.DefinedAt (env x) (Z x) →
    DifferentiableAt ℝ (fun t => e.val (env t) (Z t)) x := by
  intro e
  induction e with
  | x => intro _ _; exact hZ
  | param i => intro h _; cases i with
    | zero => exact he
    | succ i => simp [RatY] at h
  | rat q => intro _ _; exact differentiableAt_const _
  | add a b iha ihb => intro h hd; simp only [RatY, Bool.and_eq_true] at h; exact (iha h.1 hd.1).add (ihb h.2 hd.2)
  | mul a b iha ihb => intro h hd; simp only [RatY, Bool.and_eq_true] at h; exact (iha h.1 hd.1).mul (ihb h.2 hd.2)
  | neg a iha => intro h hd; exact (iha h hd).neg
  | inv a iha => intro h hd; exact (iha h hd.1).inv hd.2
  | zpow a k iha => intro h hd; exact (iha h hd.1).zpow hd.2.symm
  | _ => intro h; simp [RatY] at h

/-! ## AS-S1′ -/


/-- What `checkRight` gives at a point where `u`, `S` are defined and `|u x| < 1`: `σ = S(·, √(1 − u²))` is
differentiable at `x`, and `X(σ t) = t`, `Y(σ t) = √(1 − u(t)²)` at every `t ≠ x` near `x`. -/
theorem right_near {u : DExpr} {w : ParamW} (hw : checkRight u w = true) {x : ℝ} (hu : u.DefinedAt (fun _ => 0) x)
    (hux : |u.val (fun _ => 0) x| < 1) (hS : (w.S).DefinedAt (envY u x) x) :
    DifferentiableAt ℝ (fun t => (w.S).val (envY u t) t) x ∧
      (∀ᶠ t in 𝓝[≠] x, (w.X).val (fun _ => 0) ((w.S).val (envY u t) t) = t) ∧
      (∀ᶠ t in 𝓝[≠] x, (w.Y).val (fun _ => 0) ((w.S).val (envY u t) t) = envY u t 0) ∧
      RatY w.X = true ∧ RatY w.Y = true := by
  unfold checkRight at hw
  split at hw
  · simp at hw
  rename_i ux hux'
  simp only at hw
  split at hw
  swap
  · simp at hw
  rename_i Sxy hSxy
  split at hw
  swap
  · simp at hw
  rename_i xs ys hxs hys
  simp only [Bool.and_eq_true, eqR, decide_eq_true_eq, RatFn.equiv_iff] at hw
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hw
  have du : DifferentiableAt ℝ (fun t => u.val (fun _ => 0) t) x :=
    ratY_diff (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) u (ratY_evalR u ux hux') hu
  have hpos : 0 < 1 - u.val (fun _ => 0) x ^ 2 := by have := abs_lt.1 hux; nlinarith
  have dy : DifferentiableAt ℝ (fun t => envY u t 0) x := by
    simp only [envY, ite_true]
    exact ((differentiableAt_const _).sub (du.pow 2)).sqrt hpos.ne'
  have hu' : ∀ᶠ t in 𝓝[≠] x, u.val (fun _ => 0) t = ev t ux.toRatFunc :=
    evalR_val (env := fun _ _ => 0) (Eventually.of_forall fun t => (ev_X t).symm)
      (Eventually.of_forall fun t => by simp [ev_zero]) u ux hux'
  have hy : ∀ᶠ t in 𝓝[≠] x, (envY u t 0) ^ 2 = ev t (1 - ux * ux).toRatFunc := by
    have hp : ∀ᶠ t in 𝓝 x, 0 < 1 - u.val (fun _ => 0) t ^ 2 :=
      (continuousAt_const.sub (du.continuousAt.pow 2)).eventually (lt_mem_nhds hpos)
    filter_upwards [nhdsWithin_le_nhds hp, hu', ev_add 1 (-(ux.toRatFunc * ux.toRatFunc)) x,
      ev_neg (ux.toRatFunc * ux.toRatFunc) x, ev_mul ux.toRatFunc ux.toRatFunc x] with t h1 h2 h3 h4 h5
    simp only [envY, ite_true]
    rw [Real.sq_sqrt h1.le, RatFn.toRatFunc_sub, RatFn.toRatFunc_one, RatFn.toRatFunc_mul, sub_eq_add_neg (1 : RatFunc ℚ), h3, h4, h5,
      ev_one, h2]; ring
  have hσ := evalQY_val (env := envY u) hy (fun _ => rfl) w.S Sxy hSxy
  refine ⟨ratY_diff differentiableAt_id dy w.S (ratY_evalQY w.S Sxy hSxy) hS, ?_, ?_, ratY_composeQY _ _ hxs, ratY_composeQY _ _ hys⟩
  · filter_upwards [composeQY_val hy hσ (env := fun _ => 0) w.X xs hxs] with t h
    rw [h, rd, e1, e2, sVar, ev_X, RatFn.toRatFunc_zero, ev_zero]; ring
  · filter_upwards [composeQY_val hy hσ (env := fun _ => 0) w.Y ys hys] with t h
    rw [h, rd, e3, e4, RatFn.toRatFunc_zero, ev_zero, RatFn.toRatFunc_one, ev_one]; ring

/-- `X(σ t) = t` on a full neighbourhood of `x`, `x` included, and `X′(σ x) ≠ 0`. -/
theorem X_sigma_near {u : DExpr} {w : ParamW} (hw : checkRight u w = true) {x : ℝ} (hu : u.DefinedAt (fun _ => 0) x)
    (hux : |u.val (fun _ => 0) x| < 1) (hS : (w.S).DefinedAt (envY u x) x)
    (hX : (w.X).DefinedAt (fun _ => 0) ((w.S).val (envY u x) x)) :
    (∀ᶠ t in 𝓝 x, (w.X).val (fun _ => 0) ((w.S).val (envY u t) t) = t) ∧
      deriv (fun s => (w.X).val (fun _ => 0) s) ((w.S).val (envY u x) x) ≠ 0 := by
  obtain ⟨dS, h1, -, rX, -⟩ := right_near hw hu hux hS
  have dX : DifferentiableAt ℝ (fun s => (w.X).val (fun _ => 0) s) ((w.S).val (envY u x) x) :=
    ratY_diff (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) w.X rX hX
  refine ⟨?_, (compose_core (f := fun _ => 1) (G := fun s => (w.X).val (fun _ => 0) s) (g := fun s => 1 * deriv (fun s => (w.X).val (fun _ => 0) s) s)
    dS.hasDerivAt dX.hasDerivAt h1 rfl (by simpa using dX.hasDerivAt)).2⟩
  have hc : ContinuousAt (fun t => (w.X).val (fun _ => 0) ((w.S).val (envY u t) t)) x :=
    ContinuousAt.comp (f := fun t => (w.S).val (envY u t) t) dX.continuousAt dS.continuousAt
  have hx := tendsto_nhds_unique ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' h1)
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with t ht
  by_cases h : t = x
  · subst h; exact hx
  · exact ht h

/-- **AS-S1′ (approved by the lead, 2026-12-23).** -/
theorem compose_sound (u : DExpr) (w : ParamW) (hw : checkParam u w = true) (f g : ℝ → ℝ) (G σ : ℝ → ℝ)
    (hσ : ∀ x, σ x = (w.S).val (envY u x) x) (x : ℝ) (hu : u.DefinedAt (fun _ => 0) x)
    (hux : |u.val (fun _ => 0) x| < 1) (hS : (w.S).DefinedAt (envY u x) x) (hX : (w.X).DefinedAt (fun _ => 0) (σ x))
    (hg : g (σ x) = f ((w.X).val (fun _ => 0) (σ x)) * deriv (fun s => (w.X).val (fun _ => 0) s) (σ x))
    (hG : HasDerivAt G (g (σ x)) (σ x)) : HasDerivAt (G ∘ σ) (f x) x := by
  obtain rfl : σ = fun t => (w.S).val (envY u t) t := funext hσ
  simp only [checkParam, Bool.and_eq_true] at hw
  obtain ⟨dS, h1, -, rX, -⟩ := right_near hw.2 hu hux hS
  have dX : DifferentiableAt ℝ (fun s => (w.X).val (fun _ => 0) s) ((w.S).val (envY u x) x) :=
    ratY_diff (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) w.X rX hX
  exact (compose_core dS.hasDerivAt dX.hasDerivAt h1 hg hG).1

open Risch Risch.Printed Risch.Display Risch.Analytic.QI Risch.M2I Filter Topology

/-! ## Point facts -/

theorem rat_cont {e : DExpr} (h : RatY e = true) {x : ℝ} (hd : e.DefinedAt e0 x) :
    DifferentiableAt ℝ (fun t => e.val e0 t) x :=
  ratY_diff (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) e h hd

theorem sameV_val {a b : DExpr} (h : sameV a b = true) {x : ℝ} (ha : a.DefinedAt e0 x) (hb : b.DefinedAt e0 x) :
    a.val e0 x = b.val e0 x := by
  unfold sameV at h
  split at h
  swap
  · simp at h
  rename_i va vb h1 h2
  simp only [eqR, decide_eq_true_eq, RatFn.equiv_iff] at h
  have k : ∀ (e : DExpr) (r : RatFn ℚ), evalR sVar 0 e = some r → ∀ᶠ t in 𝓝[≠] x, e.val e0 t = ev t r.toRatFunc :=
    evalR_val (env := fun _ _ => 0) (Eventually.of_forall fun t => (ev_X t).symm)
      (Eventually.of_forall fun t => by simp [ev_zero])
  refine tendsto_nhds_unique (l := 𝓝[≠] x)
    ((rat_cont (ratY_evalR a va h1) ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((rat_cont (ratY_evalR b vb h2) hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [k a va h1, k b vb h2] with t h3 h4
  rw [h3, h4, h]

theorem uX_spec {w : ParamW} {s : ℝ} (hX : (w.X).DefinedAt e0 s) : ∀ u : DExpr, RatY u = true →
    u.DefinedAt e0 ((w.X).val e0 s) → (uX u w).DefinedAt e0 s ∧ (uX u w).val e0 s = u.val e0 ((w.X).val e0 s) := by
  intro u
  induction u with
  | x => intro _ _; exact ⟨hX, rfl⟩
  | param i | rat q => intro _ _; exact ⟨trivial, rfl⟩
  | add a b iha ihb | mul a b iha ihb =>
    intro h hd; simp only [RatY, Bool.and_eq_true] at h
    obtain ⟨a1, a2⟩ := iha h.1 hd.1; obtain ⟨b1, b2⟩ := ihb h.2 hd.2
    simp only [uX] at a1 a2 b1 b2 ⊢
    exact ⟨⟨a1, b1⟩, by simp only [Tof.substX, DExpr.val, a2, b2]⟩
  | neg a iha => intro h hd; obtain ⟨a1, a2⟩ := iha h hd
                 simp only [uX] at a1 a2 ⊢; exact ⟨a1, by simp only [Tof.substX, DExpr.val, a2]⟩
  | inv a iha | zpow a k iha => intro h hd; obtain ⟨a1, a2⟩ := iha h hd.1
                                simp only [uX] at a1 a2 ⊢
                                exact ⟨⟨a1, by rw [a2]; exact hd.2⟩, by simp only [Tof.substX, DExpr.val, a2]⟩
  | _ => intro h; simp [RatY] at h

/-- What the transform needs at `s`: `X`, `Y` defined, `Y > 0`, on the curve, `u` defined at `X s`. -/
structure At (u : DExpr) (w : ParamW) (s : ℝ) : Prop where
  ru : RatY u = true
  hX : (w.X).DefinedAt e0 s
  hY : (w.Y).DefinedAt e0 s
  pos : 0 < (w.Y).val e0 s
  curve : (w.Y).val e0 s ^ 2 = 1 - u.val e0 ((w.X).val e0 s) ^ 2
  hu : u.DefinedAt e0 ((w.X).val e0 s)

theorem At.lt {u : DExpr} {w : ParamW} {s : ℝ} (h : At u w s) : |u.val e0 ((w.X).val e0 s)| < 1 := by
  have := h.curve; have := h.pos
  rw [abs_lt]; constructor <;> nlinarith

/-- **The transform's value and domain.** -/
theorem fwd_spec {u : DExpr} {w : ParamW} {s : ℝ} (h : At u w s) : ∀ e : DExpr, Plain e = true →
    e.DefinedAt e0 ((w.X).val e0 s) → (fwd u w e).DefinedAt e0 s ∧ (fwd u w e).val e0 s = e.val e0 ((w.X).val e0 s) := by
  have hc : (circ u).DefinedAt e0 ((w.X).val e0 s) := ⟨trivial, h.hu, h.hu⟩
  have hcv : (circ u).val e0 ((w.X).val e0 s) = (w.Y).val e0 s ^ 2 := by
    rw [h.curve]; simp only [circ, DExpr.val]; push_cast; ring
  obtain ⟨u1, u2⟩ := uX_spec h.hX u h.ru h.hu
  have hs : Real.sqrt (1 - u.val e0 ((w.X).val e0 s) ^ 2) = (w.Y).val e0 s := by rw [← h.curve]; exact Real.sqrt_sq h.pos.le
  intro e
  induction e with
  | x => intro _ _; exact ⟨h.hX, rfl⟩
  | rat q => intro _ _; exact ⟨trivial, rfl⟩
  | add a b iha ihb | mul a b iha ihb =>
    intro hp hd; simp only [Plain, Bool.and_eq_true] at hp
    obtain ⟨a1, a2⟩ := iha hp.1 hd.1; obtain ⟨b1, b2⟩ := ihb hp.2 hd.2
    exact ⟨⟨a1, b1⟩, by simp only [fwd, DExpr.val, a2, b2]⟩
  | neg a iha | exp a iha | sin a iha | cos a iha | arctan a iha =>
    intro hp hd; obtain ⟨a1, a2⟩ := iha hp hd; exact ⟨a1, by simp only [fwd, DExpr.val, a2]⟩
  | inv a iha | zpow a k iha | log a iha | tan a iha | cot a iha | sec a iha | csc a iha =>
    intro hp hd; obtain ⟨a1, a2⟩ := iha hp hd.1
    exact ⟨⟨a1, by rw [a2]; exact hd.2⟩, by simp only [fwd, DExpr.val, a2]⟩
  | rpow a q iha =>
    intro hp hd; obtain ⟨a1, a2⟩ := iha hp hd.1
    simp only [fwd]
    split
    · rename_i hq
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      refine ⟨⟨h.hY, Or.inr h.pos.ne'⟩, ?_⟩
      have hv := (sameV_val hq.1 hd.1 hc).trans hcv
      have hq2 : (q : ℝ) = (q.num : ℝ) / 2 := by
        conv_lhs => rw [← Rat.num_div_den q, hq.2]
        push_cast; rfl
      simp only [DExpr.val]
      rw [hv, hq2]
      show _ = ((w.Y).val e0 s ^ 2) ^ ((q.num : ℝ) / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul h.pos.le, ← Real.rpow_intCast]; congr 1; push_cast; ring
    · exact ⟨⟨a1, by rw [a2]; exact hd.2⟩, by simp only [DExpr.val, a2]⟩
  | arcsin a iha =>
    intro hp hd; obtain ⟨a1, a2⟩ := iha hp hd.1
    simp only [fwd]
    split
    · rename_i hq
      have hv := sameV_val hq hd.1 h.hu
      refine ⟨⟨trivial, u1, ⟨trivial, h.hY⟩, ?_⟩, ?_⟩
      · simp only [DExpr.val]; have := h.pos; push_cast; positivity
      · simp only [DExpr.val]
        rw [hv, arcsin_eq_two_arctan h.lt, hs]
        change ((2 : ℚ) : ℝ) * Real.arctan ((uX u w).val e0 s * (((1 : ℚ) : ℝ) + (w.Y).val e0 s)⁻¹) = _
        rw [u2]; push_cast; rw [div_eq_mul_inv]
    · exact ⟨⟨a1, by rw [a2]; exact hd.2⟩, by simp only [DExpr.val, a2]⟩
  | arccos a iha =>
    intro hp hd; obtain ⟨a1, a2⟩ := iha hp hd.1
    simp only [fwd]
    split
    · rename_i hq
      have hv := sameV_val hq hd.1 h.hu
      refine ⟨⟨trivial, h.hY, ⟨trivial, u1⟩, ?_⟩, ?_⟩
      · simp only [DExpr.val]; rw [u2]; have := (abs_lt.1 h.lt).1; push_cast; linarith
      · simp only [DExpr.val]
        rw [hv, arccos_eq_two_arctan h.lt, hs]
        change ((2 : ℚ) : ℝ) * Real.arctan ((w.Y).val e0 s * (((1 : ℚ) : ℝ) + (uX u w).val e0 s)⁻¹) = _
        rw [u2]; push_cast; rw [div_eq_mul_inv]
    · exact ⟨⟨a1, by rw [a2]; exact hd.2⟩, by simp only [DExpr.val, a2]⟩
  | _ => intro hp; simp [Plain] at hp

/-! ## Conditions and openness -/

theorem plain_conds {t : ℝ} : ∀ e : DExpr, (Plain e = true ∨ RatY e = true) → e.DefinedAt e0 t → CondsAt e0 t (defCond e) := by
  intro e
  induction e with
  | x | rat _ => intro _ _; simp [defCond, condsAt_nil]
  | param _ => intro _ _; simp [defCond, condsAt_nil]
  | add a b iha ihb | mul a b iha ihb =>
    intro h hd; simp only [Plain, RatY, Bool.and_eq_true] at h
    rw [defCond, condsAt_append]
    exact ⟨iha (h.imp And.left And.left) hd.1, ihb (h.imp And.right And.right) hd.2⟩
  | neg a iha | exp a iha | sin a iha | cos a iha | arctan a iha =>
    intro h hd; exact iha (h.imp (fun h => h) (fun h => by first | exact h | simp [RatY] at h)) hd
  | inv a iha | log a iha | rpow a q iha | tan a iha | cot a iha | sec a iha | csc a iha | arcsin a iha | arccos a iha =>
    intro h hd; rw [defCond, condsAt_cons]; exact ⟨hd.2, iha (h.imp (fun h => h) (fun h => by first | exact h | simp [RatY] at h)) hd.1⟩
  | zpow a k iha =>
    intro h hd; rw [defCond, condsAt_append]
    refine ⟨?_, iha (h.imp (fun h => h) (fun h => by first | exact h | simp [RatY] at h)) hd.1⟩
    split
    · rename_i hk; rw [condsAt_cons]; exact ⟨hd.2.resolve_left (by omega), by simp [condsAt_nil]⟩
    · simp [condsAt_nil]
  | _ => intro h; simp [Plain, RatY] at h

theorem plain_cont {t : ℝ} {e : DExpr} (h : Plain e = true ∨ RatY e = true) (hd : e.DefinedAt e0 t) :
    ContinuousAt (fun s => e.val e0 s) t := (derivD_hasDerivAt e0 t e (plain_conds e h hd)).continuousAt

theorem plain_open {x : ℝ} : ∀ e : DExpr, Plain e = true → e.DefinedAt e0 x → ∀ᶠ t in 𝓝 x, e.DefinedAt e0 t := by
  intro e
  induction e with
  | x | rat _ => intro _ _; exact Eventually.of_forall fun _ => trivial
  | add a b iha ihb | mul a b iha ihb =>
    intro h hd; simp only [Plain, Bool.and_eq_true] at h; exact (iha h.1 hd.1).and (ihb h.2 hd.2)
  | neg a iha | exp a iha | sin a iha | cos a iha | arctan a iha => intro h hd; exact iha h hd
  | inv a iha => intro h hd; exact (iha h hd.1).and ((plain_cont (e := a) (.inl h) hd.1).eventually_ne hd.2)
  | zpow a k iha =>
    intro h hd
    rcases hd.2 with hk | h0
    · exact (iha h hd.1).mono fun _ h1 => ⟨h1, .inl hk⟩
    · exact ((iha h hd.1).and ((plain_cont (e := a) (.inl h) hd.1).eventually_ne h0)).mono fun _ h1 => ⟨h1.1, .inr h1.2⟩
  | log a iha | rpow a q iha => intro h hd; exact (iha h hd.1).and ((plain_cont (e := a) (.inl h) hd.1).eventually (lt_mem_nhds hd.2))
  | tan a iha | sec a iha =>
    intro h hd; exact (iha h hd.1).and ((Real.continuous_cos.continuousAt.comp (plain_cont (e := a) (.inl h) hd.1)).eventually_ne hd.2)
  | cot a iha | csc a iha =>
    intro h hd; exact (iha h hd.1).and ((Real.continuous_sin.continuousAt.comp (plain_cont (e := a) (.inl h) hd.1)).eventually_ne hd.2)
  | arcsin a iha | arccos a iha =>
    intro h hd; exact (iha h hd.1).and ((plain_cont (e := a) (.inl h) hd.1).abs.eventually (gt_mem_nhds hd.2))
  | _ => intro h; simp [Plain] at h

theorem ratY_open {Z : ℝ → ℝ} {env : ℝ → ℕ → ℝ} {x : ℝ} (hZ : DifferentiableAt ℝ Z x)
    (he : DifferentiableAt ℝ (fun t => env t 0) x) : ∀ e : DExpr, RatY e = true → e.DefinedAt (env x) (Z x) →
    ∀ᶠ t in 𝓝 x, e.DefinedAt (env t) (Z t) := by
  intro e
  induction e with
  | x | rat _ | param _ => intro _ _; exact Eventually.of_forall fun _ => trivial
  | add a b iha ihb | mul a b iha ihb =>
    intro h hd; simp only [RatY, Bool.and_eq_true] at h; exact (iha h.1 hd.1).and (ihb h.2 hd.2)
  | neg a iha => intro h hd; exact iha h hd
  | inv a iha => intro h hd; exact (iha h hd.1).and ((ratY_diff hZ he a h hd.1).continuousAt.eventually_ne hd.2)
  | zpow a k iha =>
    intro h hd
    rcases hd.2 with hk | h0
    · exact (iha h hd.1).mono fun _ h1 => ⟨h1, .inl hk⟩
    · exact ((iha h hd.1).and ((ratY_diff hZ he a h hd.1).continuousAt.eventually_ne h0)).mono fun _ h1 => ⟨h1.1, .inr h1.2⟩
  | _ => intro h; simp [RatY] at h

/-! ## The parametrization near a usable point -/

theorem checkRight_ru {u : DExpr} {w : ParamW} (hw : checkRight u w = true) : RatY u = true := by
  unfold checkRight at hw; split at hw
  · simp at hw
  · rename_i ux h; exact ratY_evalR u ux h

theorem dy_at {u : DExpr} (ru : RatY u = true) {x : ℝ} (hu : u.DefinedAt e0 x) (hux : |u.val e0 x| < 1) :
    DifferentiableAt ℝ (fun t => envY u t 0) x := by
  simp only [envY, ite_true]
  exact ((differentiableAt_const _).sub ((rat_cont ru hu).pow 2)).sqrt
    (show (0 : ℝ) < 1 - u.val e0 x ^ 2 by have := abs_lt.1 hux; nlinarith).ne'

theorem paramAt_open {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {x : ℝ} (h : ParamAt u w x) :
    ∀ᶠ t in 𝓝 x, ParamAt u w t := by
  simp only [checkParam, Bool.and_eq_true] at hw
  obtain ⟨hu, hux, hS, hX, hY⟩ := h
  have ru := checkRight_ru hw.2
  obtain ⟨dS, -, -, rX, rY⟩ := right_near hw.2 hu hux hS
  have rS : RatY w.S = true := by
    have h2 := hw.2; unfold checkRight at h2
    split at h2
    · simp at h2
    simp only at h2; split at h2
    · rename_i z hz; exact ratY_evalQY w.S z hz
    · simp at h2
  exact (ratY_open (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) u ru hu).and
    (((rat_cont ru hu).continuousAt.abs.eventually (gt_mem_nhds hux)).and
    ((ratY_open (env := envY u) differentiableAt_id (dy_at ru hu hux) w.S rS hS).and
    ((ratY_open (env := fun _ _ => 0) dS (differentiableAt_const _) w.X rX hX).and
     (ratY_open (env := fun _ _ => 0) dS (differentiableAt_const _) w.Y rY hY))))

/-- At a usable `x`: `X(σ x) = x`, `Y(σ x) = √(1 − u²) > 0`; the transform's conditions hold at `σ x`. -/
theorem paramAt_at {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {x : ℝ} (h : ParamAt u w x) :
    (w.X).val e0 (sig u w x) = x ∧ At u w (sig u w x) := by
  simp only [checkParam, Bool.and_eq_true] at hw
  obtain ⟨hu, hux, hS, hX, hY⟩ := h
  have ru := checkRight_ru hw.2
  obtain ⟨dS, -, h2, -, rY⟩ := right_near hw.2 hu hux hS
  have hx : (w.X).val e0 (sig u w x) = x := (X_sigma_near hw.2 hu hux hS hX).1.self_of_nhds
  have hc : ContinuousAt (fun t => (w.Y).val e0 (sig u w t)) x :=
    ContinuousAt.comp (f := sig u w) (rat_cont rY hY).continuousAt dS.continuousAt
  have hy : (w.Y).val e0 (sig u w x) = envY u x 0 := tendsto_nhds_unique
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' h2)
    ((dy_at ru hu hux).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hp : 0 < 1 - u.val e0 x ^ 2 := by have := abs_lt.1 hux; nlinarith
  simp only [envY, ite_true] at hy
  refine ⟨hx, ru, hX, hY, by rw [hy]; exact Real.sqrt_pos.2 hp, ?_, by rw [hx]; exact hu⟩
  rw [hy, hx, Real.sq_sqrt hp.le]

/-- The transform's conditions hold near `σ x` too (check 1 gives the curve's equation there). -/
theorem at_near {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {s : ℝ} (h : At u w s) (rX : RatY w.X = true)
    (rY : RatY w.Y = true) : ∀ᶠ t in 𝓝 s, At u w t := by
  simp only [checkParam, Bool.and_eq_true] at hw
  have dX := rat_cont rX h.hX
  have dY := rat_cont rY h.hY
  have hcv : ∀ᶠ t in 𝓝[≠] s, (w.Y).val e0 t ^ 2 = 1 - u.val e0 ((w.X).val e0 t) ^ 2 := by
    have h1 := hw.1.1
    unfold checkCurve at h1
    split at h1
    swap
    · simp at h1
    rename_i Xs Ys hXs hYs
    split at h1
    swap
    · simp at h1
    rename_i uXs huX
    simp only [eqR, decide_eq_true_eq, RatFn.equiv_iff] at h1
    have k : ∀ (e : DExpr) (r : RatFn ℚ), evalR sVar 0 e = some r → ∀ᶠ t in 𝓝[≠] s, e.val e0 t = ev t r.toRatFunc :=
      evalR_val (env := fun _ _ => 0) (Eventually.of_forall fun t => (ev_X t).symm)
        (Eventually.of_forall fun t => by simp [ev_zero])
    filter_upwards [k _ _ hYs, evalR_val (env := fun _ _ => 0) (k _ _ hXs) (Eventually.of_forall fun t => by simp [ev_zero]) u uXs huX,
      ev_mul Ys.toRatFunc Ys.toRatFunc s, ev_add 1 (-(uXs.toRatFunc * uXs.toRatFunc)) s,
      ev_neg (uXs.toRatFunc * uXs.toRatFunc) s, ev_mul uXs.toRatFunc uXs.toRatFunc s] with t h2 h3 h4 h5 h6 h7
    rw [RatFn.toRatFunc_mul, RatFn.toRatFunc_sub, RatFn.toRatFunc_one, RatFn.toRatFunc_mul, sub_eq_add_neg (1 : RatFunc ℚ)] at h1
    rw [h2, h3, pow_two, ← h4, h1, h5, h6, h7, ev_one]; ring
  rw [eventually_nhdsWithin_iff] at hcv
  filter_upwards [hcv, ratY_open (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) w.X rX h.hX,
    ratY_open (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) w.Y rY h.hY,
    dY.continuousAt.eventually (lt_mem_nhds h.pos),
    ratY_open (env := fun _ _ => 0) dX (differentiableAt_const _) u h.ru h.hu] with t h1 h2 h3 h4 h5
  refine ⟨h.ru, h2, h3, h4, ?_, h5⟩
  by_cases hts : t = s
  · subst hts; exact h.curve
  · exact h1 hts

theorem ratXY {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {x : ℝ} (h : ParamAt u w x) :
    RatY w.X = true ∧ RatY w.Y = true := by
  simp only [checkParam, Bool.and_eq_true] at hw
  obtain ⟨-, -, -, a, b⟩ := right_near hw.2 h.1 h.2.1 h.2.2.1; exact ⟨a, b⟩

theorem derivX {w : ParamW} (rX : RatY w.X = true) {s : ℝ} (hX : (w.X).DefinedAt e0 s) :
    HasDerivAt (fun t => (w.X).val e0 t) ((derivD w.X).val e0 s) s ∧ (derivD w.X).DefinedAt e0 s :=
  have hc := plain_conds w.X (.inr rX) hX
  ⟨derivD_hasDerivAt e0 s w.X hc, conds_defined e0 s _ (derivD_conds e0 s w.X hc)⟩

/-- The integrand in `s`: defined at `σ x` when `e` is at `x`, with value `e(x)·X′(σ x)`. -/
theorem gOf_spec {u : DExpr} {w : ParamW} (rX : RatY w.X = true) {s : ℝ} (h : At u w s) {e : DExpr} (hp : Plain e = true)
    (hd : e.DefinedAt e0 ((w.X).val e0 s)) : (gOf u w e).DefinedAt e0 s ∧
      (gOf u w e).val e0 s = e.val e0 ((w.X).val e0 s) * (derivD w.X).val e0 s := by
  obtain ⟨h1, h2⟩ := fwd_spec h e hp hd
  exact ⟨⟨h1, (derivX rX h.hX).2⟩, by simp only [gOf, DExpr.val, h2]⟩

end Risch.Analytic.ArcG0

open Filter Topology
open scoped Differential
noncomputable section
namespace Risch.Analytic.ArcG0
open Risch Risch.Analytic

/-! ## Composition of germs with a function `X`, non-constant near `s₀` -/

/-- An analytic function not constant near `s₀` maps punctured neighbourhoods to punctured neighbourhoods. -/
theorem punct {Xc : ℂ → ℂ} {s₀ : ℂ} (hX : AnalyticAt ℂ Xc s₀) (hnc : ¬ ∀ᶠ s in 𝓝 s₀, Xc s = Xc s₀) :
    Tendsto Xc (𝓝[≠] s₀) (𝓝[≠] (Xc s₀)) :=
  tendsto_nhdsWithin_iff.2 ⟨hX.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    (hX.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hnc⟩

variable {Xc : ℂ → ℂ} {s₀ : ℂ} (hX : AnalyticAt ℂ Xc s₀) (ht : Tendsto Xc (𝓝[≠] s₀) (𝓝[≠] (Xc s₀)))

/-- `g ↦ g ∘ X`, a homomorphism of germ fields. -/
def pull : M (Xc s₀) →+* M s₀ where
  toFun g := ⟨g.1.compTendsto Xc ht, by
    obtain ⟨g, hg⟩ := g
    induction g using Germ.inductionOn with
    | _ f => exact MeromorphicAt.comp_analyticAt (g := Xc) hg hX⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using Germ.inductionOn; induction b using Germ.inductionOn; rfl
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using Germ.inductionOn; induction b using Germ.inductionOn; rfl

theorem pull_mk (f : ℂ → ℂ) (hf : MeromorphicAt f (Xc s₀)) :
    pull hX ht (mk _ f hf) = mk s₀ (f ∘ Xc) (hf.comp_analyticAt hX) := rfl

theorem pull_const (c : ℂ) : pull hX ht (algebraMap ℂ _ c) = algebraMap ℂ _ c := rfl

/-- The chain rule. -/
theorem pull_deriv (g : M (Xc s₀)) : (pull hX ht g)′ = pull hX ht (g′) * (mk s₀ Xc hX.meromorphicAt)′ := by
  obtain ⟨g, hg⟩ := g
  induction g using Germ.inductionOn with
  | _ f =>
    have hf : MeromorphicAt f (Xc s₀) := hg
    change (pull hX ht (mk _ f hf))′ = pull hX ht ((mk _ f hf)′) * _
    rw [pull_mk, deriv_mk, deriv_mk, deriv_mk, pull_mk, mk_mul, mk_eq_mk]
    filter_upwards [ht.eventually (eventually_differentiableAt _ hf),
      nhdsWithin_le_nhds hX.eventually_analyticAt] with z h1 h2
    exact deriv_comp z h1 h2.differentiableAt

theorem pull_adjoin {K : IntermediateField ℂ (M (Xc s₀))} {K' : IntermediateField ℂ (M s₀)}
    (hK : ∀ a ∈ K, pull hX ht a ∈ K') {S : Set (M (Xc s₀))} {a : M (Xc s₀)} (ha : a ∈ IntermediateField.adjoin K S) :
    pull hX ht a ∈ IntermediateField.adjoin K' (pull hX ht '' S) := by
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
  | algebraMap x => exact IntermediateField.algebraMap_mem _ (⟨_, hK x.1 x.2⟩ : K')
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | inv x _ h1 => rw [map_inv₀]; exact inv_mem h1
  | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

/-- `X` rational: `ℂ(z)` is mapped into `ℂ(z)`. -/
theorem pull_ratZ (hr : mk s₀ Xc hX.meromorphicAt ∈ ratZ s₀) : ∀ a ∈ ratZ (Xc s₀), pull hX ht a ∈ ratZ s₀ := by
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx => obtain rfl : x = X _ := hx; exact hr
  | algebraMap x => rw [pull_const]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | inv x _ h1 => rw [map_inv₀]; exact inv_mem h1
  | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

theorem pull_step {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra F₁ (M (Xc s₀))] [Algebra F₂ (M s₀)]
    {K : IntermediateField F₁ (M (Xc s₀))} {K' : IntermediateField F₂ (M s₀)}
    (hK : ∀ a ∈ K, pull hX ht a ∈ K') {t : M (Xc s₀)} (h : IsElementaryOver K t) :
    IsElementaryOver K' (pull hX ht t) := by
  rcases h with ha | ⟨u, hu, hl⟩ | ⟨h0, u, he⟩
  · refine .inl ?_
    let f : K →+* K' := ((pull hX ht).comp (algebraMap K _)).codRestrict K' (fun a => hK _ a.2)
    exact IsAlgebraic.ringHom_of_comp_eq f (pull hX ht) ha f.injective (RingHom.ext fun _ => rfl)
  · refine .inr (.inl ⟨⟨_, hK u.1 u.2⟩, fun h => hu (Subtype.ext ?_), ?_⟩)
    · exact (map_eq_zero (pull hX ht)).1 (congrArg Subtype.val h)
    · change _ = (pull hX ht u.1)′ / pull hX ht u.1
      rw [pull_deriv, hl, pull_deriv, Differential.logDeriv, map_div₀]; ring
  · refine .inr (.inr ⟨(map_ne_zero _).2 h0, ⟨_, hK u.1 u.2⟩, ?_⟩)
    change (pull hX ht t)′ / pull hX ht t = (pull hX ht u.1)′
    rw [pull_deriv, pull_deriv, ← he, Differential.logDeriv, map_div₀]; ring

/-- **AS-S2's core.** If `g` is an elementary germ at `X(s₀)` and `X` is rational, analytic at `s₀` and not constant,
then `g ∘ X` is an elementary germ at `s₀`. -/
theorem elementary_comp (hr : mk s₀ Xc hX.meromorphicAt ∈ ratZ s₀) {g : M (Xc s₀)} (hg : IsElementaryGerm (Xc s₀) g) :
    IsElementaryGerm s₀ (pull hX ht g) := by
  obtain ⟨n, t, h1, h2⟩ := hg
  refine ⟨n, fun i => pull hX ht (t i), fun i => ?_, ?_⟩
  · have := pull_step hX ht (K' := IntermediateField.adjoin (ratZ s₀) ((fun i => pull hX ht (t i)) '' Set.Iio i))
      (fun a ha => by have := pull_adjoin hX ht (pull_ratZ hX ht hr) ha; rwa [Set.image_image] at this) (h1 i)
    exact this
  · have := pull_adjoin hX ht (pull_ratZ hX ht hr) h2
    rwa [← Set.range_comp] at this
end Risch.Analytic.ArcG0

end

namespace Risch.Analytic.ArcG0
open Risch Risch.Printed Risch.Display Risch.Analytic Risch.Analytic.QI Risch.Analytic.AC1 Risch.Analytic.A6b Risch.M2I Filter Topology

/-! ## AS-S3: the printed form -/

/-- `checkQ` at one point: the display's derivative has the integrand's value (the pointwise content of
`checkQ_antiderivOn`, its proof). -/
theorem checkQ_point {m fD : DExpr} {w : CheckQW} (h : checkQ ⟨m, []⟩ fD w = true) {t : ℝ}
    (hm : CondsAt e0 t (defCond m)) (hdf : fD.DefinedAt e0 t) (hseg : SegOK w.c t (diffQ ⟨m, []⟩ fD w.intFirst)) :
    HasDerivAt (fun s => m.val e0 s) (fD.val e0 t) t := by
  simp only [checkQ, Bool.and_eq_true] at h
  obtain ⟨⟨-, hadm⟩, h2⟩ := h
  split at h2
  · exact absurd h2 (by simp)
  rename_i k hk
  split at h2
  swap
  · exact absurd h2 (by simp)
  rename_i o ho
  have h0 : o.top = 0 := by simpa using h2
  have hd := derivD_hasDerivAt e0 t m hm
  suffices hv : (derivD m).val e0 t = fD.val e0 t by rwa [hv] at hd
  set g := diffQ ⟨m, []⟩ fD w.intFirst with hg
  have hdm := conds_defined e0 t _ (derivD_conds e0 t m hm)
  have hdef : g.DefinedAt (fun _ => 0) t := by
    cases hb : w.intFirst <;> simp [hg, diffQ, hb, DExpr.DefinedAt, hdm, hdf]
  obtain ⟨κ⟩ := emb_nonempty
  have hκ : κ ιI * κ ιI = -1 := by rw [← map_mul, ιI_mul_ιI, map_neg, map_one]
  have hkh := khyps_of_good κ w.c t k (lower_good κ ιI hκ w.c t g k hk hadm hseg hdef)
  obtain ⟨hdef', hF, hev⟩ := kbridgeκ κ t (LprinK κ) (acDomAt w.c t) k hkh
  obtain ⟨-, -, hsound⟩ := repOfK_sound (L := M (t : ℂ)) k w.rc o ho
  obtain ⟨φ, -, htop⟩ := hsound ((algebraMap ℂ (M (t : ℂ))).comp κ) (acDomAt w.c t).toExpLog (X (t : ℂ)) (X_deriv _) hdef'
  rw [h0, map_zero, hev] at htop
  have hz : ∀ᶠ z in 𝓝 (t : ℂ), cvalκ κ (LprinK κ) k z = (fun _ => (0 : ℂ)) z :=
    eq_nhds_of_mk hF analyticAt_const htop.symm
  obtain ⟨-, eP⟩ := lowerQ_real κ ιI hκ g k hk t hdef
  have z1 : cvalP κ k (t : ℂ) = 0 := by
    have := hz.self_of_nhds; rw [cvalκ_LprinK] at this; simpa using this
  have z2 := eP.self_of_nhds
  have hg0 : g.val (fun _ => 0) t = 0 := by exact_mod_cast z2.symm.trans z1
  cases hb : w.intFirst <;> simp [hg, diffQ, hb, DExpr.val] at hg0 <;> linarith

theorem plain_of_ratY_or {u : DExpr} {w : ParamW} (rX : RatY w.X = true) (rY : RatY w.Y = true) {s : ℝ} (h : At u w s) :
    ∀ e : DExpr, Plain e = true → e.DefinedAt e0 ((w.X).val e0 s) → CondsAt e0 s (defCond (fwd u w e)) := by
  obtain ⟨u1, u2⟩ := uX_spec h.hX u h.ru h.hu
  have cX := plain_conds w.X (.inr rX) h.hX
  have cY := plain_conds w.Y (.inr rY) h.hY
  have ruX : RatY (uX u w) = true := by
    have : ∀ v : DExpr, RatY v = true → RatY (uX v w) = true := by
      intro v
      induction v with
      | x => intro _; exact rX
      | add a b iha ihb | mul a b iha ihb =>
        intro h; simp only [RatY, Bool.and_eq_true] at h
        simpa [uX, Tof.substX, RatY] using And.intro (iha h.1) (ihb h.2)
      | neg a iha | inv a iha | zpow a k iha => intro h; simpa [uX, Tof.substX, RatY] using iha h
      | param i => intro h; exact h
      | rat _ => intro _; rfl
      | _ => intro h; simp [RatY] at h
    exact this u h.ru
  have cu := plain_conds (uX u w) (.inr ruX) u1
  intro e
  induction e with
  | x => intro _ _; exact cX
  | rat q => intro _ _; simp [fwd, defCond, condsAt_nil]
  | add a b iha ihb | mul a b iha ihb =>
    intro hp hd; simp only [Plain, Bool.and_eq_true] at hp
    rw [fwd, defCond, condsAt_append]; exact ⟨iha hp.1 hd.1, ihb hp.2 hd.2⟩
  | neg a iha | exp a iha | sin a iha | cos a iha | arctan a iha => intro hp hd; exact iha hp hd
  | inv a iha | log a iha | tan a iha | cot a iha | sec a iha | csc a iha =>
    intro hp hd; rw [fwd, defCond, condsAt_cons]
    refine ⟨?_, iha hp hd.1⟩
    simp only [Cond.Holds]; rw [(fwd_spec h a hp hd.1).2]; exact hd.2
  | zpow a k iha =>
    intro hp hd; rw [fwd, defCond, condsAt_append]
    refine ⟨?_, iha hp hd.1⟩
    split
    · rename_i hk; rw [condsAt_cons]
      refine ⟨?_, by simp [condsAt_nil]⟩
      simp only [Cond.Holds]; rw [(fwd_spec h a hp hd.1).2]; exact hd.2.resolve_left (by omega)
    · simp [condsAt_nil]
  | rpow a q iha =>
    intro hp hd; rw [fwd]; split
    · rw [defCond, condsAt_append]
      refine ⟨?_, cY⟩
      split
      · rw [condsAt_cons]; exact ⟨h.pos.ne', by simp [condsAt_nil]⟩
      · simp [condsAt_nil]
    · rw [defCond, condsAt_cons]; refine ⟨?_, iha hp hd.1⟩
      simp only [Cond.Holds]; rw [(fwd_spec h a hp hd.1).2]; exact hd.2
  | arcsin a iha =>
    intro hp hd; rw [fwd]; split
    · change CondsAt e0 s (defCond (.mul (.rat 2) (.arctan (.mul (uX u w) (.inv (.add (.rat 1) w.Y))))))
      simp only [defCond, List.nil_append, condsAt_append, condsAt_cons]
      refine ⟨cu, ?_, cY⟩
      simp only [Cond.Holds, DExpr.val]; have := h.pos; push_cast; positivity
    · rw [defCond, condsAt_cons]; refine ⟨?_, iha hp hd.1⟩
      simp only [Cond.Holds]; rw [(fwd_spec h a hp hd.1).2]; exact hd.2
  | arccos a iha =>
    intro hp hd; rw [fwd]; split
    · simp only [Tac, defCond, List.nil_append, condsAt_append, condsAt_cons]
      refine ⟨cY, ?_, cu⟩
      simp only [Cond.Holds, DExpr.val]; rw [u2]; have := (abs_lt.1 h.lt).1
      have h2 : (0 : ℝ) < ((1 : ℚ) : ℝ) + u.val e0 ((w.X).val e0 s) := by push_cast; linarith
      exact h2.ne'
    · rw [defCond, condsAt_cons]; refine ⟨?_, iha hp hd.1⟩
      simp only [Cond.Holds]; rw [(fwd_spec h a hp hd.1).2]; exact hd.2
  | _ => intro hp; simp [Plain] at hp

/-- **AS-S3 (the printed form).** `P` is the formula printed, in `x`, from any producer. If `checkQ` accepts `P`
transformed to `s` against the integrand transformed to `s`, then `P` itself is an antiderivative of the integrand `e`
at every `x` where the parametrization is usable, `P` and `e` are defined, and `σ x` is reachable from the anchor. -/
theorem arc_printed {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e P : DExpr} (he : Plain e = true)
    (hP : Plain P = true) {q : CheckQW} (h : checkQ ⟨fwd u w P, []⟩ (gOf u w e) q = true) {x : ℝ} (hx : ParamAt u w x)
    (hed : e.DefinedAt e0 x) (hPd : P.DefinedAt e0 x)
    (hseg : SegOK q.c (sig u w x) (diffQ ⟨fwd u w P, []⟩ (gOf u w e) q.intFirst)) :
    HasDerivAt (fun t => P.val e0 t) (e.val e0 x) x := by
  obtain ⟨hX, hA⟩ := paramAt_at hw hx
  obtain ⟨rX, rY⟩ := ratXY hw hx
  obtain ⟨g1, g2⟩ := gOf_spec rX hA he (by rw [hX]; exact hed)
  have hd := checkQ_point h (plain_of_ratY_or rX rY hA P hP (by rw [hX]; exact hPd)) g1 hseg
  have hD := (derivX rX hA.hX).1.deriv
  have key := compose_sound u w hw (fun t => e.val e0 t) (fun s => (gOf u w e).val e0 s) (fun s => (fwd u w P).val e0 s)
    (sig u w) (fun _ => rfl) x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 (by rw [hD]; exact g2) hd
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [paramAt_open hw hx, plain_open P hP hPd] with t h1 h2
  obtain ⟨a, b⟩ := paramAt_at hw h1
  have := (fwd_spec b P hP (by rw [a]; exact h2)).2
  rw [a] at this; exact this.symm

/-- **AS-S3 on a set**, in Q3b-S's shape. -/
theorem arc_printed_on {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e P : DExpr} (he : Plain e = true)
    (hP : Plain P = true) {q : CheckQW} (h : checkQ ⟨fwd u w P, []⟩ (gOf u w e) q = true) {I : Set ℝ}
    (hI : ∀ x ∈ I, ParamAt u w x ∧ e.DefinedAt e0 x ∧ P.DefinedAt e0 x ∧
      SegOK q.c (sig u w x) (diffQ ⟨fwd u w P, []⟩ (gOf u w e) q.intFirst)) :
    (⟨P, []⟩ : DForm).AntiderivOn e0 (fun t => e.val e0 t) I :=
  ⟨fun s hs => by simp at hs, fun t => P.val e0 t, ⟨fun _ _ _ => 0, fun j => j.elim0, fun t _ => by simp⟩,
    fun x hx => ⟨(hI x hx).2.2.1, arc_printed hw he hP h (hI x hx).1 (hI x hx).2.1 (hI x hx).2.2.1 (hI x hx).2.2.2⟩⟩

/-! ## AS-S2: notElementary -/

/-- A rational expression has an analytic complex extension with germ in `ℂ(z)`. -/
theorem ratY_ext {s : ℝ} : ∀ e : DExpr, RatY e = true → e.DefinedAt e0 s →
    ∃ (F : ℂ → ℂ) (h : AnalyticAt ℂ F s), mk (s : ℂ) F h.meromorphicAt ∈ ratZ (s : ℂ) ∧ ∀ t : ℝ, F t = (e.val e0 t : ℂ) := by
  have hc : ∀ c : ℂ, mk (s : ℂ) (fun _ => c) (MeromorphicAt.const c _) ∈ ratZ (s : ℂ) := fun c =>
    IntermediateField.algebraMap_mem (ratZ (s : ℂ)) c
  have hinv : ∀ (F : ℂ → ℂ) (h : AnalyticAt ℂ F s), mk (s : ℂ) F h.meromorphicAt ∈ ratZ (s : ℂ) → ∀ h0 : F s ≠ 0,
      mk (s : ℂ) F⁻¹ (h.inv h0).meromorphicAt ∈ ratZ (s : ℂ) := fun F h hm h0 => by
    have := inv_mem hm; rwa [mk_inv (s : ℂ) h h0] at this
  intro e
  induction e with
  | x => intro _ _; exact ⟨id, analyticAt_id, X_mem_ratZ _, fun _ => rfl⟩
  | rat q => intro _ _; exact ⟨fun _ => q, analyticAt_const, hc _, fun _ => by simp [DExpr.val]⟩
  | param i => intro _ _; exact ⟨fun _ => 0, analyticAt_const, hc _, fun _ => by simp [DExpr.val]⟩
  | add a b iha ihb =>
    intro h hd; simp only [RatY, Bool.and_eq_true] at h
    obtain ⟨F, hF, mF, eF⟩ := iha h.1 hd.1; obtain ⟨G, hG, mG, eG⟩ := ihb h.2 hd.2
    exact ⟨F + G, hF.add hG, add_mem mF mG, fun t => by simp [DExpr.val, eF, eG]⟩
  | mul a b iha ihb =>
    intro h hd; simp only [RatY, Bool.and_eq_true] at h
    obtain ⟨F, hF, mF, eF⟩ := iha h.1 hd.1; obtain ⟨G, hG, mG, eG⟩ := ihb h.2 hd.2
    exact ⟨F * G, hF.mul hG, mul_mem mF mG, fun t => by simp [DExpr.val, eF, eG]⟩
  | neg a iha =>
    intro h hd; obtain ⟨F, hF, mF, eF⟩ := iha h hd
    exact ⟨-F, hF.neg, neg_mem mF, fun t => by simp [DExpr.val, eF]⟩
  | inv a iha =>
    intro h hd; obtain ⟨F, hF, mF, eF⟩ := iha h hd.1
    have h0 : F s ≠ 0 := by rw [eF]; exact_mod_cast hd.2
    exact ⟨F⁻¹, hF.inv h0, hinv F hF mF h0, fun t => by simp [DExpr.val, eF]⟩
  | zpow a k iha =>
    intro h hd; obtain ⟨F, hF, mF, eF⟩ := iha h hd.1
    by_cases hk : 0 ≤ k
    · refine ⟨F ^ k.toNat, hF.pow _, pow_mem mF k.toNat, fun t => ?_⟩
      simp only [Pi.pow_apply, DExpr.val, eF]; push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    · have h0 : F s ≠ 0 := by rw [eF]; exact_mod_cast hd.2.resolve_left hk
      refine ⟨F⁻¹ ^ k.natAbs, (hF.inv h0).pow _, pow_mem (hinv F hF mF h0) k.natAbs, fun t => ?_⟩
      simp only [Pi.pow_apply, Pi.inv_apply, DExpr.val, eF]; push_cast
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
  | _ => intro h; simp [RatY] at h

/-- Composition of an elementary function with a rational `X`, analytic and **not constant** near `s₀`. -/
theorem elementaryAt_comp {Xc F : ℂ → ℂ} {s₀ x₀ : ℂ} (h0 : Xc s₀ = x₀) (hX : AnalyticAt ℂ Xc s₀)
    (hr : mk s₀ Xc hX.meromorphicAt ∈ ratZ s₀) (hnc : ¬ ∀ᶠ s in 𝓝 s₀, Xc s = Xc s₀) (hF : AnalyticAt ℂ F x₀)
    (hel : IsElementaryGerm x₀ (mk x₀ F hF.meromorphicAt)) :
    ∃ h : AnalyticAt ℂ (F ∘ Xc) s₀, IsElementaryGerm s₀ (mk s₀ (F ∘ Xc) h.meromorphicAt) := by
  subst h0
  exact ⟨hF.comp hX, elementary_comp hX (punct hX hnc) hr hel⟩

/-- **AS-S2 (notElementary).** If the run answers `notElementary` on the integrand transformed to `s`, then on any real
set `J` containing a point `x` where the parametrization is usable, `e` is defined and `σ x` is reachable from the
anchor, no function elementary on `J` has the integrand (`f`: any analytic function agreeing with `e` near `x`) as its
derivative on `J`.

**What "on `J`" means.** At *each* point `t` of `J`, a neighbourhood is meant, not the point alone: `F` is analytic at `t`
with an elementary germ there, and `F′ = f` on a complex neighbourhood of `t`. So `J = {x}` says "no elementary
antiderivative near `x`", the strongest case: every larger `J` follows from it. (Asking for `F′ = f` at the single point
`x` would exclude nothing: `F(z) = f(x)·z` has it.) `arc_notElementary_near` is the case `{x}`, with `F′ = e` asked only
at the real points near `x`. -/
theorem arc_notElementary_on {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e : DExpr} (he : Plain e = true)
    (pr : ExprK KI → RebaseW KI) (c : ℚ) (hc : AdmQAt c (gOf u w e) = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr (gOf u w e) = .ran k' rc o h .notElementary) {J : Set ℝ} {x : ℝ} (hxJ : x ∈ J)
    (hx : ParamAt u w x) (hed : e.DefinedAt e0 x) (hseg : SegOK c (sig u w x) (gOf u w e))
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f x) (hfe : ∀ᶠ t : ℝ in 𝓝 x, f t = (e.val e0 t : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z := by
  rintro ⟨F, hEO, hd⟩
  obtain ⟨hXx, hA⟩ := paramAt_at hw hx
  obtain ⟨rX, rY⟩ := ratXY hw hx
  set s := sig u w x with hs
  obtain ⟨Xc, hXa, hXr, hXv⟩ := ratY_ext w.X rX hA.hX
  have hXs : Xc (s : ℂ) = (x : ℂ) := by rw [hXv, hXx]
  -- the complex derivative at real points is the real one
  have hder : ∀ t : ℝ, AnalyticAt ℂ Xc t → (w.X).DefinedAt e0 t → deriv Xc t = ((derivD w.X).val e0 t : ℂ) := by
    intro t h1 h2
    have a := h1.differentiableAt.hasDerivAt.comp_ofReal
    have b := (derivX rX h2).1.ofReal_comp
    simp only [hXv] at a
    exact a.unique b
  have hne : (derivD w.X).val e0 s ≠ 0 := by
    have hw' := hw; simp only [checkParam, Bool.and_eq_true] at hw'
    have := (X_sigma_near hw'.2 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1).2
    rw [← (derivX rX hA.hX).1.deriv]; exact this
  have hnc : ¬ ∀ᶠ z in 𝓝 (s : ℂ), Xc z = Xc s := fun hcst => by
    have h1 : deriv Xc s = 0 := by rw [Filter.EventuallyEq.deriv_eq hcst]; simp
    rw [hder s hXa hA.hX] at h1; exact hne (by exact_mod_cast h1)
  obtain ⟨hF, hel⟩ := hEO x hxJ
  obtain ⟨hFX, hFe⟩ := elementaryAt_comp hXs hXa hXr hnc hF hel
  have hcX : Tendsto Xc (𝓝 (s : ℂ)) (𝓝 (x : ℂ)) := by rw [← hXs]; exact hXa.continuousAt
  have hfX : AnalyticAt ℂ (fun z => f (Xc z) * deriv Xc z) s :=
    (AnalyticAt.comp (g := f) (by rw [hXs]; exact hf) hXa).mul hXa.deriv
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 s) (𝓝 (s : ℂ)) := Complex.continuous_ofReal.continuousAt
  have hXR : Tendsto (fun t => (w.X).val e0 t) (𝓝 s) (𝓝 x) := by
    have := (rat_cont rX hA.hX).continuousAt.tendsto; rwa [hXx] at this
  refine runQ_notElementary_on_at pr (gOf u w e) c hc k' rc o h hr (J := {s}) (s := s) rfl hseg
    (gOf_spec rX hA he (by rw [hXx]; exact hed)).1 _ hfX ?_ ⟨F ∘ Xc, ?_, ?_⟩
  · filter_upwards [at_near hw hA rX rY, hXR.eventually hfe, hXR.eventually (plain_open e he hed),
      hcast.eventually hXa.eventually_analyticAt] with t h1 h2 h3 h4
    rw [hder t h4 h1.hX, hXv, h2, (gOf_spec rX h1 he h3).2]; push_cast; rfl
  · intro t ht; obtain rfl : t = s := ht; exact ⟨hFX, hFe⟩
  · intro t ht; obtain rfl : t = s := ht
    filter_upwards [hcX.eventually (hd x hxJ), hcX.eventually hF.eventually_analyticAt, hXa.eventually_analyticAt] with z h1 h2 h3
    rw [deriv_comp z h2.differentiableAt h3.differentiableAt, h1]
/-- **AS-S2 at a point.** No `F` with an elementary germ at `x` has `F′ = e` at the real points near `x`. -/
theorem arc_notElementary_near {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e : DExpr} (he : Plain e = true)
    (pr : ExprK KI → RebaseW KI) (c : ℚ) (hc : AdmQAt c (gOf u w e) = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr (gOf u w e) = .ran k' rc o h .notElementary) {x : ℝ}
    (hx : ParamAt u w x) (hed : e.DefinedAt e0 x) (hseg : SegOK c (sig u w x) (gOf u w e)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn {x} F ∧ ∀ᶠ t : ℝ in 𝓝 x, deriv F t = (e.val e0 t : ℂ) := by
  rintro ⟨F, hE, hd⟩
  obtain ⟨hF, -⟩ := hE x rfl
  exact arc_notElementary_on hw he pr c hc k' rc o h hr (J := {x}) rfl hx hed hseg (deriv F) hF.deriv hd
    ⟨F, hE, fun _ _ => Eventually.of_forall fun _ => rfl⟩

/-- The point alone is not what is meant: a derivative with the right value at the single point `x` always exists. -/
theorem derivative_at_one_point (f : ℂ → ℂ) (x : ℝ) : ∃ F : ℂ → ℂ, ElementaryOn {x} F ∧ deriv F x = f x := by
  refine ⟨fun z => f x * z, fun s hs => ?_, by simp⟩
  have ha : AnalyticAt ℂ (fun z : ℂ => f x * z) s := by fun_prop
  refine ⟨ha, 0, Fin.elim0, fun i => i.elim0, IntermediateField.algebraMap_mem _
    (⟨mk (s : ℂ) (fun z => f x * z) ha.meromorphicAt, ?_⟩ : ratZ (s : ℂ))⟩
  exact mul_mem (IntermediateField.algebraMap_mem (ratZ (s : ℂ)) (f x)) (X_mem_ratZ _)

end Risch.Analytic.ArcG0
#print axioms Risch.Analytic.ArcG0.arcsin_eq_two_arctan
#print axioms Risch.Analytic.ArcG0.arccos_eq_two_arctan
#print axioms Risch.Analytic.ArcG0.compose_sound
#print axioms Risch.Analytic.ArcG0.arc_notElementary_on
#print axioms Risch.Analytic.ArcG0.arc_printed_on
#print axioms Risch.Analytic.ArcG0.arc_notElementary_near
#print axioms Risch.Analytic.ArcG0.derivative_at_one_point
