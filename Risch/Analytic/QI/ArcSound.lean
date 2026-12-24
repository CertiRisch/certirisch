import Risch.Analytic.QI.ArcDefs
import Risch.Analytic.QI.RealNV

/-!
# ADR 0076 §16: arcsin/arccos at genus 0, the proofs (AS-S0, AS-S1′, AS-S2, AS-S3)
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
    (Polynomial.finite_setOfPred_isRoot hp').subset Set.sdiff_subset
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

theorem derivX {w : ParamW} (rX : RatY w.X = true) {s : ℝ} (hX : (w.X).DefinedAt e0 s) :
    HasDerivAt (fun t => (w.X).val e0 t) ((derivD w.X).val e0 s) s ∧ (derivD w.X).DefinedAt e0 s :=
  have hc := plain_conds w.X (.inr rX) hX
  ⟨derivD_hasDerivAt e0 s w.X hc, conds_defined e0 s _ (derivD_conds e0 s w.X hc)⟩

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

/-! ## `checkQ` at one point -/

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

/-! ## Rational expressions as germs, and elementary germs under `X` -/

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

/-- The point alone is not what is meant: a derivative with the right value at the single point `x` always exists. -/
theorem derivative_at_one_point (f : ℂ → ℂ) (x : ℝ) : ∃ F : ℂ → ℂ, ElementaryOn {x} F ∧ deriv F x = f x := by
  refine ⟨fun z => f x * z, fun s hs => ?_, by simp⟩
  have ha : AnalyticAt ℂ (fun z : ℂ => f x * z) s := by fun_prop
  refine ⟨ha, 0, Fin.elim0, fun i => i.elim0, IntermediateField.algebraMap_mem _
    (⟨mk (s : ℂ) (fun z => f x * z) ha.meromorphicAt, ?_⟩ : ratZ (s : ℂ))⟩
  exact mul_mem (IntermediateField.algebraMap_mem (ratZ (s : ℂ)) (f x)) (X_mem_ratZ _)

end Risch.Analytic.ArcG0
