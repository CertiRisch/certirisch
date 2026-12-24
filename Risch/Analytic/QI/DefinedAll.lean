import Risch.Analytic.QI.ArcSound

/-!
# Formulas defined at every real point (ADR 0076 §16.5)

`definedEverywhere d`: a check that `d` is defined on the whole line, for every value of its parameters. One check for the
two places that need it: the arguments in `segAll` (ADR 0076 §16), and the tool's "every real x" (ADR 0070 §28.31).
-/

set_option autoImplicit false
namespace Risch.Analytic.ArcG0
open Risch Risch.Printed Risch.Display Risch.Analytic Risch.Analytic.QI Risch.Analytic.AC1 Risch.M2I Filter Topology

/-- `p = k·(1 + s²)ʲ`, `k ≠ 0`: no real root. -/
def noRoot (p : Poly ℚ) : Bool :=
  p.leadingCoeff != 0 && p == CompPoly.CPolynomial.C p.leadingCoeff *
    (1 + CompPoly.CPolynomial.X * CompPoly.CPolynomial.X) ^ (p.natDegree / 2)

/-- A rational expression with no zero, by its numerator in `ℚ(s)`. -/
def nz (a : DExpr) : Bool := match evalR sVar 0 a with | some v => noRoot v.num | none => false

/-- A condition with a reason to hold at every real point: a nonzero, or positive, rational constant, or a divisor without
parameters whose numerator is `k·(1 + x²)ʲ` (`nz` reads a parameter as 0, so `Plain` must exclude them). -/
def condEverywhere : Cond → Bool
  | .ne0 (.rat q) => q != 0
  | .ne0 a => Plain a && nz a
  | .pos (.rat q) => 0 < q
  | _ => false

/-- **`definedEverywhere`:** each condition of the formula (`defCond`) passes `condEverywhere`. -/
def definedEverywhere (d : DExpr) : Bool := (defCond d).all condEverywhere

theorem noRoot_ne {p : Poly ℚ} (h : noRoot p = true) (t : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) t p.toPoly ≠ 0 := by
  simp only [noRoot, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  have hl := h.1
  rw [h.2]
  have e : (CompPoly.CPolynomial.C p.leadingCoeff *
      (1 + CompPoly.CPolynomial.X * CompPoly.CPolynomial.X) ^ (p.natDegree / 2) : Poly ℚ).toPoly =
      Polynomial.C p.leadingCoeff * (1 + Polynomial.X * Polynomial.X) ^ (p.natDegree / 2) := by
    simp [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.toPoly_add,
      CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.X_toPoly, CompPoly.CPolynomial.toPoly_one]
  rw [e, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  exact mul_ne_zero (by simpa using hl) (pow_ne_zero _ (by nlinarith [mul_self_nonneg t]))

/-- A plain formula read in `ℚ(s)`: its value times the denominator is the numerator, wherever it is defined. -/
theorem evalR_mul {a : DExpr} {v : RatFn ℚ} (hv : evalR sVar 0 a = some v) {t : ℝ} (hd : a.DefinedAt e0 t) :
    a.val e0 t * Polynomial.eval₂ (algebraMap ℚ ℝ) t v.den.toPoly = Polynomial.eval₂ (algebraMap ℚ ℝ) t v.num.toPoly := by
  have hc := (rat_cont (ratY_evalR a v hv) hd).continuousAt
  have k : ∀ᶠ s in 𝓝[≠] t, a.val e0 s = ev s v.toRatFunc :=
    evalR_val (env := fun _ _ => 0) (Eventually.of_forall fun t => (ev_X t).symm)
      (Eventually.of_forall fun t => by simp [ev_zero]) a v hv
  have key : ∀ᶠ s in 𝓝[≠] t, a.val e0 s * Polynomial.eval₂ (algebraMap ℚ ℝ) s v.den.toPoly =
      Polynomial.eval₂ (algebraMap ℚ ℝ) s v.num.toPoly := by
    filter_upwards [k, ev_mul v.toRatFunc (algebraMap (Polynomial ℚ) (RatFunc ℚ) v.den.toPoly) t] with s h1 h2
    rw [RatFn.toRatFunc_def, div_mul_cancel₀ _ (RatFn.ι_ne_zero v.den_ne_zero)] at h2
    simp only [ev, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply] at h2
    rw [h1, h2, ev, RatFn.toRatFunc_def]
  have hp : ∀ p : Polynomial ℚ, ContinuousAt (fun s : ℝ => Polynomial.eval₂ (algebraMap ℚ ℝ) s p) t := fun p => by
    simp only [← Polynomial.eval_map]; exact (p.map (algebraMap ℚ ℝ)).continuous.continuousAt
  exact tendsto_nhds_unique (l := 𝓝[≠] t) (((hc.mul (hp v.den.toPoly)).tendsto.mono_left nhdsWithin_le_nhds).congr' key)
    ((hp v.num.toPoly).tendsto.mono_left nhdsWithin_le_nhds)

theorem nz_ne {a : DExpr} (h : nz a = true) {t : ℝ} (hd : a.DefinedAt e0 t) : a.val e0 t ≠ 0 := by
  unfold nz at h
  split at h
  swap
  · simp at h
  rename_i v hv
  intro h0
  exact noRoot_ne h t (by rw [← evalR_mul hv hd, h0, zero_mul])

/-- Without parameters, the value and the domain do not depend on them. -/
theorem plain_env (env : ℕ → ℝ) (t : ℝ) : ∀ a : DExpr, Plain a = true →
    a.val env t = a.val e0 t ∧ (a.DefinedAt env t ↔ a.DefinedAt e0 t) := by
  intro a
  induction a with
  | x | rat _ => intro _; exact ⟨rfl, Iff.rfl⟩
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [Plain, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := And.intro (iha h.1) (ihb h.2)
    exact ⟨by simp only [DExpr.val, a1, b1], by simp only [DExpr.DefinedAt, a2, b2]⟩
  | neg a ih | inv a ih | zpow a _ ih | rpow a _ ih | exp a ih | log a ih | sin a ih | cos a ih | tan a ih | cot a ih
  | sec a ih | csc a ih | arctan a ih | arcsin a ih | arccos a ih =>
    intro h; obtain ⟨a1, a2⟩ := ih h
    exact ⟨by simp only [DExpr.val, a1], by simp only [DExpr.DefinedAt, a1, a2]⟩
  | _ => intro h; simp [Plain] at h

/-- One condition, given that its argument is defined. -/
theorem condEverywhere_ne0 {a : DExpr} (h : condEverywhere (.ne0 a) = true) (env : ℕ → ℝ) {t : ℝ}
    (hd : a.DefinedAt env t) : a.val env t ≠ 0 := by
  by_cases hq : ∃ q, a = .rat q
  · obtain ⟨q, rfl⟩ := hq; simpa [condEverywhere, DExpr.val] using h
  · have h' : (Plain a && nz a) = true := by
      cases a <;> first | exact h | exact absurd ⟨_, rfl⟩ hq
    simp only [Bool.and_eq_true] at h'
    obtain ⟨e1, e2⟩ := plain_env env t a h'.1
    rw [e1]; exact nz_ne h'.2 (e2.1 hd)

theorem condEverywhere_pos {a : DExpr} (h : condEverywhere (.pos a) = true) (env : ℕ → ℝ) (t : ℝ) : 0 < a.val env t := by
  cases a <;> simp_all [condEverywhere, DExpr.val]

/-- **`definedEverywhere` is sound:** every condition of the formula holds at every real point, for every value of the
parameters; so the formula is defined there (`conds_defined`). -/
theorem definedEverywhere_sound (env : ℕ → ℝ) (t : ℝ) :
    ∀ {d : DExpr}, definedEverywhere d = true → CondsAt env t (defCond d) := by
  intro d
  induction d with
  | x | param _ | rat _ | pi => intro _; simp [defCond, condsAt_nil]
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [definedEverywhere, defCond, List.all_append, Bool.and_eq_true] at h
    rw [defCond, condsAt_append]; exact ⟨iha h.1, ihb h.2⟩
  | neg a ih | exp a ih | sin a ih | cos a ih | sinh a ih | cosh a ih | tanh a ih | sech a ih | arctan a ih => exact ih
  | inv a ih | abs a ih | coth a ih | csch a ih =>
    intro h; simp only [definedEverywhere, defCond, List.all_cons, Bool.and_eq_true] at h
    rw [defCond, condsAt_cons]
    exact ⟨condEverywhere_ne0 h.1 env (conds_defined env t _ (ih h.2)), ih h.2⟩
  | zpow a k ih =>
    intro h; simp only [definedEverywhere, defCond, List.all_append, Bool.and_eq_true] at h
    rw [defCond, condsAt_append]; refine ⟨?_, ih h.2⟩
    by_cases hk : k < 0
    · have h1 := h.1; simp only [hk, ite_true, List.all_cons, List.all_nil, Bool.and_true] at h1
      simp only [hk, ite_true, condsAt_cons, condsAt_nil, and_true]
      exact condEverywhere_ne0 h1 env (conds_defined env t _ (ih h.2))
    · simp [hk, condsAt_nil]
  | rpow a _ ih | log a ih =>
    intro h; simp only [definedEverywhere, defCond, List.all_cons, Bool.and_eq_true] at h
    rw [defCond, condsAt_cons]; exact ⟨condEverywhere_pos h.1 env t, ih h.2⟩
  | y => intro h; simp [definedEverywhere, defCond, condEverywhere] at h
  | _ => intro h; simp [definedEverywhere, defCond, condEverywhere] at h

end Risch.Analytic.ArcG0
