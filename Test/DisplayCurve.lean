import Risch.Display.Curve

/-!
# ADR 0074 §17.4: the curve checker's guards and controls, the counterexample to the four-condition `IsBranch`, and
the degenerate-size probes (moved from the scratch draft `~/scratch/dexpr-y/DraftAll3.lean`)

- Guards: the Bring radical `y⁵ + y = x` (the page's button) accepted with its witness; controls each refused for the
  reason it tests (rule 9, 9b: the review's forgery among them, mutation row M15).
- `hasDerivAt_needs_coeffs` (the lead, 2026-12-23: a permanent test): with a coefficient of `F` undefined at a point
  of `I`, the four old conditions hold and the implicit derivative is wrong; the fifth condition excludes it.
- Probes: no branch exists for an empty, a `y`-free or a zero `F`.
-/

open Polynomial Risch Risch.Printed Risch.Display

namespace Risch.Display.Curve
open Risch Risch.Printed Risch.Display

/-! ## Guards: the Bring radical `y⁵ + y = x` (the page's button) -/

def bring : CurveC := ⟨[-X0, 1, 0, 0, 0, 1]⟩
-- W = (F_y)⁻¹ mod F, by the extended Euclidean algorithm (sympy, untrusted: the check multiplies)
def Dq : Lvl 0 := q 3125 * X0 ^ 4 + q 256
def bringW : RElt := [q 256 / Dq, q 625 * X0 ^ 3 / Dq, q 500 * X0 ^ 2 / Dq, q 400 * X0 / Dq, q 320 / Dq]
-- the tool's display (5/6)·x·y − (1/3)·y², integrand y
def bringD : DForm := ⟨.add (.mul (.rat (5 / 6)) (.mul .x .y)) (.mul (.rat (-1 / 3)) (.zpow .y 2)), []⟩

#guard checkC bringD .y bring bringW []
-- the honest form the lead gave, (5/6)·y⁶ + (1/2)·y², also passes (it is equal on the curve)
#guard checkC ⟨.add (.mul (.rat (5 / 6)) (.zpow .y 6)) (.mul (.rat (1 / 2)) (.zpow .y 2)), []⟩ .y bring bringW []

/-! ## Controls (each refused for the reason it tests) -/

-- a wrong coefficient (5/6 → 1/2): the derivative is not y
#guard !checkC ⟨.add (.mul (.rat (1 / 2)) (.mul .x .y)) (.mul (.rat (-1 / 3)) (.zpow .y 2)), []⟩ .y bring bringW []
-- a constant added is fine (derivative 0) -- control that the check is not over-strict
#guard checkC ⟨.add bringD.main (.rat 7), []⟩ .y bring bringW []
-- a wrong witness: W = 1, W = 0, W off by a factor
#guard !checkC bringD .y bring [1] []
#guard !checkC bringD .y bring [] []
#guard !checkC bringD .y bring (bringW.map (· * q 2)) []
-- a degenerate curve: F free of y (n = 0), and a zero leading coefficient
#guard !checkC bringD .y ⟨[-X0]⟩ [1] []
#guard !checkC bringD .y ⟨[-X0, 1, 0, 0, 0, 0]⟩ bringW []
-- (a display with root sums is refused by `d.sums.isEmpty`; no guard: a `RootSum` holds a `ℚ[X]`, which compiled
-- code cannot build, step 0's computability check)
-- the analytic session's forgery (2026-12-23; rule 9b, a permanent guard): on y² = x, the witness y⁻¹ + F
-- (unreduced, length 3 > n) made `checkC` accept −x²/2 + 2y as an antiderivative of 1/y; refused since the fix
def sq : CurveC := ⟨[-X0, 0, 1]⟩
def sqW : RElt := [0, q (1 / 2) / X0]
#guard checkC ⟨.mul (.rat 2) .y, []⟩ (.inv .y) sq sqW [[0, 1 / X0]]
#guard checkC ⟨.mul (.rat 2) .y, []⟩ (.inv .y) sq sqW [[-X0, 1 / X0, 1]]   -- the same witness unreduced: still honest
#guard !checkC ⟨.add (.mul (.rat (-1 / 2)) (.zpow .x 2)) (.mul (.rat 2) .y), []⟩ (.inv .y) sq sqW [[-X0, 1 / X0, 1]]
-- y′ on y² = x is y/(2x): the honest claim d/dx y = y/(2x) passes; the false d/dx y = y/x is refused because its
-- coefficient of y is wrong (M7: not only the constant coefficient is compared), and with the witness W = y/x that
-- makes y′ come out as y/x it is refused because W is not (F_y)⁻¹ (M1: the witness check)
#guard checkC ⟨.y, []⟩ (.mul .y (.inv (.mul (.rat 2) .x))) sq sqW []
#guard !checkC ⟨.y, []⟩ (.mul .y (.inv .x)) sq sqW []
#guard !checkC ⟨.y, []⟩ (.mul .y (.inv .x)) sq [0, 1 / X0] []
-- a rational (non-polynomial) coefficient is refused
#guard !checkC ⟨.mul (.rat 2) .y, []⟩ (.inv .y) ⟨[-(1 / X0), 0, 1]⟩ sqW [[0, X0]]
-- degree 1 in y (the graph y = 2x): ∫ y dx = x² is checked as in ℚ(x)
#guard checkC ⟨.zpow .x 2, []⟩ .y ⟨[-(q 2 * X0), 1]⟩ [1] []
#guard !checkC ⟨.zpow .x 3, []⟩ .y ⟨[-(q 2 * X0), 1]⟩ [1] []

end Risch.Display.Curve

/-! ## The counterexample to the four-condition `IsBranch` (the lead, 2026-12-23: a permanent test)

`F = F₀ + y + (4/x)·y² − (4/x)·y³ + (1/x)·y⁴`, `F₀ = −(2 + x) − x·(2 + x)²`, `I = (−1/2, 1/2)`, `yb t = 2 + t`. The first four
conditions of `IsBranch` hold (at `t = 0` only because `evalQ` reads the coefficients `c/x` as `0` there), yet
`yb′(0) = 1` while `−F_x/F_y` at `(0, 2)` is `5`. The fifth condition (coefficients defined on `I`) fails at `0`. -/

namespace Risch.Display.Curve
open Risch Risch.Printed Risch.Display Risch.G0K Polynomial

theorem evalQ_of_not_good {c : Lvl 0} {t : ℝ} (h : ¬ GoodQ t c) : evalQ c t = 0 := by
  rw [evalQ_eq, RatFunc.eval]
  simp only [GoodQ, GoodG, not_not] at h
  rw [h, div_zero]

theorem X0_ne : X0 ≠ 0 := by
  intro h; have := congrArg toRK h; rw [X0, toRK_x, map_zero] at this; exact RatFunc.X_ne_zero this

theorem pole_not_good {c : ℚ} (hc : c ≠ 0) : ¬ GoodQ 0 (q c * X0⁻¹) := by
  intro h
  have m := goodQ_mul 0 h (good_x 0).1
  rw [inv_mul_cancel_right₀ X0_ne, (good_q 0 c).2] at m
  rw [(good_x 0).2, mul_zero] at m
  exact hc (by exact_mod_cast m.2)

theorem pole_good {c : ℚ} {t : ℝ} (ht : t ≠ 0) : GoodQ t (q c * X0⁻¹) ∧ evalQ (q c * X0⁻¹) t = c / t := by
  have i := goodQ_inv t (good_x t).1 (by rw [(good_x t).2]; exact ht)
  have m := goodQ_mul t (good_q t c).1 i.1
  exact ⟨m.1, by rw [m.2, i.2, (good_q t c).2, (good_x t).2, div_eq_mul_inv]⟩

/-- `D(c/x) = −c/x²` is not defined at `0` either. -/
theorem dpole_not_good {c : ℚ} (hc : c ≠ 0) : ¬ GoodQ 0 ((TowerK.base : TowerK ℚ 0).D (q c * X0⁻¹)) := by
  intro h
  have hD : toRK ((TowerK.base : TowerK ℚ 0).D (q c * X0⁻¹)) =
      -(RatFunc.C c) * (RatFunc.X ^ 2)⁻¹ := by
    have e : toRK (q c * X0⁻¹) = RatFunc.mk (Polynomial.C c) Polynomial.X := by
      rw [map_mul, map_inv₀, q, X0, toRK_const, toRK_x, RatFunc.mk_eq_div, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, div_eq_mul_inv]
    rw [toRK_D (K := ℚ), e]
    show ratDeriv (RatFunc.mk (Polynomial.C c) Polynomial.X) = _
    rw [ratDeriv_mk _ _ Polynomial.X_ne_zero, ratDerivAux]
    simp only [derivative_C, derivative_X, map_zero, map_one, zero_mul, mul_one, zero_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, div_eq_mul_inv]
  have hx2 : GoodG (algebraMap ℚ ℝ) 0 (RatFunc.X ^ 2 : RatFunc ℚ) := (goodG_pow _ _ (goodG_X _ _).1 2).1
  have m := goodG_mul (algebraMap ℚ ℝ) (0 : ℝ) (show GoodG _ _ (toRK _) from h) hx2
  rw [hD, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 RatFunc.X_ne_zero), mul_one] at m
  have e2 := m.2
  rw [(goodG_pow _ _ (goodG_X _ _).1 2).2, (goodG_X _ _).2] at e2
  have : RatFunc.eval (algebraMap ℚ ℝ) (0 : ℝ) (-(RatFunc.C c)) = -(c : ℝ) := by
    rw [(goodG_neg _ _ (goodG_C _ _ c).1).2, (goodG_C _ _ c).2]; rfl
  rw [this] at e2; simp at e2; exact hc e2

/-- The value of `D c` at `t`, from any formula for `evalQ c` near `t` (`hasDerivAt_evalQ` and uniqueness). -/
theorem evalQ_D_of {c : Lvl 0} {t d : ℝ} (hc : GoodQ t c) {g : ℝ → ℝ} (hg : ∀ s, evalQ c s = g s)
    (hd : HasDerivAt g d t) : evalQ ((TowerK.base : TowerK ℚ 0).D c) t = d := by
  have := hasDerivAt_evalQ c t hc
  rw [show (fun s => evalQ c s) = g from funext hg] at this
  exact this.unique hd

def F0c : Lvl 0 := -(q 2 + X0) - X0 * (q 2 + X0) ^ 2
def Cbad : CurveQ := ⟨[F0c, q 1, q 4 * X0⁻¹, q (-4) * X0⁻¹, q 1 * X0⁻¹]⟩

theorem F0c_good (t : ℝ) : GoodQ t F0c ∧ evalQ F0c t = -(2 + t) - t * (2 + t) ^ 2 := by
  have a := goodQ_add t (good_q t 2).1 (good_x t).1
  have sq := goodQ_mul t a.1 a.1
  have m := goodQ_mul t (good_x t).1 sq.1
  have n1 := goodQ_neg t a.1
  have n2 := goodQ_neg t m.1
  have s := goodQ_add t n1.1 n2.1
  rw [F0c, sub_eq_add_neg, pow_two]
  refine ⟨s.1, ?_⟩
  rw [s.2, n1.2, n2.2, m.2, sq.2, a.2, (good_q t 2).2, (good_x t).2]; push_cast; ring

/-- **The counterexample** (a permanent test): the four conditions hold, the implicit derivative is wrong, and the
fifth condition rules it out. -/
theorem hasDerivAt_needs_coeffs :
    (IsOpen (Set.Ioo (-1/2 : ℝ) (1/2)) ∧ ContinuousOn (fun t : ℝ => 2 + t) (Set.Ioo (-1/2) (1/2)) ∧
      ∀ t ∈ Set.Ioo (-1/2 : ℝ) (1/2), Cbad.ev t (2 + t) = 0 ∧ Cbad.evy t (2 + t) ≠ 0) ∧
    ¬ HasDerivAt (fun t : ℝ => 2 + t) (-(Cbad.evx 0 (2 + 0)) / Cbad.evy 0 (2 + 0)) 0 ∧
    ¬ IsBranch Cbad (Set.Ioo (-1/2) (1/2)) (fun t => 2 + t) := by
  have p0 : ∀ c : ℚ, c ≠ 0 → evalQ (q c * X0⁻¹) 0 = 0 := fun c hc => evalQ_of_not_good (pole_not_good hc)
  have hs : ∀ f : Fin Cbad.F.length → ℝ, ∑ i, f i = f ⟨0, by simp [Cbad]⟩ + f ⟨1, by simp [Cbad]⟩ + f ⟨2, by simp [Cbad]⟩ + f ⟨3, by simp [Cbad]⟩ +
      f ⟨4, by simp [Cbad]⟩ := fun f => Fin.sum_univ_five f
  have hev0 : Cbad.ev 0 (2 + 0) = 0 := by
    rw [CurveQ.ev, hs]; simp [Cbad, (F0c_good 0).2, (good_q 0 1).2, p0 4 (by norm_num),
      p0 (-4) (by norm_num), p0 1 (by norm_num)]
  have hevy0 : Cbad.evy 0 (2 + 0) = 1 := by
    rw [CurveQ.evy, hs]; simp [Cbad, (good_q 0 1).2, p0 4 (by norm_num), p0 (-4) (by norm_num),
      p0 1 (by norm_num)]
  refine ⟨⟨isOpen_Ioo, (continuous_const.add continuous_id).continuousOn, fun t ht => ?_⟩, ?_, ?_⟩
  · rcases eq_or_ne t 0 with rfl | h0
    · exact ⟨hev0, by rw [hevy0]; exact one_ne_zero⟩
    · obtain ⟨ht1, ht2⟩ := ht
      constructor
      · rw [CurveQ.ev, hs]
        simp [Cbad, (F0c_good t).2, (good_q t 1).2, (pole_good (c := 4) h0).2, (pole_good (c := -4) h0).2,
          (pole_good (c := 1) h0).2]
        field_simp; ring
      · have e : Cbad.evy t (2 + t) = 1 + 4 * (2 + t) * (1 + t) := by
          rw [CurveQ.evy, hs]
          simp [Cbad, (F0c_good t).2, (good_q t 1).2, (pole_good (c := 4) h0).2, (pole_good (c := -4) h0).2,
            (pole_good (c := 1) h0).2]
          field_simp; ring
        rw [e]; nlinarith
  · intro hd
    have hx : Cbad.evx 0 (2 + 0) = -5 := by
      have d0 : evalQ ((TowerK.base : TowerK ℚ 0).D F0c) 0 = -5 := by
        have h1 : HasDerivAt (fun s : ℝ => 2 + s) 1 0 := (hasDerivAt_id 0).const_add 2
        have h2 := h1.neg.sub ((hasDerivAt_id 0).mul (h1.pow 2))
        refine evalQ_D_of (F0c_good 0).1 (fun s => (F0c_good s).2) ?_
        convert h2 using 1 <;> [rfl; norm_num]
      have d1 : evalQ ((TowerK.base : TowerK ℚ 0).D (q 1)) 0 = 0 :=
        evalQ_D_of (good_q 0 1).1 (fun s => (good_q s 1).2) (hasDerivAt_const 0 _)
      have dp : ∀ c : ℚ, c ≠ 0 → evalQ ((TowerK.base : TowerK ℚ 0).D (q c * X0⁻¹)) 0 = 0 :=
        fun c hc => evalQ_of_not_good (dpole_not_good hc)
      rw [CurveQ.evx, hs]; simp [-Derivation.leibniz, Cbad, d0, d1, dp 4 (by norm_num), dp (-4) (by norm_num),
        dp 1 (by norm_num)]
    rw [hx, hevy0] at hd
    have h1 : HasDerivAt (fun t : ℝ => 2 + t) 1 0 := (hasDerivAt_id 0).const_add 2
    have := hd.unique h1; norm_num at this
  · rintro ⟨-, -, -, h5⟩
    have := h5 0 (by norm_num) (q 1 * X0⁻¹) (by simp [Cbad])
    exact pole_not_good one_ne_zero ((goodQ_iff_denNe0 (fun _ => 0) _ 0).mpr this)

end Risch.Display.Curve

/-! ## Probes on the amended `IsBranch` (degenerate sizes: no branch exists for an empty or `y`-free `F`) -/

namespace Risch.Display.Curve
open Risch Risch.Printed

theorem not_branch_empty {I : Set ℝ} (hI : I.Nonempty) (yb : ℝ → ℝ) : ¬ IsBranch ⟨[]⟩ I yb := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨t, ht⟩ := hI
  exact (h t ht).2 (by simp [CurveQ.evy])

theorem not_branch_yfree {I : Set ℝ} (hI : I.Nonempty) (c : Lvl 0) (yb : ℝ → ℝ) : ¬ IsBranch ⟨[c]⟩ I yb := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨t, ht⟩ := hI
  exact (h t ht).2 (by simp [CurveQ.evy])

/-- The zero curve (all coefficients `0`): no branch either (`F_y ≡ 0`). -/
theorem not_branch_zero {I : Set ℝ} (hI : I.Nonempty) (yb : ℝ → ℝ) : ¬ IsBranch ⟨[0, 0, 0]⟩ I yb := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨t, ht⟩ := hI
  exact (h t ht).2 (by simp [CurveQ.evy, Fin.sum_univ_three, evalQ_zero t])

end Risch.Display.Curve

#print axioms Risch.Printed.IsBranch.hasDerivAt
#print axioms Risch.Display.Curve.checkC_antiderivAlongY
#print axioms Risch.Display.Curve.hasDerivAt_needs_coeffs
