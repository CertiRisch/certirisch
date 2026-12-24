import Risch.Analytic.QI.Adm
import Risch.Rational.RatFn

/-!
# ADR 0076 §16: arcsin/arccos at genus 0 (frozen draft v1, for sign-off; 2026-12-23)

For `|v| < 1`, `w = √(1 − v²)`: `arcsin v = 2·arctan(v/(1 + w))`, `arccos v = 2·arctan(w/(1 + v))` (AS-S0). For an
integrand `f(x, √(1 − u²), arcsin u)` (or arccos; not both), `u` a rational function of `x`, and a rational
parametrization `(X(s), Y(s))` of the genus-0 curve `y² = 1 − u(x)²` with inverse `S(x, y)` (a witness, checked), the
integrand in `s` is `g(s) = f(X, Y, 2·arctan T)·X′`, `T = u(X)/(1 + Y)`, in ADR 0076 §13's class; the answer is
`G ∘ σ`, `σ(x) = S(x, √(1 − u²))`. The rest of `f` may contain `exp`, `log`, trigonometric functions of `x` (they
become functions of `X(s)`) and `√(1 − u²)` itself (it becomes `Y(s)`).
-/

set_option autoImplicit false

namespace Risch.Analytic.ArcG0

open Risch Risch.Printed

/-! ## Definitions (for sign-off) -/

/-- **AS-D1.** Which inverse function, with its argument `u`. -/
inductive Arc where
  | asin (u : DExpr)
  | acos (u : DExpr)

/-- The arcsin/arccos nodes of an expression (their arguments). -/
def arcs : DExpr → List Arc
  | .arcsin a => .asin a :: arcs a
  | .add a b | .mul a b => arcs a ++ arcs b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
  | .arctan a | .rpow a _ => arcs a
  | _ => []

/-- `u` is a rational function of `x` (no transcendental node, no parameter). -/
def IsRat : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => IsRat a && IsRat b
  | .neg a | .inv a | .zpow a _ => IsRat a
  | _ => false

/-- Structural equality on rational expressions (`DExpr` has no `BEq`). -/
def sameR : DExpr → DExpr → Bool
  | .x, .x => true
  | .rat p, .rat q => p == q
  | .add a b, .add c d | .mul a b, .mul c d => sameR a c && sameR b d
  | .neg a, .neg b | .inv a, .inv b => sameR a b
  | .zpow a k, .zpow b l => k == l && sameR a b
  | _, _ => false

/-- **AS-D1 `InArcG0 e`** (the fragment): one inverse function, always with the same rational argument `u`
(arcsin and arccos together refused: π). (`DExpr` has no `arccos` node yet: the draft treats `arcsin`; arccos enters
with its node, ADR 0072's semantics `Real.arccos`, as a §16 addition at the build.) -/
def InArcG0 (e : DExpr) : Option DExpr :=
  match arcs e with
  | [] => none
  | .asin u :: rest => if IsRat u && rest.all (fun a => match a with | .asin v => sameR v u | _ => false) then some u
    else none
  | .acos _ :: _ => none

/-- **AS-W `ParamW`** (a witness, rule 9c): `X(s)`, `Y(s)` as rational expressions in `s` (written with `.x` for `s`),
and `S(x, y)` with `.x` for `x` and `.param 0` for `y`. -/
structure ParamW where
  X : DExpr
  Y : DExpr
  S : DExpr

/-- `vᵏ` by repeated multiplication. -/
def powR (v : RatFn ℚ) : ℕ → RatFn ℚ
  | 0 => 1
  | k + 1 => v * powR v k

/-- Evaluate a rational expression (`.x ↦ vx`, `.param 0 ↦ vy`) in `ℚ(t)`. -/
def evalR (vx vy : RatFn ℚ) : DExpr → Option (RatFn ℚ)
  | .x => some vx
  | .param 0 => some vy
  | .rat q => some (RatFn.ofPoly (CompPoly.CPolynomial.C q))
  | .add a b => do pure ((← evalR vx vy a) + (← evalR vx vy b))
  | .mul a b => do pure ((← evalR vx vy a) * (← evalR vx vy b))
  | .neg a => do pure (-(← evalR vx vy a))
  | .inv a => do let v ← evalR vx vy a; if v.num == 0 then none else pure v⁻¹
  | .zpow a k => do let v ← evalR vx vy a; if k ≥ 0 then pure (powR v k.toNat) else
      if v.num == 0 then none else pure (powR v⁻¹ k.natAbs)
  | _ => none

/-- `ℚ(x)[y]/(y² − q)`: pairs `a + b·y`. -/
structure QY where
  a : RatFn ℚ
  b : RatFn ℚ

/-- Products and powers in `ℚ(x)[y]/(y² − q)`. -/
def mulQY (q : RatFn ℚ) (u v : QY) : QY := ⟨u.a * v.a + u.b * v.b * q, u.a * v.b + u.b * v.a⟩
def invQY (q : RatFn ℚ) (u : QY) : Option QY :=
  let n := u.a * u.a - u.b * u.b * q
  if n.num == 0 then none else some ⟨u.a * n⁻¹, -u.b * n⁻¹⟩
def powQY (q : RatFn ℚ) (u : QY) : ℕ → QY
  | 0 => ⟨1, 0⟩
  | k + 1 => mulQY q u (powQY q u k)
def zpowQY (q : RatFn ℚ) (u : QY) (k : ℤ) : Option QY :=
  if k ≥ 0 then some (powQY q u k.toNat) else (invQY q u).map fun v => powQY q v k.natAbs

/-- Evaluate in `ℚ(x)[y]/(y² − q)` (`.x ↦ x`, `.param 0 ↦ y`). -/
def evalQY (q : RatFn ℚ) : DExpr → Option QY
  | .x => some ⟨RatFn.ofPoly CompPoly.CPolynomial.X, 0⟩
  | .param 0 => some ⟨0, 1⟩
  | .rat r => some ⟨RatFn.ofPoly (CompPoly.CPolynomial.C r), 0⟩
  | .add e f => do let u ← evalQY q e; let v ← evalQY q f; pure ⟨u.a + v.a, u.b + v.b⟩
  | .mul e f => do let u ← evalQY q e; let v ← evalQY q f; pure ⟨u.a * v.a + u.b * v.b * q, u.a * v.b + u.b * v.a⟩
  | .neg e => do let u ← evalQY q e; pure ⟨-u.a, -u.b⟩
  | .zpow e k => do zpowQY q (← evalQY q e) k
  | .inv e => do
      let u ← evalQY q e
      let n := u.a * u.a - u.b * u.b * q
      if n.num == 0 then none else pure ⟨u.a * n⁻¹, -u.b * n⁻¹⟩
  | _ => none

/-- A rational expression `F(x)` composed with an element of `ℚ(x)[y]/(y² − q)` (for `X(S(x, y))`). -/
def composeQY (q : RatFn ℚ) (F : DExpr) (z : QY) : Option QY :=
  let rec go : DExpr → Option QY
    | .x => some z
    | .rat r => some ⟨RatFn.ofPoly (CompPoly.CPolynomial.C r), 0⟩
    | .add e f => do let u ← go e; let v ← go f; pure ⟨u.a + v.a, u.b + v.b⟩
    | .mul e f => do let u ← go e; let v ← go f; pure ⟨u.a * v.a + u.b * v.b * q, u.a * v.b + u.b * v.a⟩
    | .neg e => do let u ← go e; pure ⟨-u.a, -u.b⟩
    | .zpow e k => do zpowQY q (← go e) k
    | .inv e => do
        let u ← go e
        let n := u.a * u.a - u.b * u.b * q
        if n.num == 0 then none else pure ⟨u.a * n⁻¹, -u.b * n⁻¹⟩
    | _ => none
  go F

def eqR (f g : RatFn ℚ) : Bool := decide (RatFn.Equiv f g)

/-- `X(s)`, `Y(s)` and `u(X(s))` in `ℚ(s)`, and `u(x)` in `ℚ(x)`. -/
def sVar : RatFn ℚ := RatFn.ofPoly (CompPoly.CPolynomial.X (R := ℚ))

/-- **AS-D2, check 1:** `Y(s)² = 1 − u(X(s))²`. -/
def checkCurve (u : DExpr) (w : ParamW) : Bool :=
  match evalR sVar 0 w.X, evalR sVar 0 w.Y with
  | some Xs, some Ys => match evalR Xs 0 u with
    | some uX => eqR (Ys * Ys) (1 - uX * uX)
    | none => false
  | _, _ => false

/-- **AS-D2, check 2:** `S(X(s), Y(s)) = s`. -/
def checkLeft (w : ParamW) : Bool :=
  match evalR sVar 0 w.X, evalR sVar 0 w.Y with
  | some Xs, some Ys => match evalR Xs Ys w.S with
    | some SXY => eqR SXY sVar
    | none => false
  | _, _ => false

/-- **AS-D2, check 3:** `X(S(x, y)) = x` and `Y(S(x, y)) = y` modulo `y² = 1 − u(x)²`. -/
def checkRight (u : DExpr) (w : ParamW) : Bool :=
  match evalR sVar 0 u with
  | none => false
  | some ux =>
    let q := 1 - ux * ux
    match evalQY q w.S with
    | some Sxy =>
      match composeQY q w.X Sxy, composeQY q w.Y Sxy with
      | some xs, some ys => eqR xs.a sVar && eqR xs.b 0 && eqR ys.a 0 && eqR ys.b 1
      | _, _ => false
    | none => false

/-- **AS-D2 `checkParam u w`** (exact): the three checks. -/
def checkParam (u : DExpr) (w : ParamW) : Bool := checkCurve u w && checkLeft w && checkRight u w

/-- **AS-D3.** `T(s) = u(X(s))/(1 + Y(s))` (arcsin), as an expression in `s`. -/
def Tof (u : DExpr) (w : ParamW) : DExpr := .mul (substX w.X u) (.inv (.add (.rat 1) w.Y))
where
  substX (X : DExpr) : DExpr → DExpr
    | .x => X
    | .add a b => .add (substX X a) (substX X b)
    | .mul a b => .mul (substX X a) (substX X b)
    | .neg a => .neg (substX X a)
    | .inv a => .inv (substX X a)
    | .zpow a k => .zpow (substX X a) k
    | e => e

/-! ## The counterexample to AS-S1 as signed -/

/-- AS-S1's statement, verbatim, as a proposition. -/
def SignedS1 : Prop := ∀ (u : DExpr) (w : ParamW) (_ : checkParam u w = true) (f g : ℝ → ℝ)
    (_ : ∀ s, g s = f ((w.X).val (fun _ => 0) s) * deriv (fun s => (w.X).val (fun _ => 0) s) s)
    (G : ℝ → ℝ) (σ : ℝ → ℝ) (_ : ∀ x, σ x = (w.S).val (fun i => if i = 0 then Real.sqrt (1 - (u.val (fun _ => 0) x) ^ 2)
      else 0) x)
    (x : ℝ) (_ : |u.val (fun _ => 0) x| < 1) (_ : 0 < (w.Y).val (fun _ => 0) (σ x))
    (_ : deriv (fun s => (w.X).val (fun _ => 0) s) (σ x) ≠ 0) (_ : HasDerivAt G (g (σ x)) (σ x))
    (_ : ContinuousAt f x), HasDerivAt (G ∘ σ) (f x) x

/-- The circle's witness in the parameter `t = s/(1 - 2s)` (so `s = t/(1 + 2t)`), with a pole at `s = 1/2`, `x = 4/5`. -/
def dT : DExpr := .inv (.add (.add (.mul (.rat 5) (.zpow .x 2)) (.mul (.rat 4) .x)) (.rat 1))
def wPole : ParamW := ⟨.mul (.add (.mul (.rat 4) (.zpow .x 2)) (.mul (.rat 2) .x)) dT,
  .mul (.add (.add (.mul (.rat 3) (.zpow .x 2)) (.mul (.rat 4) .x)) (.rat 1)) dT,
  .mul .x (.inv (.add (.add (.rat 1) (.param 0)) (.neg (.mul (.rat 2) .x))))⟩
theorem X_deriv : HasDerivAt (fun s => (wPole.X).val (fun _ => 0) s) 2 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 4 * t ^ 2 + 2 * t) 2 0 := by
    have h := HasDerivAt.fun_add (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul 4) ((hasDerivAt_id' (0 : ℝ)).const_mul 2)
    convert h using 1; norm_num
  have h2 : HasDerivAt (fun t : ℝ => 5 * t ^ 2 + 4 * t + 1) 4 0 := by
    have h := (HasDerivAt.fun_add (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul 5)
      ((hasDerivAt_id' (0 : ℝ)).const_mul 4)).add_const 1
    convert h using 1; norm_num
  have h := h1.mul (h2.inv (by norm_num))
  have e : (fun s : ℝ => (wPole.X).val (fun _ => 0) s) = fun t => (4 * t ^ 2 + 2 * t) * (5 * t ^ 2 + 4 * t + 1)⁻¹ := by
    funext t; simp only [wPole, dT, DExpr.val]; norm_cast
  rw [e]; convert h using 1; norm_num

theorem signedS1_false (hw : checkParam .x wPole = true) : ¬ SignedS1 := by
  intro H
  let σ : ℝ → ℝ := fun x => (wPole.S).val (fun i => if i = 0 then Real.sqrt (1 - (DExpr.x.val (fun _ => 0) x) ^ 2) else 0) x
  have hσ : ∀ x, 1 + Real.sqrt (1 - x ^ 2) ≠ 0 ∧ σ x = x * (1 + Real.sqrt (1 - x ^ 2) + -(2 * x))⁻¹ := fun x =>
    ⟨by positivity, by simp only [σ, wPole, DExpr.val, ite_true]; norm_num⟩
  have hq : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h0 : σ (4 / 5) = 0 := by rw [(hσ _).2, hq]; norm_num
  have key := H .x wPole hw (fun _ => 1) (fun t => 1 * deriv (fun s => (wPole.X).val (fun _ => 0) s) t) (fun _ => rfl)
    (fun t => 2 * t) σ (fun _ => rfl) (4 / 5) (by simp only [DExpr.val]; rw [abs_lt]; constructor <;> norm_num)
    (by rw [h0]; norm_num [wPole, dT, DExpr.val]) (by rw [h0, X_deriv.deriv]; norm_num)
    (by rw [h0, X_deriv.deriv]; simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2) continuousAt_const
  have hc : ContinuousAt (fun x => 2 * σ x) (4 / 5) := key.continuousAt
  have hdc : ContinuousAt (fun x : ℝ => 1 + Real.sqrt (1 - x ^ 2) + -(2 * x)) (4 / 5) := by fun_prop
  -- `2σ·(1 + y - 2x)` tends to `0`, but equals `2x`, which tends to `8/5`, off `4/5`
  have h1 : Filter.Tendsto (fun x => 2 * σ x * (1 + Real.sqrt (1 - x ^ 2) + -(2 * x))) (nhdsWithin (4 / 5) {4 / 5}ᶜ) (nhds 0) := by
    have h := (hc.mul hdc).tendsto
    simp only [Pi.mul_apply, h0, mul_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun x : ℝ => 2 * x) (nhdsWithin (4 / 5) {4 / 5}ᶜ) (nhds (2 * (4 / 5))) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine absurd (tendsto_nhds_unique (h1.congr' ?_) h2) (by norm_num)
  have hpos : ∀ᶠ x : ℝ in nhdsWithin (4 / 5) {4 / 5}ᶜ, x ∈ Set.Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hpos, self_mem_nhdsWithin] with x hx hne
  have hn : 1 + Real.sqrt (1 - x ^ 2) + -(2 * x) ≠ 0 := by
    intro h
    have hr2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2])
    have h3 : Real.sqrt (1 - x ^ 2) = 2 * x - 1 := by linarith
    rw [h3] at hr2
    have h4 : x * (5 * x - 4) = 0 := by nlinarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 hx.1.ne'
    · exact hne (by simp only [Set.mem_singleton_iff]; linarith)
  rw [(hσ x).2, ← mul_assoc, mul_assoc, inv_mul_cancel₀ hn, mul_one]
#print axioms signedS1_false

/-! ## The correction -/

/-- The environment reading `y` as `√(1 − u(x)²)`. -/
noncomputable def envY (u : DExpr) (x : ℝ) : ℕ → ℝ := fun i => if i = 0 then Real.sqrt (1 - (u.val (fun _ => 0) x) ^ 2) else 0

/-- **AS-S1′ (proposed).** `u`, `S` defined at `x`, `X` defined at `σ x`; `g`'s identity needed at `σ x` only;
`Y(σ x) > 0`, `X′(σ x) ≠ 0` and `f`'s continuity are no longer hypotheses. -/
def S1' : Prop := ∀ (u : DExpr) (w : ParamW) (_ : checkParam u w = true) (f g : ℝ → ℝ) (G σ : ℝ → ℝ)
    (_ : ∀ x, σ x = (w.S).val (envY u x) x) (x : ℝ) (_ : u.DefinedAt (fun _ => 0) x)
    (_ : |u.val (fun _ => 0) x| < 1) (_ : (w.S).DefinedAt (envY u x) x) (_ : (w.X).DefinedAt (fun _ => 0) (σ x))
    (_ : g (σ x) = f ((w.X).val (fun _ => 0) (σ x)) * deriv (fun s => (w.X).val (fun _ => 0) s) (σ x))
    (_ : HasDerivAt G (g (σ x)) (σ x)), HasDerivAt (G ∘ σ) (f x) x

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

/-- The counterexample fails AS-S1′'s new hypothesis. -/
theorem pole_not_defined : ¬ (wPole.S).DefinedAt (envY .x (4 / 5)) (4 / 5) := by
  have hq : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  intro h
  refine h.2.2 ?_
  simp only [DExpr.val, envY, ite_true, hq]; norm_num
/-- and it is not vacuous: the circle's own witness is defined on all of `(−1, 1)`. -/
theorem circle_defined (x : ℝ) : (DExpr.mul .x (.inv (.add (.rat 1) (.param 0)))).DefinedAt (envY .x x) x := by
  refine ⟨trivial, ⟨trivial, trivial⟩, ?_⟩
  simp only [DExpr.val, envY, ite_true]; push_cast; positivity
#print axioms compose_core
#print axioms pole_not_defined
#print axioms circle_defined

end Risch.Analytic.ArcG0
