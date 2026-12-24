import Risch.Display.LooseLim
import Risch.Analytic.FloorForm
import Risch.Analytic.QI.DefinedAll
import Risch.Sturm.Isolate

/-!
# Formulas with `⌊·⌋`, checked on the whole line (ADR 0078 §18)

`checkFloor`: the shown formula `S(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋` is an antiderivative of the integrand at every real
point, limits taken where `tan(qx/2)` is undefined. `checkA` proves the derivative away from those points; the limits of
`S` at `±∞` are computed (`endL`) and `checkA` proves that they differ by `P`, so the formula has no jump there. `S`, `P`,
`q` and the evidence are witnesses: nothing is taken from a route.
-/

set_option autoImplicit false
namespace Risch.Display.Atoms
open Risch Risch.Printed Risch.Display Filter Topology CPoly

/-- A constant with a visible sign: `true` positive, `false` negative. -/
def csgn : DExpr → Option Bool
  | .rat q => if 0 < q then some true else if q < 0 then some false else none
  | .pi => some true
  | .mul a b => match csgn a, csgn b with
    | some p, some r => some (p == r)
    | _, _ => none
  | .neg a => (csgn a).map (!·)
  | .inv a => csgn a
  | .rpow a _ => if csgn a = some true then some true else none
  | _ => none

/-- What `csgn` says: one value `v` at every point, of that sign, and the formula defined there. -/
theorem csgn_spec (env : ℕ → ℝ) : ∀ {e : DExpr} {b : Bool}, csgn e = some b → e.hasX = false ∧
    ∃ v : ℝ, (∀ t, e.val env t = v ∧ e.DefinedAt env t) ∧ (if b then 0 < v else v < 0) := by
  intro e
  induction e with
  | rat q =>
    intro b h; simp only [csgn] at h
    split_ifs at h with h1 h2 <;> simp only [Option.some.injEq] at h <;> subst h
    · exact ⟨rfl, q, fun _ => ⟨rfl, trivial⟩, by simpa using h1⟩
    · exact ⟨rfl, q, fun _ => ⟨rfl, trivial⟩, by simpa using h2⟩
  | pi => intro b h; simp only [csgn, Option.some.injEq] at h; subst h; exact ⟨rfl, _, fun _ => ⟨rfl, trivial⟩, Real.pi_pos⟩
  | mul a c iha ihc =>
    intro b h; simp only [csgn] at h
    split at h
    swap; · cases h
    rename_i p r hp hr
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨xa, v, hv, sv⟩ := iha hp; obtain ⟨xc, w, hw, sw⟩ := ihc hr
    refine ⟨by simp [DExpr.hasX, xa, xc], v * w, fun t => ⟨by simp [DExpr.val, (hv t).1, (hw t).1], (hv t).2, (hw t).2⟩, ?_⟩
    cases p <;> cases r <;> simp at * <;> nlinarith
  | neg a ih =>
    intro b h; simp only [csgn, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨xa, v, hv, sv⟩ := ih hp
    refine ⟨xa, -v, fun t => ⟨by simp [DExpr.val, (hv t).1], (hv t).2⟩, ?_⟩
    cases p <;> simp at * <;> linarith
  | inv a ih =>
    intro b h
    obtain ⟨xa, v, hv, sv⟩ := ih h
    have h0 : v ≠ 0 := by cases b <;> simp at sv <;> first | exact sv.ne | exact sv.ne'
    refine ⟨xa, v⁻¹, fun t => ⟨by simp [DExpr.val, (hv t).1], (hv t).2, by rw [(hv t).1]; exact h0⟩, ?_⟩
    cases b <;> simpa using sv
  | rpow a q ih =>
    intro b h; simp only [csgn] at h
    split_ifs at h with h1; simp only [Option.some.injEq] at h; subst h
    obtain ⟨xa, v, hv, sv⟩ := ih h1
    simp only [↓reduceIte] at sv
    exact ⟨xa, Real.rpow v q, fun t => ⟨by simp [DExpr.val, (hv t).1], (hv t).2, by rw [(hv t).1]; exact sv⟩, Real.rpow_pos_of_pos sv _⟩
  | _ => intro b h; simp [csgn] at h

/-- `S` with `T` for `x`, on the shapes `endL` accepts. -/
def tanIn (T : DExpr) : DExpr → DExpr
  | .x => T
  | .add a b => .add (tanIn T a) (tanIn T b)
  | .mul a b => .mul (tanIn T a) (tanIn T b)
  | .neg a => .neg (tanIn T a)
  | .arctan a => .arctan (tanIn T a)
  | e => e

/-- The limit of `S` at `+∞` (`s = true`) or `−∞`: a constant formula, or an infinity (`true` for `+∞`). Built from
constants with a sign, `x`, sums, products and arctangents. -/
def endL (s : Bool) : DExpr → Option (DExpr ⊕ Bool)
  | .x => some (.inr s)
  | .add a b => match endL s a, endL s b with
    | some (.inl u), some (.inl v) => some (.inl (.add u v))
    | some (.inl _), some (.inr p) | some (.inr p), some (.inl _) => some (.inr p)
    | _, _ => none
  | .mul a b => match endL s a, endL s b with
    | some (.inl u), some (.inl v) => some (.inl (.mul u v))
    | some (.inl u), some (.inr p) | some (.inr p), some (.inl u) => (csgn u).map fun c => .inr (c == p)
    | _, _ => none
  | .neg a => match endL s a with
    | some (.inl u) => some (.inl (.neg u))
    | some (.inr p) => some (.inr !p)
    | none => none
  | .arctan a => match endL s a with
    | some (.inr p) => some (.inl (.mul (.rat (if p then 1/2 else -1/2)) .pi))
    | _ => none
  | e => (csgn e).map fun _ => .inl e

def fil (s : Bool) : Filter ℝ := if s then atTop else atBot
def LimIs (env : ℕ → ℝ) (s : Bool) (f : ℝ → ℝ) : DExpr ⊕ Bool → Prop
  | .inl u => ∃ l : ℝ, Tendsto f (fil s) (𝓝 l) ∧ ∀ t, u.val env t = l ∧ u.DefinedAt env t
  | .inr p => Tendsto f (fil s) (fil p)

theorem endL_spec (env : ℕ → ℝ) (s : Bool) : ∀ {e : DExpr} {r : DExpr ⊕ Bool}, endL s e = some r →
    LimIs env s (fun t => e.val env t) r := by
  have leaf : ∀ {e : DExpr} {r : DExpr ⊕ Bool}, (csgn e).map (fun _ => (Sum.inl e : DExpr ⊕ Bool)) = some r →
      LimIs env s (fun t => e.val env t) r := by
    intro e r h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h; obtain ⟨-, v, hv, -⟩ := csgn_spec env hb
    exact ⟨v, tendsto_const_nhds.congr fun t => (hv t).1.symm, hv⟩
  intro e
  induction e with
  | x => intro r h; simp only [endL, Option.some.injEq] at h; subst h; exact tendsto_id
  | add a b iha ihb =>
    intro r h; simp only [endL] at h
    split at h
    · rename_i u v hu hv; simp only [Option.some.injEq] at h; subst h
      obtain ⟨l, hl, hu⟩ := iha hu; obtain ⟨m, hm, hv⟩ := ihb hv
      exact ⟨l + m, hl.add hm, fun t => ⟨by simp [DExpr.val, (hu t).1, (hv t).1], (hu t).2, (hv t).2⟩⟩
    · rename_i p hu hv; simp only [Option.some.injEq] at h; subst h; obtain ⟨l, hl, -⟩ := iha hu; have hm := ihb hv
      cases p <;> simp only [LimIs, fil, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      · exact hl.add_atBot hm
      · exact hl.add_atTop hm
    · rename_i p _ hu hv; simp only [Option.some.injEq] at h; subst h
      have hm := iha hu; obtain ⟨l, hl, -⟩ := ihb hv
      cases p <;> simp only [LimIs, fil, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      · exact hm.atBot_add hl
      · exact hm.atTop_add hl
    · cases h
  | mul a b iha ihb =>
    intro r h; simp only [endL] at h
    split at h
    · rename_i u v hu hv; simp only [Option.some.injEq] at h; subst h
      obtain ⟨l, hl, hu⟩ := iha hu; obtain ⟨m, hm, hv⟩ := ihb hv
      exact ⟨l * m, hl.mul hm, fun t => ⟨by simp [DExpr.val, (hu t).1, (hv t).1], (hu t).2, (hv t).2⟩⟩
    · rename_i u p hu hv; simp only [Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h; obtain ⟨l, hl, hu⟩ := iha hu; have hm := ihb hv
      obtain ⟨-, w, hw, sw⟩ := csgn_spec env hc; obtain rfl : w = l := (hw 0).1.symm.trans (hu 0).1
      cases p <;> cases c <;> simp only [LimIs, fil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true] at sw hm ⊢
      · exact hl.neg_mul_atBot sw hm
      · exact hl.pos_mul_atBot sw hm
      · exact hl.neg_mul_atTop sw hm
      · exact hl.pos_mul_atTop sw hm
    · rename_i p u hu hv; simp only [Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h; have hm := iha hu; obtain ⟨l, hl, hu⟩ := ihb hv
      obtain ⟨-, w, hw, sw⟩ := csgn_spec env hc; obtain rfl : w = l := (hw 0).1.symm.trans (hu 0).1
      cases p <;> cases c <;> simp only [LimIs, fil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true] at sw hm ⊢
      · exact hm.atBot_mul_neg sw hl
      · exact hm.atBot_mul_pos sw hl
      · exact hm.atTop_mul_neg sw hl
      · exact hm.atTop_mul_pos sw hl
    · cases h
  | neg a ih =>
    intro r h; simp only [endL] at h
    split at h
    · rename_i u hu; simp only [Option.some.injEq] at h; subst h
      obtain ⟨l, hl, hu⟩ := ih hu
      exact ⟨-l, hl.neg, fun t => ⟨by simp [DExpr.val, (hu t).1], (hu t).2⟩⟩
    · rename_i p hu; simp only [Option.some.injEq] at h; subst h
      have hm := ih hu
      cases p <;> simp only [LimIs, fil, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] at hm ⊢
      · exact tendsto_neg_atBot_atTop.comp hm
      · exact tendsto_neg_atTop_atBot.comp hm
    · cases h
  | arctan a ih =>
    intro r h; simp only [endL] at h
    split at h
    · rename_i p hu; simp only [Option.some.injEq] at h; subst h
      have hm := ih hu
      cases p <;> simp only [LimIs, fil, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      · exact ⟨-(Real.pi / 2), (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hm, fun t => ⟨by simp [DExpr.val]; ring, trivial, trivial⟩⟩
      · exact ⟨Real.pi / 2, (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hm, fun t => ⟨by simp [DExpr.val]; ring, trivial, trivial⟩⟩
    · cases h
  | _ => intro r h; exact leaf h

/-- On the shapes `endL` accepts: `S` is differentiable and defined everywhere, `tanIn` substitutes, and needs `T` defined
if `S` has `x`. -/
theorem tanIn_spec (env : ℕ → ℝ) (s : Bool) (T : DExpr) : ∀ {e : DExpr} {r : DExpr ⊕ Bool}, endL s e = some r →
    Differentiable ℝ (fun t => e.val env t) ∧ ∀ t, (tanIn T e).val env t = e.val env (T.val env t) ∧ e.DefinedAt env t ∧
      ((tanIn T e).DefinedAt env t ↔ (e.hasX = true → T.DefinedAt env t)) := by
  intro e
  induction e with
  | x => intro r _; exact ⟨differentiable_id, fun t => by simp [tanIn, DExpr.val, DExpr.DefinedAt, DExpr.hasX]⟩
  | add a b iha ihb | mul a b iha ihb =>
    intro r h; simp only [endL] at h
    have : (∃ u, endL s a = some u) ∧ ∃ v, endL s b = some v := by
      split at h <;> first | exact ⟨⟨_, by assumption⟩, ⟨_, by assumption⟩⟩ | cases h
    obtain ⟨⟨u, hu⟩, v, hv⟩ := this
    refine ⟨by first | exact (iha hu).1.add (ihb hv).1 | exact (iha hu).1.mul (ihb hv).1, fun t => ?_⟩
    obtain ⟨a1, a2, a3⟩ := (iha hu).2 t; obtain ⟨b1, b2, b3⟩ := (ihb hv).2 t
    refine ⟨by simp [tanIn, DExpr.val, a1, b1], ⟨a2, b2⟩, ?_⟩
    simp only [tanIn, DExpr.DefinedAt, DExpr.hasX, a3, b3, Bool.or_eq_true]; tauto
  | neg a ih | arctan a ih =>
    intro r h; simp only [endL] at h
    have : ∃ u, endL s a = some u := by split at h <;> first | exact ⟨_, by assumption⟩ | cases h
    obtain ⟨u, hu⟩ := this
    exact ⟨by first | exact (ih hu).1.neg | exact (ih hu).1.arctan, fun t => ⟨by simp [tanIn, DExpr.val, ((ih hu).2 t).1],
      ((ih hu).2 t).2⟩⟩
  | _ =>
    intro r h
    simp only [endL, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, -⟩ := h; obtain ⟨hx, v, hv, -⟩ := csgn_spec env hb
    refine ⟨by rw [funext fun t => (hv t).1]; exact differentiable_const v, fun t => ?_⟩
    rw [hx]; exact ⟨(hv _).1.trans (hv _).1.symm, (hv t).2, by simp [tanIn, (hv t).2]⟩

/-- Bounds for a formula made of numbers, `sin` and `cos`. -/
def rng : DExpr → Option (ℚ × ℚ)
  | .rat q => some (q, q)
  | .sin _ | .cos _ => some (-1, 1)
  | .neg a => (rng a).map fun (l, h) => (-h, -l)
  | .add a b => match rng a, rng b with
    | some (l, h), some (l', h') => some (l + l', h + h')
    | _, _ => none
  | .mul (.rat q) a => (rng a).map fun (l, h) => if 0 ≤ q then (q * l, q * h) else (q * h, q * l)
  | _ => none

theorem rng_spec (env : ℕ → ℝ) (t : ℝ) : ∀ (e : DExpr) {l h : ℚ}, rng e = some (l, h) →
    (l : ℝ) ≤ e.val env t ∧ e.val env t ≤ h := by
  intro e
  induction e using rng.induct with
  | case1 q => intro l h H; simp only [rng, Option.some.injEq, Prod.mk.injEq] at H; obtain ⟨rfl, rfl⟩ := H; simp [DExpr.val]
  | case2 a => intro l h H; simp only [rng, Option.some.injEq, Prod.mk.injEq] at H; obtain ⟨rfl, rfl⟩ := H; simp [DExpr.val, Real.neg_one_le_sin, Real.sin_le_one]
  | case3 a => intro l h H; simp only [rng, Option.some.injEq, Prod.mk.injEq] at H; obtain ⟨rfl, rfl⟩ := H; simp [DExpr.val, Real.neg_one_le_cos, Real.cos_le_one]
  | case4 a ih =>
    intro l h H; simp only [rng, Option.map_eq_some_iff, Prod.mk.injEq] at H
    obtain ⟨⟨u, v⟩, hu, rfl, rfl⟩ := H
    have := ih hu; simp only [DExpr.val]; push_cast; constructor <;> linarith
  | case5 a b l1 h1 l2 h2 hb ha iha ihb =>
    intro l h H; simp only [rng, ha, hb, Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    have := iha ha; have := ihb hb; simp only [DExpr.val]; push_cast; constructor <;> linarith
  | case6 a b hn iha ihb =>
    intro l h H; rw [rng] at H; split at H
    · rename_i h1 h2; exact (hn _ _ _ _ h1 h2).elim
    · cases H
  | case7 q a ih =>
    intro l h H; simp only [rng, Option.map_eq_some_iff] at H
    obtain ⟨⟨u, v⟩, hu, H⟩ := H
    have hh := ih hu
    split_ifs at H with hq <;> simp only [Prod.mk.injEq] at H <;> obtain ⟨rfl, rfl⟩ := H <;> simp only [DExpr.val] <;> push_cast
    · have : (0 : ℝ) ≤ q := by exact_mod_cast hq
      constructor <;> nlinarith
    · have : (q : ℝ) < 0 := by exact_mod_cast not_le.1 hq
      constructor <;> nlinarith
  | case8 e => intro l h H; simp_all [rng]

/-- Visibly positive (`s = true`) or nonnegative at every real point: numbers, even powers, exponentials, sums, products. -/
def posL : Bool → DExpr → Bool
  | s, .rat q => if s then decide (0 < q) else decide (0 ≤ q)
  | s, .add a b => (posL s a && posL false b) || (posL false a && posL s b)
  | s, .mul a b => posL s a && posL s b
  | s, .zpow _ k => !s && k % 2 == 0
  | _, .exp _ => true
  | _, _ => false

theorem posL_spec (env : ℕ → ℝ) (t : ℝ) : ∀ (e : DExpr) (s : Bool), posL s e = true →
    0 ≤ e.val env t ∧ (s = true → 0 < e.val env t) := by
  intro e
  induction e with
  | rat q => intro s h; cases s <;> simp [posL, DExpr.val] at h ⊢ <;> first | exact h | exact ⟨h.le, h⟩
  | add a b iha ihb =>
    intro s h; simp only [posL, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have k1 := iha _ h1 <;> have k2 := ihb _ h2 <;> simp only [DExpr.val] <;>
      exact ⟨add_nonneg k1.1 k2.1, fun hs => by first | linarith [k1.2 hs, k2.1] | linarith [k1.1, k2.2 hs]⟩
  | mul a b iha ihb =>
    intro s h; simp only [posL, Bool.and_eq_true] at h
    have k1 := iha _ h.1; have k2 := ihb _ h.2
    exact ⟨mul_nonneg k1.1 k2.1, fun hs => mul_pos (k1.2 hs) (k2.2 hs)⟩
  | zpow a k _ =>
    intro s h; simp only [posL, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨(Int.even_iff.2 h.2).zpow_nonneg _, by simp [h.1]⟩
  | exp a _ => intro s _; exact ⟨(Real.exp_pos _).le, fun _ => Real.exp_pos _⟩
  | _ => intro s h; simp [posL] at h

/-- No real root, by the verified root isolation. -/
def noZero (p : Poly ℚ) : Bool := p != 0 && (Risch.Sturm.isolate p).isEmpty

theorem noZero_spec {p : Poly ℚ} (h : noZero p = true) (t : ℝ) : Polynomial.eval₂ (algebraMap ℚ ℝ) t p.toPoly ≠ 0 := by
  simp only [noZero, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at h
  intro h0
  obtain ⟨c, hc, -⟩ := (Risch.Sturm.isolate_spec h.1).2.1 t (by rw [Risch.Sturm.toR, Polynomial.eval_map]; exact h0)
  rw [h.2] at hc; cases hc

open Risch.Analytic.ArcG0 in
/-- A rational function of `x` without real zero (`pos`: and positive at `0`). -/
def ratLine (pos : Bool) (a : DExpr) : Bool := Plain a && match Risch.Analytic.ArcG0.evalR sVar 0 a with
  | some v => noZero v.num && (!pos || decide (0 < v.num.eval 0 * v.den.eval 0))
  | none => false

open Risch.Analytic.ArcG0 in
theorem ratLine_spec {env : ℕ → ℝ} {pos : Bool} {a : DExpr} (h : ratLine pos a = true) :
    (∀ t, a.DefinedAt env t → a.val env t ≠ 0) ∧ (pos = true → a.DefinedAt env 0 → 0 < a.val env 0) := by
  simp only [ratLine, Bool.and_eq_true] at h
  obtain ⟨hp, h⟩ := h
  split at h
  swap; · cases h
  rename_i v hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨fun t hd h0 => ?_, fun hs hd => ?_⟩
  · obtain ⟨e1, e2⟩ := plain_env env t a hp
    exact noZero_spec h.1 t (by rw [← evalR_mul hv (e2.1 hd), ← e1, h0, zero_mul])
  · obtain ⟨e1, e2⟩ := plain_env env 0 a hp
    have k := evalR_mul hv (e2.1 hd)
    have hq := h.2.resolve_left (by simp [hs])
    have c : ∀ p : Poly ℚ, Polynomial.eval₂ (algebraMap ℚ ℝ) 0 p.toPoly = ((p.eval 0 : ℚ) : ℝ) := fun p => by
      rw [CompPoly.CPolynomial.eval_toPoly, ← map_zero (algebraMap ℚ ℝ), Polynomial.eval₂_at_apply]; rfl
    rw [c, c, ← e1] at k
    have hq' : (0 : ℝ) < v.num.eval 0 * v.den.eval 0 := by exact_mod_cast hq
    rw [← k] at hq'; nlinarith [sq_nonneg ((v.den.eval 0 : ℚ) : ℝ), pow_pos hq' 1]

/-- **Signed 2026-12-24.** A condition that holds at every real point: as `condEverywhere`, or by bounds that exclude `0`,
a visible sign, or, for a rational function of `x`, root isolation. -/
def condLine (c : Cond) : Bool := Risch.Analytic.ArcG0.condEverywhere c || match c with
  | .ne0 a => posL true a || (csgn a).isSome || (match rng a with | some (l, h) => 0 < l || h < 0 | none => false) ||
      ratLine false a
  | .pos a => posL true a || csgn a == some true || ratLine true a
  | _ => false

theorem condLine_ne0 {env : ℕ → ℝ} {t : ℝ} {a : DExpr} (h : condLine (.ne0 a) = true) (hd : a.DefinedAt env t) :
    a.val env t ≠ 0 := by
  simp only [condLine, Bool.or_eq_true, Option.isSome_iff_exists] at h
  rcases h with h | ((h | ⟨b, h⟩) | h) | h
  · exact Risch.Analytic.ArcG0.condEverywhere_ne0 h env hd
  · exact ((posL_spec env t a _ h).2 rfl).ne'
  · obtain ⟨-, v, hv, sv⟩ := csgn_spec env h
    rw [(hv t).1]; cases b <;> simp at sv <;> first | exact sv.ne | exact sv.ne'
  · split at h
    · rename_i l u hr
      have := rng_spec env t a hr
      rcases (by simpa using h : 0 < l ∨ u < 0) with h | h
      · exact (lt_of_lt_of_le (by exact_mod_cast h) this.1).ne'
      · exact (lt_of_le_of_lt this.2 (by exact_mod_cast h)).ne
    · cases h
  · exact (ratLine_spec h).1 t hd

theorem condLine_pos {env : ℕ → ℝ} {a : DExpr} (h : condLine (.pos a) = true)
    (hc : ∀ t, CondsAt env t (defCond a)) (t : ℝ) : 0 < a.val env t := by
  simp only [condLine, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | (h | h) | h
  · exact Risch.Analytic.ArcG0.condEverywhere_pos h env t
  · exact (posL_spec env t a _ h).2 rfl
  · obtain ⟨-, v, hv, sv⟩ := csgn_spec env h; rw [(hv t).1]; simpa using sv
  · have hd := fun t => conds_defined env t _ (hc t)
    obtain ⟨h1, h2⟩ := ratLine_spec (env := env) h
    have hf : Continuous fun t => a.val env t :=
      continuous_iff_continuousAt.2 fun t => (derivD_hasDerivAt env t a (hc t)).continuousAt
    by_contra hn
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨t, not_lt.1 hn⟩ ⟨0, (h2 rfl (hd 0)).le⟩
    exact h1 s (hd s) hs

/-- A formula whose conditions all pass `condLine` is defined, with its conditions, at every real point. -/
theorem condLine_sound (env : ℕ → ℝ) : ∀ {d : DExpr}, (defCond d).all condLine = true → ∀ t, CondsAt env t (defCond d) := by
  intro d
  induction d with
  | x | param _ | rat _ | pi => intro _ _; simp [defCond, condsAt_nil]
  | add a b iha ihb | mul a b iha ihb =>
    intro h t; simp only [defCond, List.all_append, Bool.and_eq_true] at h
    rw [defCond, condsAt_append]; exact ⟨iha h.1 t, ihb h.2 t⟩
  | neg a ih | exp a ih | sin a ih | cos a ih | sinh a ih | cosh a ih | tanh a ih | sech a ih | arctan a ih => exact ih
  | inv a ih | abs a ih | coth a ih | csch a ih =>
    intro h t; simp only [defCond, List.all_cons, Bool.and_eq_true] at h
    rw [defCond, condsAt_cons]; exact ⟨condLine_ne0 h.1 (conds_defined env t _ (ih h.2 t)), ih h.2 t⟩
  | zpow a k ih =>
    intro h t; simp only [defCond, List.all_append, Bool.and_eq_true] at h
    rw [defCond, condsAt_append]; refine ⟨?_, ih h.2 t⟩
    by_cases hk : k < 0
    · have h1 := h.1; simp only [hk, ite_true, List.all_cons, List.all_nil, Bool.and_true] at h1
      simp only [hk, ite_true, condsAt_cons, condsAt_nil, and_true]
      exact condLine_ne0 h1 (conds_defined env t _ (ih h.2 t))
    · simp [hk, condsAt_nil]
  | rpow a _ ih | log a ih =>
    intro h t; simp only [defCond, List.all_cons, Bool.and_eq_true] at h
    rw [defCond, condsAt_cons]; exact ⟨condLine_pos h.1 (ih h.2) t, ih h.2 t⟩
  | y =>
    intro h; have h0 := condLine_ne0 (env := env) (t := 0) (a := .rat 0) (by simpa [defCond] using h) trivial
    simp [DExpr.val] at h0
  | _ => intro h; simp [defCond, condLine, Risch.Analytic.ArcG0.condEverywhere] at h

/-- `tan(qx/2)`. -/
def tanT (q : ℚ) : DExpr := .tan (.mul (.rat (q / 2)) .x)

/-- The formula of `S`, `P` and `q`: `S(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋`. -/
def floorTree (S P : DExpr) (q : ℚ) : DExpr :=
  .add (tanIn (tanT q) S)
    (.mul P (.floor (.mul (.add (.mul (.rat q) .x) .pi) (.inv (.mul (.rat 2) .pi)))))

/-- **The check (signed 2026-12-24)** (its input: the shown formula `a` and the integrand `f`; everything else is a witness). `a` is
`looseSame` as `floorTree S P q`, `f` is defined on the whole line, `S(tan(qx/2))` passes `checkA` against `f`, and the
limits of `S` at `±∞` differ by `P` (by `checkA`, on `x·(S(∞) − S(−∞))` against `P`). -/
def checkFloor (a f S P : DExpr) (q : ℚ) (A : List DExpr) (B : List (Pol A.length)) (c : Cert A.length) (x₀ : ℚ)
    (pv : List ℚ) (A' : List DExpr) (B' : List (Pol A'.length)) (c' : Cert A'.length) (x₀' : ℚ) (pv' : List ℚ) : Bool :=
  decide (0 < q) && S.hasX && (csgn P).isSome && (defCond f).all condLine && looseSame (floorTree S P q) a &&
    checkA A B ⟨tanIn (tanT q) S, []⟩ f c x₀ pv &&
    match endL true S, endL false S with
    | some (.inl u), some (.inl v) => checkA A' B' ⟨.mul .x (.add u (.neg v)), []⟩ P c' x₀' pv'
    | _, _ => false

open Risch.Analytic.A6r in
/-- **Signed 2026-12-24.** What an accepted check proves: the integrand is defined at every real point, and the shown
formula, with limits filled in where it is undefined, is an antiderivative of it on the whole line. -/
theorem checkFloor_sound {a f S P : DExpr} {q : ℚ} {A : List DExpr} {B : List (Pol A.length)} {c : Cert A.length} {x₀ : ℚ}
    {pv : List ℚ} {A' : List DExpr} {B' : List (Pol A'.length)} {c' : Cert A'.length} {x₀' : ℚ} {pv' : List ℚ}
    (h : checkFloor a f S P q A B c x₀ pv A' B' c' x₀' pv' = true) (env : ℕ → ℝ) :
    (∀ t, f.DefinedAt env t) ∧ AntiderivLim env a (fun t => f.val env t) Set.univ := by
  simp only [checkFloor, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨hq, hx⟩, b, hP⟩, hf⟩, hl⟩, h1⟩, h2⟩ := h
  split at h2
  swap; · cases h2
  rename_i u v hu hv
  have hfd : ∀ t, f.DefinedAt env t := fun t => conds_defined env t _ (condLine_sound env hf t)
  refine ⟨hfd, looseSame_antiderivLim hl ?_⟩
  have hfc : Continuous fun t => f.val env t := continuous_iff_continuousAt.2 fun t =>
    (derivD_hasDerivAt env t f (condLine_sound env hf t)).continuousAt
  obtain ⟨-, p, hp, -⟩ := csgn_spec env hP
  obtain ⟨Lp, tp, hLp⟩ := endL_spec env true hu; obtain ⟨Lm, tm, hLm⟩ := endL_spec env false hv
  obtain ⟨hS, hT⟩ := tanIn_spec env true (tanT q) hu
  -- the period is `P`
  have hper : Lp - Lm = p := by
    have := (checkA_sound h2).1 env 0 ⟨trivial, (hLp 0).2, (hLm 0).2⟩ (hp 0).2
    have e : (fun s : ℝ => (DExpr.mul .x (.add u (.neg v))).val env s) = fun s => s * (Lp - Lm) := by
      funext s; simp [DExpr.val, (hLp s).1, (hLm s).1, sub_eq_add_neg]
    rw [(hp 0).1] at this
    exact ((hasDerivAt_mul_const (Lp - Lm)).unique (e ▸ this))
  have harg : ∀ x : ℝ, ((q / 2 : ℚ) : ℝ) * x = q * x / 2 := fun x => by push_cast; ring
  have hTd : ∀ x, (tanT q).DefinedAt env x ↔ Real.cos (q * x / 2) ≠ 0 := fun x => by
    simp [tanT, DExpr.DefinedAt, DExpr.val, ← harg]
  have hTv : ∀ x, (tanT q).val env x = Real.tan (q * x / 2) := fun x => by
    simp [tanT, DExpr.val, ← harg, Real.tan_eq_sin_div_cos]
  have hd := floorForm_hasDerivAt hq (H := fun t => S.val env t) (fun t => (hS t).hasDerivAt) tm tp hfc fun x hc => by
    have k1 := (checkA_sound h1).1 env x ((hT x).2.2.2 fun _ => (hTd x).2 hc) (hfd x)
    have k2 : HasDerivAt (fun y : ℝ => (q : ℝ) * y / 2) (q / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul (q : ℝ)).div_const 2
    have k3 := (hS (Real.tan (q * x / 2))).hasDerivAt.comp x ((Real.hasDerivAt_tan hc).comp x k2)
    have e : (fun s => (tanIn (tanT q) S).val env s) = (fun t => S.val env t) ∘ Real.tan ∘ fun y : ℝ => (q : ℝ) * y / 2 := by
      funext s; simp [(hT s).1, hTv]
    rw [show (fun s => (DForm.mk (tanIn (tanT q) S) []).main.val env s) = _ from e] at k1
    rw [k1.unique k3, ← Real.inv_one_add_tan_sq hc, one_div, inv_inv]; ring
  rw [hper] at hd
  have hdef : ∀ x, (floorTree S P q).DefinedAt env x ↔ Real.cos (q * x / 2) ≠ 0 := fun x => by
    simp [floorTree, DExpr.DefinedAt, DExpr.val, (hT x).2.2, hx, hTd, (hp x).2, Real.pi_ne_zero]
  have hval : ∀ x, Real.cos (q * x / 2) ≠ 0 → floorForm (fun t => S.val env t) Lm p q x = (floorTree S P q).val env x :=
    fun x hc => by
      rw [floorForm, ite_eq_right hc]; simp [floorTree, DExpr.val, (hT x).1, hTv, (hp x).1, div_eq_mul_inv]
  refine ⟨floorForm (fun t => S.val env t) Lm p q, fun t _ => ?_⟩
  have hc : HasDerivAt (fun x : ℝ => Real.cos (q * x / 2)) (-Real.sin (q * t / 2) * (q / 2)) t := by
    simpa using (((hasDerivAt_id t).const_mul (q : ℝ)).div_const 2).cos
  have hne : ∀ᶠ s in 𝓝[≠] t, Real.cos (q * s / 2) ≠ 0 := by
    by_cases h0 : Real.cos (q * t / 2) = 0
    · refine hc.eventually_ne (mul_ne_zero (neg_ne_zero.2 fun hs => ?_) (by positivity))
      have := Real.sin_sq_add_cos_sq (q * t / 2); rw [h0, hs] at this; norm_num at this
    · exact (hc.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  exact ⟨hd t, fun hx => hval t ((hdef t).1 hx), hne.mono fun s hs => (hdef s).2 hs,
    ((hd t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hne.mono fun s hs => hval s hs)⟩

end Risch.Display.Atoms
