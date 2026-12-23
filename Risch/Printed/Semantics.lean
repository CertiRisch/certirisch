import Risch.Interval.Eval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# ADR 0072 (F1): one real semantics for printed formulas

Shared with ADR 0070 §24.7 (U12). Definitions D-F1-* and statements F1-E1, F1-E2, F1-U, F1-N.

* `DExpr`: the printed formula language. It is the input language `Expr`, plus `π`, parameters, `|·|`, principal
  rational powers (`√` is the power `1/2`), the six trigonometric and the six hyperbolic functions, `arctan`,
  `arcsin`, `⌊·⌋`, and real algebraic constants (`algRoot P k`, the `k`-th real root of `P`, from `0`, increasing).
* `DExpr.val env t e : ℝ` is total (Mathlib's conventions off the domain), and `DExpr.DefinedAt env t e` is the
  domain: the same split as `Expr`'s `realValAt` and `Expr.conditions` (F1-E1, F1-E2).
* Sums over roots, `Σ_{R(α)=0} A(α)·log S(α, x)`, are multivalued (complex roots, complex logarithms), so they are
  not `DExpr`s. A printed answer is a `DForm`: a `DExpr` plus root sums as summands, read on an interval `I` by a
  choice of continuous logarithms (`DForm.ReadsOn`). The claim a printed answer makes is `DForm.AntiderivOn`.
  Any two readings differ by a constant on a connected `I` (F1-U), and a reading exists where the logarithms'
  arguments are continuous and nonzero (F1-N).
-/

open Polynomial

namespace Risch.Printed

/-- **D-F1-E.** The printed formula language. -/
inductive DExpr where
  | x
  | param (i : ℕ)
  | rat (q : ℚ)
  | pi
  | add (a b : DExpr)
  | mul (a b : DExpr)
  | neg (a : DExpr)
  | inv (a : DExpr)
  | zpow (a : DExpr) (k : ℤ)
  | rpow (a : DExpr) (q : ℚ)
  | exp (a : DExpr)
  | log (a : DExpr)
  | abs (a : DExpr)
  | sin (a : DExpr) | cos (a : DExpr) | tan (a : DExpr) | cot (a : DExpr) | sec (a : DExpr) | csc (a : DExpr)
  | sinh (a : DExpr) | cosh (a : DExpr) | tanh (a : DExpr) | coth (a : DExpr) | sech (a : DExpr) | csch (a : DExpr)
  | arctan (a : DExpr)
  | arcsin (a : DExpr)
  /-- `Real.arccos a`, defined on `(−1, 1)` as `arcsin` (ADR 0076 §16, signed 2026-12-23) -/
  | arccos (a : DExpr)
  | floor (a : DExpr)
  | algRoot (P : ℚ[X]) (k : ℕ)
  /-- **The curve variable `y`** (ADR 0074 §17 decision 2; DRAFT v1, for sign-off): a root of `F(x, y) = 0` along a
  real branch. Inert in every definition here: `val` reads it as `0` and `DefinedAt` is `False`, so no claim made in
  these definitions can mention it; its meaning is the new definitions' (`valY`, `IsBranch`, `AntiderivOnY`). -/
  | y
  deriving Inhabited

/-- **D-F1-R.** The real roots of a rational polynomial, distinct, in increasing order. -/
noncomputable def realRoots (P : ℚ[X]) : List ℝ :=
  ((P.map (algebraMap ℚ ℝ)).roots.toFinset.sort (· ≤ ·))

namespace DExpr

/-- **D-F1-V.** The value at `t`, parameters read through `env`. Total: off the domain it is Mathlib's convention
(`log 0 = 0`, `x / 0 = 0`, …); `DefinedAt` says where it is meant. -/
noncomputable def val (env : ℕ → ℝ) (t : ℝ) : DExpr → ℝ
  | .x => t
  | .param i => env i
  | .rat q => q
  | .pi => Real.pi
  | .add a b => val env t a + val env t b
  | .mul a b => val env t a * val env t b
  | .neg a => -val env t a
  | .inv a => (val env t a)⁻¹
  | .zpow a k => val env t a ^ k
  | .rpow a q => Real.rpow (val env t a) q
  | .exp a => Real.exp (val env t a)
  | .log a => Real.log (val env t a)
  | .abs a => |val env t a|
  | .sin a => Real.sin (val env t a)
  | .cos a => Real.cos (val env t a)
  | .tan a => Real.sin (val env t a) / Real.cos (val env t a)
  | .cot a => Real.cos (val env t a) / Real.sin (val env t a)
  | .sec a => (Real.cos (val env t a))⁻¹
  | .csc a => (Real.sin (val env t a))⁻¹
  | .sinh a => Real.sinh (val env t a)
  | .cosh a => Real.cosh (val env t a)
  | .tanh a => Real.tanh (val env t a)
  | .coth a => (Real.tanh (val env t a))⁻¹
  | .sech a => (Real.cosh (val env t a))⁻¹
  | .csch a => (Real.sinh (val env t a))⁻¹
  | .arctan a => Real.arctan (val env t a)
  | .arcsin a => Real.arcsin (val env t a)
  | .arccos a => Real.arccos (val env t a)
  | .floor a => (Int.floor (val env t a) : ℝ)
  | .algRoot P k => (realRoots P).getD k 0
  | .y => 0

/-- **D-F1-D.** Where the value is meant: every division's divisor nonzero, every `log`'s and every rational power's
base positive, `tan`, `sec` off the zeros of `cos`, `cot`, `csc` off the zeros of `sin`, `coth`, `csch` off `0`,
`arcsin` and `arccos` on `(−1, 1)`, an `algRoot P k` with `P ≠ 0` and at least `k + 1` real roots, and never at the
curve variable `y` (its meaning is along a branch: `DefinedAtY`). (`floor` is defined
everywhere; its discontinuities are a matter for `AntiderivOn`, not for the domain.) -/
def DefinedAt (env : ℕ → ℝ) (t : ℝ) : DExpr → Prop
  | .x | .param _ | .rat _ | .pi => True
  | .add a b | .mul a b => DefinedAt env t a ∧ DefinedAt env t b
  | .neg a | .exp a | .abs a | .sin a | .cos a | .sinh a | .cosh a | .tanh a | .sech a | .arctan a | .floor a =>
    DefinedAt env t a
  | .inv a => DefinedAt env t a ∧ val env t a ≠ 0
  | .zpow a k => DefinedAt env t a ∧ (0 ≤ k ∨ val env t a ≠ 0)
  | .rpow a _ | .log a => DefinedAt env t a ∧ 0 < val env t a
  | .tan a | .sec a => DefinedAt env t a ∧ Real.cos (val env t a) ≠ 0
  | .cot a | .csc a => DefinedAt env t a ∧ Real.sin (val env t a) ≠ 0
  | .coth a | .csch a => DefinedAt env t a ∧ val env t a ≠ 0
  | .arcsin a => DefinedAt env t a ∧ |val env t a| < 1
  | .arccos a => DefinedAt env t a ∧ |val env t a| < 1
  | .algRoot P k => P ≠ 0 ∧ k < (realRoots P).length
  | .y => False

/-- **D-F1-X.** Does the formula mention `x`? (A root sum's `R` must not: its coefficients are constants.) -/
def hasX : DExpr → Bool
  | .x => true
  | .param _ | .rat _ | .pi | .algRoot _ _ => false
  | .add a b | .mul a b => hasX a || hasX b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .abs a | .sin a | .cos a | .tan a | .cot a
  | .sec a | .csc a | .sinh a | .cosh a | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a
  | .arccos a | .floor a => hasX a
  | .y => true

/-- **D-F1-O.** The input language inside the printed one, literally (`exp(q·log a)` stays as written: the printers'
rewrite to `a^q` is ADR 0070's rule A1, a U12 lemma). -/
def ofExpr : Risch.Build.Expr → DExpr
  | .x => .x
  | .rat q => .rat q
  | .add a b => .add (ofExpr a) (ofExpr b)
  | .mul a b => .mul (ofExpr a) (ofExpr b)
  | .neg a => .neg (ofExpr a)
  | .inv a => .inv (ofExpr a)
  | .zpow a k => .zpow (ofExpr a) k
  | .exp a => .exp (ofExpr a)
  | .log a => .log (ofExpr a)

end DExpr

/-- **D-F1-S.** A printed sum over the roots, `Σ_{R(α)=0} A(α)·log S(α, x)`. `R` and `S` are given by their
coefficients in `α`, lowest first, as formulas: `R`'s are constants (rational, or in the parameters: ADR 0070 U5),
`S`'s are functions of `x` (elements of the run's tower, and parameters). Today's printers have `A = α`. -/
structure RootSum where
  R : List DExpr
  A : ℚ[X]
  S : List DExpr

namespace RootSum

/-- `R` read through `env`, as a complex polynomial (its coefficients are read at `x = 0`; `AntiderivOn` requires
that they do not mention `x`). -/
noncomputable def polyR (env : ℕ → ℝ) (s : RootSum) : ℂ[X] :=
  ∑ i : Fin s.R.length, Polynomial.C (((s.R.get i).val env 0 : ℝ) : ℂ) * Polynomial.X ^ (i : ℕ)

/-- The complex roots of `R` (distinct). -/
noncomputable def roots (env : ℕ → ℝ) (s : RootSum) : Finset ℂ := (s.polyR env).roots.toFinset

/-- `S(α, t)`, for a complex `α`. -/
noncomputable def argAt (env : ℕ → ℝ) (s : RootSum) (α : ℂ) (t : ℝ) : ℂ :=
  ∑ i : Fin s.S.length, (((s.S.get i).val env t : ℝ) : ℂ) * α ^ (i : ℕ)

/-- `A(α)`. -/
noncomputable def coefAt (s : RootSum) (α : ℂ) : ℂ := (s.A.map (algebraMap ℚ ℂ)).eval α

/-- `polyR` of the empty list. -/
@[simp] theorem polyR_nil (env : ℕ → ℝ) (A : ℚ[X]) (S : List DExpr) : (⟨[], A, S⟩ : RootSum).polyR env = 0 := by
  simp [polyR]

/-- `polyR` by its lowest coefficient (Horner). -/
theorem polyR_cons (env : ℕ → ℝ) (c : DExpr) (R : List DExpr) (A : ℚ[X]) (S : List DExpr) :
    (⟨c :: R, A, S⟩ : RootSum).polyR env =
      Polynomial.C ((c.val env 0 : ℝ) : ℂ) + Polynomial.X * (⟨R, A, S⟩ : RootSum).polyR env := by
  simp only [polyR, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `argAt` of the empty list. -/
@[simp] theorem argAt_nil (env : ℕ → ℝ) (R : List DExpr) (A : ℚ[X]) (α : ℂ) (t : ℝ) :
    (⟨R, A, []⟩ : RootSum).argAt env α t = 0 := by
  simp [argAt]

/-- `argAt` by its lowest coefficient (Horner). -/
theorem argAt_cons (env : ℕ → ℝ) (R : List DExpr) (A : ℚ[X]) (c : DExpr) (S : List DExpr) (α : ℂ) (t : ℝ) :
    (⟨R, A, c :: S⟩ : RootSum).argAt env α t =
      ((c.val env t : ℝ) : ℂ) + α * (⟨R, A, S⟩ : RootSum).argAt env α t := by
  simp only [argAt, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **D-F1-W.** The sum is well formed at `env` on `I`: `R`'s coefficients are constants, defined, and `R ≠ 0`
(else the sum would be empty and read `0`), and `S`'s coefficients are defined on `I`. -/
def WellFormed (env : ℕ → ℝ) (s : RootSum) (I : Set ℝ) : Prop :=
  (∀ c ∈ s.R, c.hasX = false ∧ c.DefinedAt env 0) ∧ s.polyR env ≠ 0 ∧
    ∀ t ∈ I, ∀ c ∈ s.S, c.DefinedAt env t

end RootSum

/-- **D-F1-L.** `ℓ` is a continuous logarithm of `g` on `I`. -/
def ContLog (g : ℝ → ℂ) (I : Set ℝ) (ℓ : ℝ → ℂ) : Prop :=
  ContinuousOn ℓ I ∧ ∀ t ∈ I, Complex.exp (ℓ t) = g t

/-- A function with a continuous logarithm on `I` has no zero on `I` (`exp` never vanishes): a reading
(`DForm.ReadsOn`) exists only where every `S(α, ·)` is nonzero. -/
theorem ContLog.ne_zero {g : ℝ → ℂ} {I : Set ℝ} {ℓ : ℝ → ℂ} (h : ContLog g I ℓ) {t : ℝ} (ht : t ∈ I) : g t ≠ 0 := by
  rw [← h.2 t ht]; exact Complex.exp_ne_zero _

/-- **D-F1-F.** A printed answer: a single-valued part and sums over roots (the sums are summands: no printer
nests a `Σ` inside another construct, ADR 0072 §5). -/
structure DForm where
  main : DExpr
  sums : List RootSum

namespace DForm

/-- The value of the sums for a choice `ℓ` of logarithms: `Σ_j Re Σ_α A_j(α)·ℓ_{j,α}(t)`. -/
noncomputable def sumsVal (env : ℕ → ℝ) (d : DForm) (ℓ : ℕ → ℂ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∑ j : Fin d.sums.length,
    (∑ α ∈ (d.sums.get j).roots env, (d.sums.get j).coefAt α * ℓ j α t).re

/-- `sumsVal` with no sums. -/
@[simp] theorem sumsVal_nil (env : ℕ → ℝ) (m : DExpr) (ℓ : ℕ → ℂ → ℝ → ℂ) (t : ℝ) :
    (⟨m, []⟩ : DForm).sumsVal env ℓ t = 0 := by
  simp [sumsVal]

/-- `sumsVal` by its first sum. -/
theorem sumsVal_cons (env : ℕ → ℝ) (m : DExpr) (s : RootSum) (ss : List RootSum) (ℓ : ℕ → ℂ → ℝ → ℂ) (t : ℝ) :
    (⟨m, s :: ss⟩ : DForm).sumsVal env ℓ t =
      (∑ α ∈ s.roots env, s.coefAt α * ℓ 0 α t).re + (⟨m, ss⟩ : DForm).sumsVal env (fun j => ℓ (j + 1)) t := by
  simp only [sumsVal, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, List.get_eq_getElem,
    List.getElem_cons_zero, List.getElem_cons_succ]

/-- **D-F1-RO.** `F` is a reading of the printed answer on `I`: the single-valued part's value plus, for each sum
over roots, `Re Σ_α A(α)·ℓ_α` for some continuous logarithms `ℓ_α` of `S(α, ·)` on `I`. -/
def ReadsOn (env : ℕ → ℝ) (d : DForm) (I : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ ℓ : ℕ → ℂ → ℝ → ℂ,
    (∀ j : Fin d.sums.length, ∀ α ∈ (d.sums.get j).roots env,
      ContLog ((d.sums.get j).argAt env α) I (ℓ j α)) ∧
    ∀ t ∈ I, F t = d.main.val env t + d.sumsVal env ℓ t

/-- **D-F1-A.** The claim a printed answer makes on `I`: it is defined on `I` (the single-valued part, and every sum
well formed), and some reading is an antiderivative of `f` there. (Constants per interval are free: the claim is
made interval by interval.) -/
def AntiderivOn (env : ℕ → ℝ) (d : DForm) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ s ∈ d.sums, s.WellFormed env I) ∧
    ∃ F : ℝ → ℝ, d.ReadsOn env I F ∧ ∀ t ∈ I, d.main.DefinedAt env t ∧ HasDerivAt F (f t) t

end DForm

/-! ## F1-E: the input language -/

open Risch.Build Risch.Interval

/-- **F1-E1.** On the input language the value is `realValAt`. -/
theorem val_ofExpr (env : ℕ → ℝ) (t : ℝ) (e : Expr) : (DExpr.ofExpr e).val env t = realValAt t e := by
  induction e <;> simp_all [DExpr.ofExpr, DExpr.val, realValAt]

/-- The real reading of one subterm's own condition. -/
private def LocalReal (t : ℝ) (s : Expr) : Prop := ∀ c, Expr.condOf s = some c → c.RealHoldsAt t

private theorem conds_iff (t : ℝ) (e : Expr) :
    (∀ cd ∈ e.conditions, cd.RealHoldsAt t) ↔ ∀ s ∈ e.subterms, LocalReal t s := by
  rw [Expr.conditions_eq]
  simp only [List.mem_filterMap, LocalReal]
  constructor
  · rintro h s hs c hc; exact h c ⟨s, hs, hc⟩
  · rintro h c ⟨s, hs, hc⟩; exact h s hs c hc

/-- **F1-E2.** On the input language the domain is exactly `Expr.conditions`. -/
theorem definedAt_ofExpr_iff (env : ℕ → ℝ) (t : ℝ) (e : Expr) :
    (DExpr.ofExpr e).DefinedAt env t ↔ ∀ cd ∈ e.conditions, cd.RealHoldsAt t := by
  rw [conds_iff]
  induction e with
  | x => simp [DExpr.ofExpr, DExpr.DefinedAt, Expr.subterms, Expr.post, Expr.ins, LocalReal, Expr.condOf]
  | rat q => simp [DExpr.ofExpr, DExpr.DefinedAt, Expr.subterms, Expr.post, Expr.ins, LocalReal, Expr.condOf]
  | add a b iha ihb =>
    simp only [DExpr.ofExpr, DExpr.DefinedAt, iha, ihb, Expr.mem_subterms_add]
    constructor
    · rintro ⟨ha, hb⟩ s (rfl | hs | hs)
      · intro c hc; simp [Expr.condOf] at hc
      · exact ha s hs
      · exact hb s hs
    · intro h; exact ⟨fun s hs => h s (.inr (.inl hs)), fun s hs => h s (.inr (.inr hs))⟩
  | mul a b iha ihb =>
    simp only [DExpr.ofExpr, DExpr.DefinedAt, iha, ihb, Expr.mem_subterms_mul]
    constructor
    · rintro ⟨ha, hb⟩ s (rfl | hs | hs)
      · intro c hc; simp [Expr.condOf] at hc
      · exact ha s hs
      · exact hb s hs
    · intro h; exact ⟨fun s hs => h s (.inr (.inl hs)), fun s hs => h s (.inr (.inr hs))⟩
  | neg a ih =>
    simp only [DExpr.ofExpr, DExpr.DefinedAt, ih, Expr.mem_subterms_unary (f := Expr.neg) rfl]
    constructor
    · rintro h s (rfl | hs)
      · intro c hc; simp [Expr.condOf] at hc
      · exact h s hs
    · intro h s hs; exact h s (.inr hs)
  | inv a ih =>
    simp only [DExpr.ofExpr, DExpr.DefinedAt, ih, Expr.mem_subterms_unary (f := Expr.inv) rfl, val_ofExpr]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · intro c hc; simp only [Expr.condOf, Option.some.injEq] at hc; subst hc; exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl) _ rfl⟩
  | zpow a k ih =>
    simp only [DExpr.ofExpr, DExpr.DefinedAt, ih, Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl,
      val_ofExpr]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · intro c hc
        by_cases hk : k < 0
        · simp only [Expr.condOf, hk, ite_true, Option.some.injEq] at hc; subst hc
          exact h0.resolve_left (not_le.2 hk)
        · simp [Expr.condOf, hk] at hc
      · exact h s hs
    · intro h
      refine ⟨fun s hs => h s (.inr hs), ?_⟩
      by_cases hk : k < 0
      · exact .inr (h _ (.inl rfl) (.nonzero a) (by simp [Expr.condOf, hk]))
      · exact .inl (not_lt.1 hk)
  | exp a ih =>
    simp only [DExpr.ofExpr, DExpr.DefinedAt, ih, Expr.mem_subterms_unary (f := Expr.exp) rfl]
    constructor
    · rintro h s (rfl | hs)
      · intro c hc; simp only [Expr.condOf, Option.some.injEq] at hc; subst hc; trivial
      · exact h s hs
    · intro h s hs; exact h s (.inr hs)
  | log a ih =>
    simp only [DExpr.ofExpr, DExpr.DefinedAt, ih, Expr.mem_subterms_unary (f := Expr.log) rfl, val_ofExpr]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · intro c hc; simp only [Expr.condOf, Option.some.injEq] at hc; subst hc; exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl) _ rfl⟩

/-! ## F1-U: readings differ by a constant -/

/-- Two continuous logarithms of one function differ by a constant on a preconnected set. -/
theorem ContLog.sub_eq {g : ℝ → ℂ} {I : Set ℝ} (hI : IsPreconnected I) {ℓ ℓ' : ℝ → ℂ}
    (h : ContLog g I ℓ) (h' : ContLog g I ℓ') {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ℓ s - ℓ' s = ℓ t - ℓ' t := by
  -- `ℓ − ℓ'` takes values in `2πiℤ`
  have hk : ∀ u ∈ I, ∃ n : ℤ, ℓ u - ℓ' u = n * (2 * Real.pi * Complex.I) := by
    intro u hu
    have : Complex.exp (ℓ u - ℓ' u) = 1 := by
      rw [Complex.exp_sub, h.2 u hu, ← h'.2 u hu, div_self (Complex.exp_ne_zero _)]
    exact Complex.exp_eq_one_iff.1 this
  -- its imaginary part over `2π` is a continuous integer-valued function
  set k : ℝ → ℝ := fun u => (ℓ u - ℓ' u).im / (2 * Real.pi) with hkdef
  have hkint : ∀ u ∈ I, ∃ n : ℤ, k u = n ∧ ℓ u - ℓ' u = n * (2 * Real.pi * Complex.I) := by
    intro u hu
    obtain ⟨n, hn⟩ := hk u hu
    refine ⟨n, ?_, hn⟩
    simp only [hkdef, hn]
    have : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = n * (2 * Real.pi) := by simp
    rw [this, mul_div_assoc, div_self (by positivity), mul_one]
  have hkc : ContinuousOn k I :=
    (Complex.continuous_im.comp_continuousOn (h.1.sub h'.1)).div_const _
  have himg : IsPreconnected (k '' I) := hI.image k hkc
  obtain ⟨m, hm, hsm⟩ := hkint s hs
  obtain ⟨n, hn, htn⟩ := hkint t ht
  suffices hmn : m = n by rw [hsm, htn, hmn]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hmem : ((m : ℝ) + 1 / 2) ∈ k '' I := by
      refine himg.Icc_subset ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ ⟨?_, ?_⟩
      · rw [hm]; linarith
      · rw [hn]; have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        linarith
    obtain ⟨u, hu, hku⟩ := hmem
    obtain ⟨p, hp, -⟩ := hkint u hu
    rw [hp] at hku
    have h1 : (m : ℝ) < p := by linarith
    have h2 : (p : ℝ) < m + 1 := by linarith
    have h1' : m < p := by exact_mod_cast h1
    have h2' : p < m + 1 := by exact_mod_cast h2
    omega
  · have hmem : ((n : ℝ) + 1 / 2) ∈ k '' I := by
      refine himg.Icc_subset ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ ⟨?_, ?_⟩
      · rw [hn]; linarith
      · rw [hm]; have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        linarith
    obtain ⟨u, hu, hku⟩ := hmem
    obtain ⟨p, hp, -⟩ := hkint u hu
    rw [hp] at hku
    have h1 : (n : ℝ) < p := by linarith
    have h2 : (p : ℝ) < n + 1 := by linarith
    have h1' : n < p := by exact_mod_cast h1
    have h2' : p < n + 1 := by exact_mod_cast h2
    omega

/-- **F1-U.** On a connected `I`, any two readings differ by a constant (so the claim does not depend on the choice
of logarithms, and "up to a constant on each interval" is the claim's form). -/
theorem DForm.readsOn_sub_const (env : ℕ → ℝ) (d : DForm) {I : Set ℝ} (hI : IsPreconnected I) {F G : ℝ → ℝ}
    (hF : d.ReadsOn env I F) (hG : d.ReadsOn env I G) : ∃ c : ℝ, ∀ t ∈ I, F t - G t = c := by
  obtain ⟨ℓ, hℓ, hFe⟩ := hF
  obtain ⟨ℓ', hℓ', hGe⟩ := hG
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun t ht => ht.elim⟩
  refine ⟨F t₀ - G t₀, fun t ht => ?_⟩
  rw [hFe t ht, hGe t ht, hFe t₀ ht₀, hGe t₀ ht₀]
  have key : d.sumsVal env ℓ t - d.sumsVal env ℓ' t = d.sumsVal env ℓ t₀ - d.sumsVal env ℓ' t₀ := by
    simp only [DForm.sumsVal, ← Finset.sum_sub_distrib, ← Complex.sub_re, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [(hℓ j α hα).sub_eq hI (hℓ' j α hα) ht ht₀]
  linarith

/-! ## F1-N: a reading exists -/

/-- A continuous function with no zero on an open convex set has a continuous logarithm there (a lift through
`exp : ℂ → ℂ∖{0}`, a covering map; as ADR 0069's `contArg_exists`). -/
theorem exists_contLog {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I) {g : ℝ → ℂ} (hg : ContinuousOn g I)
    (h0 : ∀ t ∈ I, g t ≠ 0) : ∃ ℓ, ContLog g I ℓ := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, continuousOn_empty _, fun t ht => ht.elim⟩
  have : ContractibleSpace I := hIc.contractibleSpace hne
  have : LocallyPathConnectedSpace I := hIo.locallyPathConnectedSpace
  let f : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun u => ⟨g u, h0 u u.2⟩, (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩
  obtain ⟨a₀⟩ := hne.to_subtype
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f a₀
    (Complex.log (g a₀)) (Subtype.ext (Complex.exp_log (h0 _ a₀.2)))
  refine ⟨fun t => if ht : t ∈ I then L ⟨t, ht⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : I.domRestrict (fun t => if ht : t ∈ I then L ⟨t, ht⟩ else 0) = fun u => L u := by
      funext u; simp [Set.domRestrict, u.2]
    rw [this]; exact L.continuous
  · intro t ht
    simp only [ht, ↓reduceDIte]
    exact congrArg Subtype.val (congrFun hL ⟨t, ht⟩)

/-- **F1-N.** Non-vacuity of the reading: on an open interval (open and convex) where every `S(α, ·)` is continuous
and nonzero, a reading exists. -/
theorem DForm.exists_readsOn (env : ℕ → ℝ) (d : DForm) {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hc : ∀ s ∈ d.sums, ∀ α ∈ s.roots env, ContinuousOn (s.argAt env α) I)
    (h0 : ∀ s ∈ d.sums, ∀ α ∈ s.roots env, ∀ t ∈ I, s.argAt env α t ≠ 0) : ∃ F, d.ReadsOn env I F := by
  classical
  let ℓ : ℕ → ℂ → ℝ → ℂ := fun j α =>
    if h : ∃ ℓ₀, ContLog ((d.sums.getD j ⟨[], 0, []⟩).argAt env α) I ℓ₀ then h.choose else fun _ => 0
  refine ⟨fun t => d.main.val env t + d.sumsVal env ℓ t, ℓ, fun j α hα => ?_, fun t _ => rfl⟩
  have hj : d.sums.getD j ⟨[], 0, []⟩ = d.sums.get j := by
    simp [List.getD_eq_getElem?_getD]
  have hmem : d.sums.get j ∈ d.sums := List.get_mem _ _
  have hex : ∃ ℓ₀, ContLog ((d.sums.getD j ⟨[], 0, []⟩).argAt env α) I ℓ₀ := by
    rw [hj]; exact exists_contLog hIo hIc (hc _ hmem α hα) (h0 _ hmem α hα)
  have : ℓ j α = hex.choose := by simp only [ℓ, hex, ↓reduceDIte]
  rw [this, ← hj]
  exact hex.choose_spec

end Risch.Printed
