import Risch.Interval.Basic
import Risch.Build.Expr

/-!
# The interval layer, part 2: the evaluator and the checker (ADR 0026, I7–I9)

Definitions signed off in ADR 0026 (draft v2.1, Appendix A), verbatim: `realValAt`, `realVal`,
`evalIAt`, `evalI`, `nearI` (I7), `Expr.Cond.RealHoldsAt`, `Expr.Cond.RealHolds`, `posB`, `negB`
(I8), `checkRealAt`, `checkReal` (I9).

Statements proved here: `evalIAt_mem` (I-g, with no hypothesis: every operation that cannot bound
its result returns `univ`), `evalI_mem` (I-g′), `nearI_mem` (I-g″), `checkRealAt_sound` (I-h),
`checkReal_sound` (I-h′).

**Our interface** (decision 3): every other file sees only `Mem`, `realValAt`/`realVal`,
`evalIAt`/`evalI`, `nearI`, `Cond.RealHoldsAt`/`Cond.RealHolds`, `checkRealAt`/`checkReal` and their
soundness statements.
-/

namespace Risch.Interval

open Inclusion

/-! ## I7: the real reading of an expression, and its evaluator -/

open Risch.Build

/-- **I7.** The real reading of an expression with `x ↦ r`: `exp ↦ Real.exp`, `log ↦ Real.log`
(Mathlib's total versions; a condition's real reading says where they mean what they should). -/
noncomputable def realValAt (r : ℝ) : Expr → ℝ
  | .x => r
  | .rat q => q
  | .add a b => realValAt r a + realValAt r b
  | .mul a b => realValAt r a * realValAt r b
  | .neg a => - realValAt r a
  | .inv a => (realValAt r a)⁻¹
  | .zpow a k => realValAt r a ^ k
  | .exp a => Real.exp (realValAt r a)
  | .log a => Real.log (realValAt r a)

/-- **I7.** The real reading of a closed expression (`x ↦ 0`; only closed expressions are read
this way). -/
noncomputable def realVal (e : Expr) : ℝ := realValAt 0 e

/-- **I7.** The interval evaluator with `x ↦ X` (an enclosure of the point or range read). -/
def evalIAt (prec : ℕ) (X : DI) : Expr → DI
  | .x => X
  | .rat q => ratI q prec
  | .add a b => (evalIAt prec X a).add (evalIAt prec X b)
  | .mul a b => (evalIAt prec X a).mul (evalIAt prec X b)
  | .neg a => (evalIAt prec X a).neg
  | .inv a => invI prec (evalIAt prec X a)
  | .zpow a k =>
      if 0 ≤ k then (evalIAt prec X a).pow k.toNat
      else invI prec ((evalIAt prec X a).pow k.natAbs)
  | .exp a => expI prec (evalIAt prec X a)
  | .log a => logI prec (evalIAt prec X a)

/-- **I7.** The interval evaluator with `x ↦` unbounded (sound for every reading of `x`). -/
def evalI (prec : ℕ) (e : Expr) : DI := evalIAt prec (Interval.univ Dyadic) e

/-- **I7′ (v2, the sample point).** The closed neighbourhood `[x₀ − 2^{-prec}, x₀ + 2^{-prec}]`,
rounded outward. -/
def nearI (x₀ : ℚ) (prec : ℕ) : DI :=
  Interval.Icc (dDown (x₀ - 1 / 2 ^ prec) prec) (dUp (x₀ + 1 / 2 ^ prec) prec)

/-! ## I8: real readings of conditions, and their checker -/

/-- **I8.** What a condition says in the real reading at `x = r`: a nonzero argument, a positive
`log` argument; an `exp` argument is always allowed. (The real model, S7, will show that this is
`Cond.Holds` there; until then the real-only conditions are hypotheses.) -/
def _root_.Risch.Build.Expr.Cond.RealHoldsAt (r : ℝ) : Expr.Cond → Prop
  | .nonzero a => realValAt r a ≠ 0
  | .logArg a => 0 < realValAt r a
  | .expArg _ => True

/-- **I8.** The real reading of a closed condition. -/
def _root_.Risch.Build.Expr.Cond.RealHolds (c : Expr.Cond) : Prop := c.RealHoldsAt 0

/-- Is the interval's finite lower end positive? -/
def posB (I : DI) : Bool := match lo? I with | some a => decide (0 < a) | none => false
/-- Is the interval's finite upper end negative? -/
def negB (I : DI) : Bool := match hi? I with | some b => decide (b < 0) | none => false

/-- **I9.** The checker with `x ↦ X`: does the enclosure at `prec` exclude `0` (or prove
positivity) for every reading of `x` in `X`? -/
def checkRealAt (prec : ℕ) (X : DI) : Expr.Cond → Bool
  | .nonzero a => posB (evalIAt prec X a) || negB (evalIAt prec X a)
  | .logArg a => posB (evalIAt prec X a)
  | .expArg _ => true

/-- **I9.** The checker for closed conditions (`x ↦` unbounded, so it never certifies a
condition whose value depends on `x`). -/
def checkReal (prec : ℕ) (c : Expr.Cond) : Bool := checkRealAt prec (Interval.univ Dyadic) c


/-! ## Statements (I-g–I-h′) -/

/-- **I-g. The evaluator is sound** for every reading `r ∈ X` of `x` (`Real.log` and `⁻¹` are total,
and every operation that cannot bound its result returns `univ`). -/
theorem evalIAt_mem (prec : ℕ) {r : ℝ} {X : DI} (hr : Mem r X) (e : Expr) :
    Mem (realValAt r e) (evalIAt prec X e) := by
  induction e with
  | x => exact hr
  | rat q => exact ratI_mem q prec
  | add a b iha ihb => exact Inclusion.IntervalDyadicReal.add_mem iha ihb
  | mul a b iha ihb => exact Inclusion.IntervalDyadicReal.mul_mem iha ihb
  | neg a iha => exact Inclusion.IntervalDyadicReal.neg_mem iha
  | inv a iha => exact invI_mem prec iha
  | zpow a k iha =>
    simp only [realValAt, evalIAt]
    split_ifs with hk
    · have hpow := Inclusion.IntervalDyadicReal.pow_mem k.toNat iha
      rwa [← zpow_natCast, Int.toNat_of_nonneg hk] at hpow
    · have hpow := invI_mem prec (Inclusion.IntervalDyadicReal.pow_mem k.natAbs iha)
      rwa [← zpow_natCast, ← zpow_neg, Int.natCast_natAbs, abs_of_neg (not_le.mp hk),
        neg_neg] at hpow
  | exp a iha => exact expI_mem prec iha
  | log a iha => exact logI_mem prec iha

/-- **I-g′.** The closed form: `x ↦ univ` encloses every reading, in particular `0`. -/
theorem evalI_mem (prec : ℕ) (e : Expr) : Mem (realVal e) (evalI prec e) :=
  evalIAt_mem prec (mem_univ 0) e

/-- **I-g″. The neighbourhood is sound:** it contains every real within `2^{-prec}` of `x₀`. -/
theorem nearI_mem (x₀ : ℚ) (prec : ℕ) {r : ℝ} (hr : |r - x₀| ≤ 1 / 2 ^ prec) :
    Mem r (nearI x₀ prec) := by
  rw [abs_le] at hr
  unfold nearI
  refine mem_Icc (fun c hc => ?_) (fun c hc => ?_) <;> cases hc
  · exact dDown_le_real prec (by push_cast; linarith)
  · exact le_dUp_real prec (by push_cast; linarith)

theorem posB_spec {v : ℝ} {I : DI} (hv : Mem v I) (h : posB I = true) : 0 < v := by
  unfold posB at h
  split at h
  · rename_i a ha
    exact (dyadic_pos_real (of_decide_eq_true h)).trans_le (lo_le hv ha)
  · cases h

theorem negB_spec {v : ℝ} {I : DI} (hv : Mem v I) (h : negB I = true) : v < 0 := by
  unfold negB at h
  split at h
  · rename_i b hb
    exact (le_hi hv hb).trans_lt (dyadic_neg_real (of_decide_eq_true h))
  · cases h

/-- **I-h. The checker is sound** at every reading `r ∈ X`. -/
theorem checkRealAt_sound {prec : ℕ} {X : DI} {r : ℝ} (hr : Mem r X) {c : Expr.Cond}
    (h : checkRealAt prec X c = true) : c.RealHoldsAt r := by
  cases c with
  | nonzero a =>
    simp only [checkRealAt, Bool.or_eq_true] at h
    have hm := evalIAt_mem prec hr a
    rcases h with h | h
    · exact (posB_spec hm h).ne'
    · exact (negB_spec hm h).ne
  | logArg a => exact posB_spec (evalIAt_mem prec hr a) h
  | expArg _ => trivial

/-- **I-h′. The closed checker is sound.** -/
theorem checkReal_sound {prec : ℕ} {c : Expr.Cond} (h : checkReal prec c = true) : c.RealHolds :=
  checkRealAt_sound (mem_univ 0) h

end Risch.Interval
