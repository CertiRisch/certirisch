import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Risch.Lint.DroppedHyp

/-!
# The interval layer, part 1: dyadic intervals and the elementary functions (ADR 0026, I1–I6)

Definitions signed off in ADR 0026 (draft v2.1, Appendix A), verbatim: `DI`, `Mem`, `dDown`,
`dUp`, `ratI`, `lo?`, `hi?` (I1), `invI` (I2), `taylor`, `halvings`, `expPt`, `expI` (I3),
`logBracket`, `logLoPt`, `logHiPt`, `logI` (I4), `sqrtI` (I5), `piI` (I6).

Statements proved here: `ratI_mem` (I-a), `invI_mem` (I-b), `expI_mem` (I-c), `logI_mem` (I-d),
`sqrtI_mem` (I-e), `piI_mem` (I-f).

Mathlib's `dyadic_interval` library (`Inclusion.Interval Dyadic`) is used in `Risch/Interval/`
and nowhere else (decision 3).

The exp enclosure is Taylor with argument halving (`Real.exp_bound`), rounded outward at every
squaring. The log enclosure is **verified by exp**: a candidate `l` is kept only if
`exp(l) ≤ a` is certified by `expPt`'s upper bound, so its soundness is `expPt`'s plus
monotonicity. `√` likewise is verified by exact dyadic squaring. `π` comes from Mathlib's
20-digit bounds (`Real.pi_gt_d20`, `Real.pi_lt_d20`).
-/

namespace Risch.Interval

open Inclusion

/-- **I1.** A dyadic interval (possibly unbounded): Mathlib's `Inclusion.Interval Dyadic`. -/
abbrev DI := Inclusion.Interval Dyadic

/-- **I1.** Real membership: `x` lies between the real readings of the finite endpoints. -/
def Mem (x : ℝ) (I : DI) : Prop := x ∈ I.map Dyadic.toReal

/-- **I1.** Outward rounding of a rational at `prec` bits: down. -/
def dDown (q : ℚ) (prec : ℕ) : Dyadic := q.toDyadic prec

/-- **I1.** Outward rounding of a rational at `prec` bits: up. -/
def dUp (q : ℚ) (prec : ℕ) : Dyadic :=
  let l := q.toDyadic prec
  if l.toRat = q then l else l + Dyadic.step prec

/-- **I1.** The enclosure of a rational: Mathlib's `Inclusion.IntervalDyadicReal.rat` (review L-3;
its soundness is Mathlib's `ratCast_mem`). -/
def ratI (q : ℚ) (prec : ℕ) : DI := Inclusion.IntervalDyadicReal.rat q prec

/-- The finite lower endpoint, if any. -/
def lo? (I : DI) : Option Dyadic := I.lb
/-- The finite upper endpoint, if any. -/
def hi? (I : DI) : Option Dyadic := I.ub

/-- **I2.** Inverse: `[1/b, 1/a]` (rounded outward) when `0 < a ≤ b` or `a ≤ b < 0`; otherwise
unbounded. -/
def invI (prec : ℕ) (I : DI) : DI :=
  match lo? I, hi? I with
  | some a, some b =>
    if 0 < a ∨ b < 0 then Interval.Icc (dDown (1 / b.toRat) prec) (dUp (1 / a.toRat) prec)
    else Interval.univ Dyadic
  | _, _ => Interval.univ Dyadic

/-- The Taylor sum `Σ_{m<n} zᵐ/m!` and the remainder bound `|z|ⁿ(n+1)/(n!·n)` (`Real.exp_bound`). -/
def taylor (z : ℚ) (n : ℕ) : ℚ × ℚ :=
  let s := ((List.range n).map fun m => z ^ m / (m.factorial : ℚ)).sum
  (s, |z| ^ n * (n + 1) / ((n.factorial : ℚ) * n))

/-- The number of halvings that bring `|y|` to at most `1/2`. -/
def halvings (y : ℚ) : ℕ := Nat.log2 (Int.natAbs (⌈|y|⌉)) + 2

/-- **I3.** Bounds on `exp y` at a rational point: `exp(y/2ᵏ)` by Taylor, then `k` squarings,
each rounded outward at `prec` bits. Squaring keeps the lower bound only when it is positive
(else `0`, still a lower bound of `exp`): an explicit check, so `expI_mem` needs no invariant
(review L-1). -/
def expPt (y : ℚ) (prec : ℕ) : ℚ × ℚ :=
  let k := halvings y
  let z := y / 2 ^ k
  let n := prec / 2 + 8
  let (s, r) := taylor z n
  let sq (lh : ℚ × ℚ) : ℚ × ℚ :=
    (if 0 < lh.1 then (dDown (lh.1 * lh.1) (prec + 8)).toRat else 0,
      (dUp (lh.2 * lh.2) (prec + 8)).toRat)
  (List.range k).foldl (fun lh _ => sq lh)
    ((dDown (s - r) (prec + 8)).toRat, (dUp (s + r) (prec + 8)).toRat)

/-! ### `expPt` without a gcd per Taylor term (known debt `2026-12-17-interval-taylor-exact-sums`)

`taylor` sums `Σ zᵐ/m!` in normalized `ℚ`, so each of its `n` additions computes a gcd of
numbers that grow to thousands of bits (at `prec = 160`, about 15,000). `expPtE` computes the
same pair from one unnormalized integer fraction (`tLoop`) and one integer floor division per
bound (`dDownZ`, `dUpZ`); `expPt_eq_expPtE` (`@[csimp]`) proves the two equal, so compiled code
runs `expPtE` while `expPt`, the signed-off definition, and every statement about it are
unchanged. It sits here, before `expPt`'s callers, so that their compiled code uses it. -/

/-- `dDown (mkRat X Y) p` as one integer floor division (no gcd). -/
def dDownZ (X : Int) (Y : Nat) (p : Nat) : Dyadic := .ofIntWithPrec ((X <<< p) / (Y : Int)) p

/-- `dUp (mkRat X Y) p` likewise: one step up unless the division is exact. -/
def dUpZ (X : Int) (Y : Nat) (p : Nat) : Dyadic :=
  if (X <<< p) % (Y : Int) = 0 then dDownZ X Y p else dDownZ X Y p + Dyadic.step p

theorem dDown_mkRat (X : Int) (Y : Nat) (p : Nat) : dDown (mkRat X Y) p = dDownZ X Y p := by
  simp [dDown, dDownZ, Rat.toDyadic_mkRat]

theorem dUp_mkRat (X : Int) (Y : Nat) (hY : Y ≠ 0) (p : Nat) :
    dUp (mkRat X Y) p = dUpZ X Y p := by
  have hl := dDown_mkRat X Y p
  simp only [dDown] at hl
  unfold dUp dUpZ
  simp only [hl]
  congr 1
  apply propext
  have hY' : (Y : ℚ) ≠ 0 := by exact_mod_cast hY
  rw [dDownZ, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Rat.mkRat_eq_div, Int.shiftLeft_eq,
    zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_eq_div_iff (by positivity) hY']
  have hdm := Int.mul_ediv_add_emod (X * 2 ^ p) (Y : Int)
  generalize X * 2 ^ p / (Y : Int) = q at hdm ⊢
  generalize X * 2 ^ p % (Y : Int) = r at hdm ⊢
  constructor
  · intro h
    have h' : q * (Y : Int) = X * 2 ^ p := by exact_mod_cast h
    linear_combination hdm - h'
  · intro h
    subst h
    have h' : q * (Y : Int) = X * 2 ^ p := by linear_combination hdm
    exact_mod_cast h'

/-- The Taylor sum as one unnormalized fraction `S / D`: after `j` terms, `S/D = Σ_{m<j} zᵐ/m!`
with `z = a/b`, `D = b^(j-1)·(j-1)!` and `P = aʲ`. -/
def tLoop (a : Int) (b : Nat) : Nat → Nat → Int × Nat × Int → Int × Nat × Int
  | 0, _, st => st
  | c + 1, j, (S, D, P) => tLoop a b c (j + 1) (S * ((j * b : Nat) : Int) + P, D * (j * b), P * a)

theorem tLoop_spec (a : Int) (b : Nat) (hb : b ≠ 0) :
    ∀ (c j : Nat) (S : Int) (D : Nat) (P : Int), 1 ≤ j →
      D = b ^ (j - 1) * (j - 1).factorial → P = a ^ j →
      (S : ℚ) / D = ((List.range j).map fun m => ((a : ℚ) / b) ^ m / (m.factorial : ℚ)).sum →
      let r := tLoop a b c j (S, D, P)
      r.2.1 = b ^ (j + c - 1) * (j + c - 1).factorial ∧
      (r.1 : ℚ) / r.2.1 =
        ((List.range (j + c)).map fun m => ((a : ℚ) / b) ^ m / (m.factorial : ℚ)).sum := by
  intro c
  induction c with
  | zero => intro j S D P _ hD _ hS; simpa [tLoop] using ⟨hD, hS⟩
  | succ c ih =>
    intro j S D P hj hD hP hS
    simp only [tLoop]
    have := ih (j + 1) (S * ((j * b : Nat) : Int) + P) (D * (j * b)) (P * a) (by omega) ?_ ?_ ?_
    · simpa [show j + 1 + c = j + (c + 1) by omega] using this
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, hD, Nat.factorial_succ, pow_succ]; ring
    · rw [hP, pow_succ]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hD
      rw [List.range_succ, List.map_append, List.sum_append, ← hS, hD, hP]
      have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
      have hf : ((i.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
      have hi : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.factorial_succ, div_pow]
      push_cast
      field_simp
      ring

/-- `expPt` with the Taylor pair formed as one unnormalized integer fraction (`tLoop`) and rounded
by one integer division (`dDownZ`, `dUpZ`): the same value, without a gcd per term. -/
def expPtE (y : ℚ) (prec : ℕ) : ℚ × ℚ :=
  let k := halvings y
  let n := prec / 2 + 8
  let a := y.num
  let b : Nat := y.den * 2 ^ k
  let t := tLoop a b (n - 1) 1 (1, 1, a)
  let m : Nat := b * n * n
  let RN : Int := ((a.natAbs ^ n * (n + 1) : Nat) : Int)
  let sq (lh : ℚ × ℚ) : ℚ × ℚ :=
    (if 0 < lh.1 then (dDown (lh.1 * lh.1) (prec + 8)).toRat else 0,
      (dUp (lh.2 * lh.2) (prec + 8)).toRat)
  (List.range k).foldl (fun lh _ => sq lh)
    ((dDownZ (t.1 * m - RN) (t.2.1 * m) (prec + 8)).toRat,
      (dUpZ (t.1 * m + RN) (t.2.1 * m) (prec + 8)).toRat)

/-- The Taylor pair of `expPt` as one fraction: `s ∓ r = (S·m ∓ RN) / (D·m)`. -/
theorem taylor_pm (y : ℚ) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    let a := y.num
    let b : Nat := y.den * 2 ^ k
    let t := tLoop a b (n - 1) 1 (1, 1, a)
    let m : Nat := b * n * n
    let RN : Int := ((a.natAbs ^ n * (n + 1) : Nat) : Int)
    t.2.1 * m ≠ 0 ∧
    (taylor (y / 2 ^ k) n).1 - (taylor (y / 2 ^ k) n).2 = mkRat (t.1 * m - RN) (t.2.1 * m) ∧
    (taylor (y / 2 ^ k) n).1 + (taylor (y / 2 ^ k) n).2 = mkRat (t.1 * m + RN) (t.2.1 * m) := by
  intro a b t m RN
  have hb : b ≠ 0 := Nat.mul_ne_zero y.den_nz (by positivity)
  have hz : y / 2 ^ k = (a : ℚ) / b := by
    simp only [a, b]; push_cast
    conv_lhs => rw [← Rat.num_div_den y]
    rw [div_div]
  obtain ⟨hD, hS⟩ := tLoop_spec a b hb (n - 1) 1 1 1 a le_rfl (by simp) (by simp) (by simp)
  simp only [show 1 + (n - 1) = n by omega] at hD hS
  have hDm : t.2.1 * m = b ^ n * n.factorial * n := by
    rw [hD]; simp only [m]
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]; ring
  have hm0 : t.2.1 * m ≠ 0 := by
    rw [hDm]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (pow_ne_zero _ hb) n.factorial_ne_zero) (by omega)
  have hD0 : (t.2.1 : ℚ) ≠ 0 := by
    intro h; apply hm0; rw [Nat.mul_eq_zero]; left; exact_mod_cast h
  have hm0' : (m : ℚ) ≠ 0 := by
    intro h; apply hm0; rw [Nat.mul_eq_zero]; right; exact_mod_cast h
  have hs : (taylor (y / 2 ^ k) n).1 = (t.1 : ℚ) / t.2.1 := by
    rw [hS, taylor, hz]
  have hr : (taylor (y / 2 ^ k) n).2 = (RN : ℚ) / (t.2.1 * m : ℕ) := by
    rw [taylor, hz, hDm]
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    simp only [RN, abs_div, div_pow, Nat.abs_cast]
    push_cast
    ring
  refine ⟨hm0, ?_, ?_⟩
  · rw [hs, hr, Rat.mkRat_eq_div]; push_cast; field_simp
  · rw [hs, hr, Rat.mkRat_eq_div]; push_cast; field_simp

theorem expPt_eq_expPtE_apply (y : ℚ) (prec : ℕ) : expPt y prec = expPtE y prec := by
  obtain ⟨h0, hm, hp⟩ := taylor_pm y (prec / 2 + 8) (by omega) (halvings y)
  have e : expPt y prec = (List.range (halvings y)).foldl (fun lh _ =>
      (if 0 < lh.1 then (dDown (lh.1 * lh.1) (prec + 8)).toRat else 0,
        (dUp (lh.2 * lh.2) (prec + 8)).toRat))
      ((dDown ((taylor (y / 2 ^ halvings y) (prec / 2 + 8)).1 -
          (taylor (y / 2 ^ halvings y) (prec / 2 + 8)).2) (prec + 8)).toRat,
        (dUp ((taylor (y / 2 ^ halvings y) (prec / 2 + 8)).1 +
          (taylor (y / 2 ^ halvings y) (prec / 2 + 8)).2) (prec + 8)).toRat) := rfl
  rw [e, hm, hp, dDown_mkRat, dUp_mkRat _ _ h0]
  rfl

/-- Compiled code runs `expPtE` in place of `expPt` (the values are equal). -/
@[csimp] theorem expPt_eq_expPtE : @expPt = @expPtE := by
  funext y prec; exact expPt_eq_expPtE_apply y prec

/-- **I3.** `exp` on an interval (monotone): `[exp lb, exp ub]`; `0` below when `lb = ⊥`. -/
def expI (prec : ℕ) (I : DI) : DI :=
  Interval.Icc
    (match lo? I with
      | some a => (dDown (expPt a.toRat prec).1 prec : WithBot Dyadic)
      | none => ((0 : Dyadic) : WithBot Dyadic))
    (match hi? I with
      | some b => (dUp (expPt b.toRat prec).2 prec : WithTop Dyadic)
      | none => ⊤)

/-- A rough bracket for `log a`, `a > 0`: `|log a| ≤ bits` (untrusted; only a search start). -/
def logBracket (a : ℚ) : ℚ := (Nat.log2 (a.num.natAbs + a.den) + 2 : ℕ)

/-- **I4.** A certified lower bound for `log a`: bisect for the largest `l` (to `prec` steps) with
`expPt l`'s upper bound `≤ a`; `none` if even the bracket's low end fails. -/
def logLoPt (a : ℚ) (prec : ℕ) : Option ℚ :=
  let B := logBracket a
  if (expPt (-B) prec).2 ≤ a then
    some ((List.range (prec + 4)).foldl (fun (lu : ℚ × ℚ) _ =>
      let m := (dDown ((lu.1 + lu.2) / 2) (prec + 4)).toRat
      if (expPt m prec).2 ≤ a then (m, lu.2) else (lu.1, m)) (-B, B)).1
  else none

/-- **I4.** A certified upper bound for `log a`: the smallest `u` (to `prec` steps) with `expPt u`'s
lower bound `≥ a`; `none` if even the bracket's high end fails. -/
def logHiPt (a : ℚ) (prec : ℕ) : Option ℚ :=
  let B := logBracket a
  if a ≤ (expPt B prec).1 then
    some ((List.range (prec + 4)).foldl (fun (lu : ℚ × ℚ) _ =>
      let m := (dUp ((lu.1 + lu.2) / 2) (prec + 4)).toRat
      if a ≤ (expPt m prec).1 then (lu.1, m) else (m, lu.2)) (-B, B)).2
  else none

/-- **I4.** `log` on an interval with a positive finite lower end; otherwise unbounded. -/
def logI (prec : ℕ) (I : DI) : DI :=
  match lo? I with
  | some a =>
    if 0 < a then
      Interval.Icc
        (match logLoPt a.toRat prec with
          | some l => (dDown l prec : WithBot Dyadic)
          | none => ⊥)
        (match hi? I with
          | some b => match logHiPt b.toRat prec with
            | some u => (dUp u prec : WithTop Dyadic)
            | none => ⊤
          | none => ⊤)
    else Interval.univ Dyadic
  | none => Interval.univ Dyadic

/-- **I5.** `√` on an interval with a nonnegative finite lower end: endpoints found by bisection and
**verified** by exact dyadic squaring (`l² ≤ a`; `0 ≤ u` and `b ≤ u²`, the first an explicit check,
review L-1). Not reachable from `Expr` (which has no
`√` leaf: the parser writes `exp(½·log a)`); for the follow-ups. -/
def sqrtI (prec : ℕ) (I : DI) : DI :=
  let bis (a : Dyadic) (up : Bool) : Dyadic :=
    let B : Dyadic := (Nat.log2 (a.toRat.num.natAbs + 1) + 2 : ℕ)
    let B : Dyadic := 2 ^ (B.toRat.num.natAbs / 2 + 1)
    let r := (List.range (prec + 4)).foldl (fun (lu : Dyadic × Dyadic) _ =>
      let m := dDown ((lu.1 + lu.2).toRat / 2) (prec + 4)
      if m * m ≤ a then (m, lu.2) else (lu.1, m)) (0, B)
    if up then r.2 else r.1
  match lo? I with
  | some a =>
    if 0 ≤ a then
      let l := bis a false
      Interval.Icc (if l * l ≤ a then (l : WithBot Dyadic) else ((0 : Dyadic) : WithBot Dyadic))
        (match hi? I with
          | some b =>
            let u := bis b true
            if 0 ≤ u ∧ b ≤ u * u then (u : WithTop Dyadic) else ⊤
          | none => ⊤)
    else Interval.univ Dyadic
  | none => Interval.univ Dyadic

/-- **I6.** `π` from Mathlib's 20-digit bounds (`Real.pi_gt_d20`, `Real.pi_lt_d20`), rounded
outward; precision is capped there (about 66 bits). -/
def piI (prec : ℕ) : DI :=
  Interval.Icc (dDown 3.14159265358979323846 prec) (dUp 3.14159265358979323847 prec)


/-! ## Membership and rounding -/

theorem toReal_eq (a : Dyadic) : a.toReal = (a.toRat : ℝ) := rfl

/-- Membership: every finite endpoint bounds `x`. -/
theorem mem_iff {x : ℝ} {I : DI} :
    Mem x I ↔ (∀ a : Dyadic, I.lb = ↑a → (a.toRat : ℝ) ≤ x) ∧
      (∀ b : Dyadic, I.ub = ↑b → x ≤ (b.toRat : ℝ)) :=
  Interval.mem_map_iff Dyadic.toReal

theorem mem_univ (x : ℝ) : Mem x (Interval.univ Dyadic) := Interval.mem_map_univ _ x

/-- Membership in an interval built from its two ends. -/
theorem mem_Icc {x : ℝ} {l : WithBot Dyadic} {u : WithTop Dyadic}
    (hl : ∀ a : Dyadic, l = ↑a → (a.toRat : ℝ) ≤ x)
    (hu : ∀ b : Dyadic, u = ↑b → x ≤ (b.toRat : ℝ)) : Mem x (Interval.Icc l u) :=
  mem_iff.mpr ⟨hl, hu⟩

theorem lo_le {x : ℝ} {I : DI} (hx : Mem x I) {a : Dyadic} (ha : lo? I = some a) :
    (a.toRat : ℝ) ≤ x := (mem_iff.mp hx).1 a ha

theorem le_hi {x : ℝ} {I : DI} (hx : Mem x I) {b : Dyadic} (hb : hi? I = some b) :
    x ≤ (b.toRat : ℝ) := (mem_iff.mp hx).2 b hb

theorem dDown_le (q : ℚ) (prec : ℕ) : (dDown q prec).toRat ≤ q := Rat.toRat_toDyadic_le

theorem le_dUp (q : ℚ) (prec : ℕ) : q ≤ (dUp q prec).toRat := by
  unfold dUp
  dsimp only
  split_ifs with h
  · exact h.ge
  · rw [← Dyadic.ofIntWithPrec_one]; exact Rat.lt_toRat_toDyadic_add.le

theorem dDown_le_real {q : ℚ} {x : ℝ} (prec : ℕ) (h : (q : ℝ) ≤ x) :
    ((dDown q prec).toRat : ℝ) ≤ x := (Rat.cast_le.mpr (dDown_le q prec)).trans h

theorem le_dUp_real {q : ℚ} {x : ℝ} (prec : ℕ) (h : x ≤ (q : ℝ)) :
    x ≤ ((dUp q prec).toRat : ℝ) := h.trans (Rat.cast_le.mpr (le_dUp q prec))

theorem dyadic_pos_real {a : Dyadic} (h : 0 < a) : (0 : ℝ) < (a.toRat : ℝ) := by
  have : (0 : Dyadic).toRat < a.toRat := Dyadic.toRat_lt_toRat_iff.mpr h
  rw [Dyadic.toRat_zero] at this; exact_mod_cast this

theorem dyadic_neg_real {a : Dyadic} (h : a < 0) : (a.toRat : ℝ) < 0 := by
  have : a.toRat < (0 : Dyadic).toRat := Dyadic.toRat_lt_toRat_iff.mpr h
  rw [Dyadic.toRat_zero] at this; exact_mod_cast this

/-! ## I-a, I-b, I-f -/

/-- **I-a.** Proved: Mathlib's `ratCast_mem` (review L-3). -/
theorem ratI_mem (q : ℚ) (prec : ℕ) : Mem q (ratI q prec) := by
  unfold Mem ratI; exact Inclusion.IntervalDyadicReal.ratCast_mem q prec

/-- **I-b.** -/
theorem invI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) : Mem x⁻¹ (invI prec I) := by
  unfold invI
  rcases ha : lo? I with _ | a
  · exact mem_univ _
  rcases hb : hi? I with _ | b
  · exact mem_univ _
  dsimp only
  have hax := lo_le hx ha
  have hxb := le_hi hx hb
  split_ifs with hs
  · have key : ((1 / b.toRat : ℚ) : ℝ) ≤ x⁻¹ ∧ x⁻¹ ≤ ((1 / a.toRat : ℚ) : ℝ) := by
      push_cast
      rcases hs with h0 | h0
      · have ha0 := dyadic_pos_real h0
        have hx0 : 0 < x := ha0.trans_le hax
        exact ⟨by rw [one_div]; exact inv_anti₀ hx0 hxb,
          by rw [one_div]; exact inv_anti₀ ha0 hax⟩
      · have hb0 := dyadic_neg_real h0
        have hx0 : x < 0 := hxb.trans_lt hb0
        exact ⟨by rw [one_div]; exact (inv_le_inv_of_neg hb0 hx0).mpr hxb,
          by rw [one_div]; exact (inv_le_inv_of_neg hx0 (hax.trans_lt hx0)).mpr hax⟩
    exact mem_Icc (fun c hc => by
        cases hc; exact dDown_le_real prec key.1)
      (fun c hc => by cases hc; exact le_dUp_real prec key.2)
  · exact mem_univ _

/-- **I-f.** -/
theorem piI_mem (prec : ℕ) : Mem Real.pi (piI prec) := by
  unfold piI
  refine mem_Icc (fun c hc => ?_) (fun c hc => ?_) <;> cases hc
  · exact dDown_le_real prec (by have := Real.pi_gt_d20; push_cast; linarith)
  · exact le_dUp_real prec (by have := Real.pi_lt_d20; push_cast; linarith)

/-! ## I-c: `exp` -/

/-- An invariant preserved by every step is preserved by a fold. -/
theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (hf : ∀ a b, P a → P (f a b)) :
    ∀ (l : List β) (a : α), P a → P (l.foldl f a)
  | [], _, h => h
  | b :: l, a, h => foldl_inv P f hf l (f a b) (hf a b h)

theorem taylor_fst_cast (z : ℚ) (n : ℕ) :
    ((taylor z n).1 : ℝ) = ∑ m ∈ Finset.range n, (z : ℝ) ^ m / (m.factorial : ℝ) := by
  unfold taylor
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [ih]; simp

theorem taylor_snd_cast (z : ℚ) (n : ℕ) :
    ((taylor z n).2 : ℝ) = |(z : ℝ)| ^ n * (n.succ / (n.factorial * n)) := by
  unfold taylor; push_cast; ring

theorem abs_le_two_pow_halvings (y : ℚ) : |y| ≤ 2 ^ halvings y := by
  have h1 : |y| ≤ (⌈|y|⌉ : ℚ) := Int.le_ceil _
  have h0 : 0 ≤ ⌈|y|⌉ := Int.ceil_nonneg (abs_nonneg y)
  have h2 : (⌈|y|⌉ : ℚ) = ((⌈|y|⌉.natAbs : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg h0]
  have h3 : ⌈|y|⌉.natAbs < 2 ^ (Nat.log2 ⌈|y|⌉.natAbs + 1) := Nat.lt_log2_self
  have h4 : 2 ^ (Nat.log2 ⌈|y|⌉.natAbs + 1) ≤ 2 ^ halvings y :=
    Nat.pow_le_pow_right (by norm_num) (by unfold halvings; omega)
  have h5 : ((⌈|y|⌉.natAbs : ℕ) : ℚ) ≤ ((2 ^ halvings y : ℕ) : ℚ) := by
    exact_mod_cast (h3.trans_le h4).le
  push_cast at h5
  linarith

/-- One outward-rounded squaring (the step of `expPt`). -/
def sqStep (prec : ℕ) (lh : ℚ × ℚ) : ℚ × ℚ :=
  (if 0 < lh.1 then (dDown (lh.1 * lh.1) (prec + 8)).toRat else 0,
    (dUp (lh.2 * lh.2) (prec + 8)).toRat)

theorem expPt_eq (y : ℚ) (prec : ℕ) :
    expPt y prec = (List.range (halvings y)).foldl (fun lh _ => sqStep prec lh)
      ((dDown ((taylor (y / 2 ^ halvings y) (prec / 2 + 8)).1 -
          (taylor (y / 2 ^ halvings y) (prec / 2 + 8)).2) (prec + 8)).toRat,
        (dUp ((taylor (y / 2 ^ halvings y) (prec / 2 + 8)).1 +
          (taylor (y / 2 ^ halvings y) (prec / 2 + 8)).2) (prec + 8)).toRat) := rfl

theorem sqStep_spec (prec : ℕ) {lh : ℚ × ℚ} {w : ℝ} (h1 : (lh.1 : ℝ) ≤ Real.exp w)
    (h2 : Real.exp w ≤ lh.2) :
    ((sqStep prec lh).1 : ℝ) ≤ Real.exp (2 * w) ∧ Real.exp (2 * w) ≤ (sqStep prec lh).2 := by
  have he : Real.exp (2 * w) = Real.exp w * Real.exp w := by rw [two_mul, Real.exp_add]
  have hp := Real.exp_pos w
  rw [he]
  unfold sqStep
  constructor
  · dsimp only
    split_ifs with h0
    · have h0' : (0 : ℝ) < lh.1 := by exact_mod_cast h0
      exact dDown_le_real _ (by push_cast; exact mul_le_mul h1 h1 h0'.le hp.le)
    · push_cast; positivity
  · exact le_dUp_real _ (by push_cast; exact mul_le_mul h2 h2 hp.le (hp.le.trans h2))

theorem fold_sqStep (prec : ℕ) : ∀ (l : List ℕ) (lh : ℚ × ℚ) (w : ℝ),
    (lh.1 : ℝ) ≤ Real.exp w → Real.exp w ≤ lh.2 →
    ((l.foldl (fun lh _ => sqStep prec lh) lh).1 : ℝ) ≤ Real.exp (w * 2 ^ l.length) ∧
      Real.exp (w * 2 ^ l.length) ≤ (l.foldl (fun lh _ => sqStep prec lh) lh).2
  | [], lh, w, h1, h2 => by simpa using ⟨h1, h2⟩
  | _ :: l, lh, w, h1, h2 => by
    have hs := sqStep_spec prec h1 h2
    have := fold_sqStep prec l (sqStep prec lh) (2 * w) hs.1 hs.2
    have e : w * 2 ^ (l.length + 1) = 2 * w * 2 ^ l.length := by ring
    simpa only [List.foldl_cons, List.length_cons, e] using this

/-- `expPt` brackets `exp` at a rational point. Its proof uses the Taylor remainder `r`
(`Real.exp_bound`) on both sides: this is the debt of ADR 0026's required mutant M25. -/
theorem expPt_spec (y : ℚ) (prec : ℕ) :
    ((expPt y prec).1 : ℝ) ≤ Real.exp y ∧ Real.exp y ≤ (expPt y prec).2 := by
  rw [expPt_eq]
  set k := halvings y
  set z : ℚ := y / 2 ^ k with hzdef
  set n := prec / 2 + 8
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hz : |(z : ℝ)| ≤ 1 := by
    have h := abs_le_two_pow_halvings y
    have h' : |(y : ℝ)| ≤ 2 ^ k := by exact_mod_cast h
    rw [hzdef]; push_cast
    rw [abs_div, abs_of_pos hk, div_le_one hk]; exact h'
  have hb := Real.exp_bound hz (show 0 < n by omega)
  rw [abs_le] at hb
  have h1 : (((dDown ((taylor z n).1 - (taylor z n).2) (prec + 8)).toRat : ℚ) : ℝ) ≤
      Real.exp z :=
    dDown_le_real _ (by push_cast; rw [taylor_fst_cast, taylor_snd_cast]; linarith)
  have h2 : Real.exp z ≤
      (((dUp ((taylor z n).1 + (taylor z n).2) (prec + 8)).toRat : ℚ) : ℝ) :=
    le_dUp_real _ (by push_cast; rw [taylor_fst_cast, taylor_snd_cast]; linarith)
  have h := fold_sqStep prec (List.range k) (_, _) (z : ℝ) h1 h2
  have hy : (z : ℝ) * 2 ^ (List.range k).length = y := by
    rw [List.length_range, hzdef]; push_cast; field_simp
  rw [hy] at h
  exact h

/-- **I-c.** -/
theorem expI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :
    Mem (Real.exp x) (expI prec I) := by
  unfold expI
  refine mem_Icc (fun c hc => ?_) (fun c hc => ?_)
  · split at hc
    · rename_i a ha
      cases hc
      exact dDown_le_real prec ((expPt_spec _ prec).1.trans
        (Real.exp_le_exp.mpr (by exact_mod_cast lo_le hx ha)))
    · cases hc; simpa using (Real.exp_pos x).le
  · split at hc
    · rename_i b hb
      cases hc
      exact le_dUp_real prec ((Real.exp_le_exp.mpr (by exact_mod_cast le_hi hx hb)).trans
        (expPt_spec _ prec).2)
    · simp at hc

/-! ## I-d: `log`, verified by `exp` -/

/-- A kept lower candidate `l` has `exp l ≤ a`, certified by `expPt`'s upper bound. -/
theorem logLoPt_spec {a l : ℚ} {prec : ℕ} (h : logLoPt a prec = some l) :
    Real.exp l ≤ a := by
  unfold logLoPt at h
  dsimp only at h
  split_ifs at h with h0
  cases h
  have inv := foldl_inv (fun lu : ℚ × ℚ => (expPt lu.1 prec).2 ≤ a)
    (fun (lu : ℚ × ℚ) _ =>
      let m := (dDown ((lu.1 + lu.2) / 2) (prec + 4)).toRat
      if (expPt m prec).2 ≤ a then (m, lu.2) else (lu.1, m))
    (fun lu _ hlu => by dsimp only; split_ifs with hm <;> assumption)
    (List.range (prec + 4)) (-logBracket a, logBracket a) h0
  exact (expPt_spec _ prec).2.trans (by exact_mod_cast inv)

/-- A kept upper candidate `u` has `a ≤ exp u`, certified by `expPt`'s lower bound. -/
theorem logHiPt_spec {a u : ℚ} {prec : ℕ} (h : logHiPt a prec = some u) :
    (a : ℝ) ≤ Real.exp u := by
  unfold logHiPt at h
  dsimp only at h
  split_ifs at h with h0
  cases h
  have inv := foldl_inv (fun lu : ℚ × ℚ => a ≤ (expPt lu.2 prec).1)
    (fun (lu : ℚ × ℚ) _ =>
      let m := (dUp ((lu.1 + lu.2) / 2) (prec + 4)).toRat
      if a ≤ (expPt m prec).1 then (lu.1, m) else (m, lu.2))
    (fun lu _ hlu => by dsimp only; split_ifs with hm <;> assumption)
    (List.range (prec + 4)) (-logBracket a, logBracket a) h0
  exact (by exact_mod_cast inv : (a : ℝ) ≤ (expPt _ prec).1).trans (expPt_spec _ prec).1

/-- **I-d.** -/
theorem logI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :
    Mem (Real.log x) (logI prec I) := by
  unfold logI
  split
  · rename_i a ha
    split_ifs with h0
    · have hax := lo_le hx ha
      have hx0 : 0 < x := (dyadic_pos_real h0).trans_le hax
      refine mem_Icc (fun c hc => ?_) (fun c hc => ?_)
      · split at hc
        · rename_i l hl
          cases hc
          refine dDown_le_real prec ?_
          rw [Real.le_log_iff_exp_le hx0]
          exact (logLoPt_spec hl).trans (by exact_mod_cast hax)
        · simp at hc
      · split at hc
        · rename_i b hb
          split at hc
          · rename_i u hu
            cases hc
            have hxb := le_hi hx hb
            refine le_dUp_real prec ?_
            refine (Real.log_le_log hx0 hxb).trans ?_
            rw [Real.log_le_iff_le_exp (hx0.trans_le hxb)]
            exact_mod_cast logHiPt_spec hu
          · simp at hc
        · simp at hc
    · exact mem_univ _
  · exact mem_univ _

/-! ## I-e: `√`, verified by exact squaring -/

theorem dyadic_le_real {a b : Dyadic} (h : a ≤ b) : (a.toRat : ℝ) ≤ (b.toRat : ℝ) :=
  Dyadic.toRealOrderEmbedding.le_iff_le.mpr h

theorem sqrt_lo_ok {x : ℝ} {a l : Dyadic} (hax : (a.toRat : ℝ) ≤ x) (c : Dyadic)
    (hc : (if l * l ≤ a then (l : WithBot Dyadic) else ((0 : Dyadic) : WithBot Dyadic)) = ↑c) :
    (c.toRat : ℝ) ≤ Real.sqrt x := by
  split_ifs at hc with hl
  · cases hc
    have hsq := dyadic_le_real hl
    rw [Dyadic.toRat_mul] at hsq; push_cast at hsq
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  · cases hc; simp

theorem sqrt_hi_ok {x : ℝ} {b u : Dyadic} (hxb : x ≤ (b.toRat : ℝ)) (c : Dyadic)
    (hc : (if 0 ≤ u ∧ b ≤ u * u then (u : WithTop Dyadic) else ⊤) = ↑c) :
    Real.sqrt x ≤ (c.toRat : ℝ) := by
  split_ifs at hc with hu
  · cases hc
    have hu0 := dyadic_le_real hu.1
    have hbu := dyadic_le_real hu.2
    rw [Dyadic.toRat_zero] at hu0
    rw [Dyadic.toRat_mul] at hbu
    push_cast at hu0 hbu
    calc Real.sqrt x ≤ Real.sqrt ((u.toRat : ℝ) * u.toRat) := Real.sqrt_le_sqrt (hxb.trans hbu)
      _ = _ := Real.sqrt_mul_self hu0
  · simp at hc

/-- **I-e.** -/
theorem sqrtI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :
    Mem (Real.sqrt x) (sqrtI prec I) := by
  unfold sqrtI
  dsimp only
  split
  · rename_i a ha
    by_cases h0 : 0 ≤ a
    · simp only [h0, ↓reduceIte]
      refine mem_Icc (fun c hc => sqrt_lo_ok (lo_le hx ha) c hc) (fun c hc => ?_)
      split at hc
      · rename_i b hb; exact sqrt_hi_ok (le_hi hx hb) c hc
      · simp at hc
    · simp only [h0, ↓reduceIte]; exact mem_univ _
  · exact mem_univ _
