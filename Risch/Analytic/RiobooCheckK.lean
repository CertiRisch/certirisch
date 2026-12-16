import Risch.Analytic.RiobooHalfQ

/-!
# ADR 0069 stage R2-K: Rioboo certificates with roots in `ℚ(√d, i)` (signed off 2026-12-16, §23.3, §23.7)

A parallel checker (decision K1 (a): R2-Q unchanged). Roots are four rationals `((x₀, x₁), (y₀, y₁))`, read as
`(x₀ + x₁√d) + (y₀ + y₁√d)·i` (decision K2: the field `ℚ(√d, i)`); `d` must be positive and **not a rational square**
(`nonSq`, so the reading is injective). `S(α, x) = A + i·B` with `A, B ∈ ℚ(√d)[x]`, and R2-Q's chain checker takes
`(A, B)` unchanged. Nonvanishing is checked through norms over `ℚ(√d)` (sufficient, not necessary). The domain layer
is R2-Q's (interval, whole line) and R2-H's (half line).
-/

namespace Risch.Analytic.A6r

open Risch Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Filter Topology
  Polynomial

/-! ## Part 1: the field `ℚ(√d)[i]` -/

/-- An element of `ℚ(√d)[i]`: `((x₀, x₁), (y₀, y₁)) ↦ (x₀ + x₁√d) + (y₀ + y₁√d)·i`. -/
abbrev KE := (ℚ × ℚ) × (ℚ × ℚ)

/-- The product in `ℚ(√d)`: `(a + b√d)(c + e√d)`. -/
def smul (d : ℚ) (u v : ℚ × ℚ) : ℚ × ℚ := (u.1 * v.1 + d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)

/-- The product in `ℚ(√d)[i]`. -/
def kmul (d : ℚ) (u v : KE) : KE := (smul d u.1 v.1 - smul d u.2 v.2, smul d u.1 v.2 + smul d u.2 v.1)

def kpow (d : ℚ) (u : KE) : ℕ → KE
  | 0 => ((1, 0), (0, 0))
  | k + 1 => kmul d (kpow d u k) u

/-- `R(α)`, exactly. -/
def kEval (d : ℚ) (R : Poly ℚ) (u : KE) : KE :=
  ((List.range (R.natDegree + 1)).map fun k => (R.coeff k • (kpow d u k).1, R.coeff k • (kpow d u k).2)).sum

/-- **D-NS (checker).** `d > 0` and `d` is not the square of a rational. -/
def nonSq (d : ℚ) : Bool := decide (0 < d) && !decide (Rat.sqrt d * Rat.sqrt d = d)

/-- An element of `ℚ(√d)` in `ℝ`. -/
noncomputable def toS (d : ℚ) (u : ℚ × ℚ) : ℝ := u.1 + u.2 * Real.sqrt d

/-- **D-KC.** The complex number of an element. -/
noncomputable def toCK (d : ℚ) (u : KE) : ℂ := (toS d u.1 : ℂ) + (toS d u.2 : ℂ) * Complex.I

theorem toS_add (d : ℚ) (u v : ℚ × ℚ) : toS d (u + v) = toS d u + toS d v := by
  simp only [toS, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem toS_sub (d : ℚ) (u v : ℚ × ℚ) : toS d (u - v) = toS d u - toS d v := by
  simp only [toS, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem toS_smul {d : ℚ} (hd : 0 ≤ d) (u v : ℚ × ℚ) : toS d (smul d u v) = toS d u * toS d v := by
  have hs : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (by exact_mod_cast hd)
  simp only [toS, smul]; push_cast
  linear_combination (-((u.2 : ℝ) * v.2)) * hs

theorem toCK_kmul {d : ℚ} (hd : 0 ≤ d) (u v : KE) : toCK d (kmul d u v) = toCK d u * toCK d v := by
  simp only [toCK, kmul, toS_sub, toS_add, toS_smul hd]; push_cast
  linear_combination (-((toS d u.2 : ℂ) * toS d v.2)) * Complex.I_sq

theorem toCK_kpow {d : ℚ} (hd : 0 ≤ d) (u : KE) (k : ℕ) : toCK d (kpow d u k) = toCK d u ^ k := by
  induction k with
  | zero => simp [kpow, toCK, toS]
  | succ k ih => rw [kpow, toCK_kmul hd, ih, pow_succ]

theorem toCK_sum (d : ℚ) (l : List KE) : toCK d l.sum = (l.map (toCK d)).sum := by
  induction l with
  | nil => simp [toCK, toS]
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [toCK, Prod.fst_add, Prod.snd_add, toS_add]; push_cast; ring

theorem toCK_kEval {d : ℚ} (hd : 0 ≤ d) (R : Poly ℚ) (u : KE) :
    toCK d (kEval d R u) = ((CompPoly.CPolynomial.toPoly R).map (algebraMap ℚ ℂ)).eval (toCK d u) := by
  rw [kEval, toCK_sum, Polynomial.eval_eq_sum_range' (n := R.natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [CompPoly.CPolynomial.natDegree_toPoly]; omega)),
    List.map_map, list_range_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, Polynomial.coeff_map]
  rw [← toCK_kpow hd, CompPoly.CPolynomial.coeff_toPoly]
  simp only [toCK, toS, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, eq_ratCast]
  push_cast; ring

/-- A non-square `d` has an irrational square root. -/
theorem nonSq_irrational {d : ℚ} (h : nonSq d = true) (q : ℚ) : (q : ℝ) ≠ Real.sqrt d := by
  simp only [nonSq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at h
  obtain ⟨hd, hns⟩ := h
  intro hq
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have hsq : q * q = d := by
    have : ((q * q : ℚ) : ℝ) = (d : ℝ) := by
      push_cast; rw [hq, Real.mul_self_sqrt (by exact_mod_cast hd.le)]
    exact_mod_cast this
  apply hns
  rw [← hsq, Rat.sqrt_eq, abs_mul_abs_self]

theorem toS_injective {d : ℚ} (h : nonSq d = true) : Function.Injective (toS d) := by
  intro u v huv
  simp only [toS] at huv
  by_cases h2 : u.2 = v.2
  · have h1 : (u.1 : ℝ) = v.1 := by rw [h2] at huv; linarith
    exact Prod.ext (by exact_mod_cast h1) h2
  · exfalso
    have hne : ((u.2 : ℝ) - v.2) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h2)
    apply nonSq_irrational h ((v.1 - u.1) / (u.2 - v.2))
    push_cast
    field_simp
    linarith

theorem toCK_injective {d : ℚ} (h : nonSq d = true) : Function.Injective (toCK d) := by
  intro u v huv
  have h1 := congrArg Complex.re huv
  have h2 := congrArg Complex.im huv
  simp [toCK] at h1 h2
  exact Prod.ext (toS_injective h h1) (toS_injective h h2)

theorem nonSq_pos {d : ℚ} (h : nonSq d = true) : 0 < d := by
  simp only [nonSq, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-! ## Part 2: roots, the split `S(α) = A + i·B`, witnesses -/

/-- **D-RTK (checker).** `d` positive and not a square; the listed elements are distinct roots of `R`, as many as
`deg R`. -/
def checkRootsK (d : ℚ) (R : Poly ℚ) (rts : List KE) : Bool :=
  nonSq d && decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => kEval d R u == ((0, 0), (0, 0))

/-- **R2K-R (soundness of the root checker).** The listed elements are exactly `R`'s complex roots. -/
theorem checkRootsK_sound {n : ℕ} (rs : RootSumX n) {d : ℚ} {rts : List KE}
    (h : checkRootsK d rs.R rts = true) : nonSq d = true ∧ rootsC rs = (rts.map (toCK d)).toFinset := by
  classical
  simp only [checkRootsK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hns, hnd⟩, hlen⟩, hroot⟩ := h
  refine ⟨hns, ?_⟩
  have hd := nonSq_pos hns
  set P := (CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ) with hP
  have hdeg : P.natDegree ≤ rs.R.natDegree := by
    rw [hP]; exact (Polynomial.natDegree_map_le).trans (by rw [CompPoly.CPolynomial.natDegree_toPoly])
  have hcard : (rootsC rs).card ≤ rs.R.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
  have hnd' : (rts.map (toCK d)).Nodup := (List.nodup_map_iff (toCK_injective hns)).2 hnd
  have hP0 : rts ≠ [] → P ≠ 0 := by
    intro hne h0
    have hR : CompPoly.CPolynomial.toPoly rs.R = 0 :=
      Polynomial.map_injective _ (algebraMap ℚ ℂ).injective (by rw [← hP, h0, Polynomial.map_zero])
    have : rs.R.natDegree = 0 := by rw [CompPoly.CPolynomial.natDegree_toPoly, hR, Polynomial.natDegree_zero]
    rw [this] at hlen
    exact hne (List.length_eq_zero_iff.1 hlen)
  by_cases hne : rts = []
  · subst hne
    simp only [List.length_nil] at hlen
    rw [← hlen] at hcard
    simpa using Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
  have hP0' := hP0 hne
  have hsub : (rts.map (toCK d)).toFinset ⊆ rootsC rs := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    simp only [rootsC, Multiset.mem_toFinset]
    refine (Polynomial.mem_roots').2 ⟨hP0', ?_⟩
    rw [Polynomial.IsRoot, ← hP, ← toCK_kEval hd.le, hroot u hu]
    simp [toCK, toS]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [List.toFinset_card_of_nodup hnd', List.length_map, hlen]
  exact hcard

/-- `Σₖ Re(αᵏ)·qₖ` and `Σₖ Im(αᵏ)·qₖ`, each over `ℚ(√d)` (a `QPoly`). -/
def partAK (d : ℚ) (qs : List (Poly ℚ)) (r : KE) : QPoly :=
  ((List.range qs.length).map fun k =>
    (CompPoly.CPolynomial.C (kpow d r k).1.1 * qs.getD k 0, CompPoly.CPolynomial.C (kpow d r k).1.2 * qs.getD k 0)).sum

def partBK (d : ℚ) (qs : List (Poly ℚ)) (r : KE) : QPoly :=
  ((List.range qs.length).map fun k =>
    (CompPoly.CPolynomial.C (kpow d r k).2.1 * qs.getD k 0, CompPoly.CPolynomial.C (kpow d r k).2.2 * qs.getD k 0)).sum

/-- **D-RWK (certificate language).** A root sum's witnesses: `S`'s coefficients, roots in `ℚ(√d, i)`, one chain per
root (over `ℚ(√d)[x]`, R2-Q's `ChainWQ`). -/
structure RootWK where
  qs : List (Poly ℚ)
  roots : List KE
  chains : List ChainWQ

/-- A root sum's witnesses checked against the run's root sum, at the generator `θ`. -/
def checkRootWK {n : ℕ} (d : ℚ) (θ : Lvl n) (rs : RootSumX n) (w : RootWK) : Bool :=
  w.qs.length == rs.S.natDegree + 1 &&
    (List.range w.qs.length).all (fun k => decide (rs.S.coeff k = polyIn θ (w.qs.getD k 0))) &&
    checkRootsK d rs.R w.roots && w.chains.length == w.roots.length &&
    (w.roots.zip w.chains).all fun rc => rc.1.2 == (0, 0) ||
      (checkChainQ d (partAK d w.qs rc.1) (partBK d w.qs rc.1) rc.2).isSome

/-- **D-NZK (checker).** The polynomials that must not vanish: `v`'s denominator, each log argument's numerator and
denominator, and for each root the norm of `A` (real root) or of `A² + B²` (non-real). -/
def nonzeroPolysK (d : ℚ) (v : Poly ℚ × Poly ℚ) (logs : List (Poly ℚ × Poly ℚ)) (rootW : List RootWK) :
    List (Poly ℚ) :=
  [v.2] ++ logs.flatMap (fun w => [w.1, w.2]) ++
    rootW.flatMap fun w => w.roots.map fun r =>
      if r.2 = (0, 0) then qnorm d (partAK d w.qs r)
      else qnorm d (qmul d (partAK d w.qs r) (partAK d w.qs r) + qmul d (partBK d w.qs r) (partBK d w.qs r))

theorem eval_lsum (t : ℝ) (l : List ℝ[X]) : l.sum.eval t = (l.map (Polynomial.eval t)).sum := by
  simpa using map_list_sum (Polynomial.evalRingHom t) l

theorem toRd_sumQ (d : ℚ) (l : List QPoly) : toRd d l.sum = (l.map (toRd d)).sum := by
  induction l with
  | nil => simp [toRd]
  | cons a l ih => rw [List.sum_cons, toRd_add, ih, List.map_cons, List.sum_cons]

/-- **The expansion over `ℚ(√d, i)`.** `Σₖ qₖ(t)·αᵏ = A(t) + i·B(t)`. -/
theorem sum_gaussK {d : ℚ} (hd : 0 ≤ d) (qs : List (Poly ℚ)) (r : KE) (t : ℝ) :
    ((List.range qs.length).map fun k => (evalR (qs.getD k 0) t : ℂ) * toCK d r ^ k).sum =
      (((toRd d (partAK d qs r)).eval t : ℝ) : ℂ) + (((toRd d (partBK d qs r)).eval t : ℝ) : ℂ) * Complex.I := by
  rw [partAK, partBK, toRd_sumQ, toRd_sumQ, List.map_map, List.map_map, eval_lsum,
    eval_lsum, List.map_map, List.map_map, list_range_sum, list_range_sum' (R := ℝ),
    list_range_sum' (R := ℝ)]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, toRd, map_mul, toR_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [← toCK_kpow hd]
  simp only [toCK, toS, evalR]
  push_cast; ring

theorem kpow_real (d : ℚ) (a : ℚ × ℚ) (k : ℕ) : (kpow d (a, (0, 0)) k).2 = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [kpow, kmul, smul, ih]

theorem partBK_real (d : ℚ) (qs : List (Poly ℚ)) (a : ℚ × ℚ) (t : ℝ) :
    (toRd d (partBK d qs (a, (0, 0)))).eval t = 0 := by
  rw [partBK, toRd_sumQ, eval_lsum, List.map_map, List.map_map]
  refine List.sum_eq_zero fun x hx => ?_
  simp only [List.mem_map, List.mem_range, Function.comp_apply] at hx
  obtain ⟨k, -, rfl⟩ := hx
  rw [kpow_real]
  simp [toRd, toR_C]

/-- The norm's value is the value times its conjugate's. -/
theorem evalR_qnorm {d : ℚ} (hd : 0 ≤ d) (u : QPoly) (t : ℝ) :
    evalR (qnorm d u) t = (toRd d u).eval t * (evalR u.1 t - Real.sqrt d * evalR u.2 t) := by
  have hs : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (by exact_mod_cast hd)
  simp only [qnorm, evalR, toRd, map_sub, map_mul, toR_C, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C]
  linear_combination ((toR u.2).eval t * (toR u.2).eval t) * hs

theorem eval_toRd_qmul {d : ℚ} (hd : 0 ≤ d) (u v : QPoly) (t : ℝ) :
    (toRd d (qmul d u v)).eval t = (toRd d u).eval t * (toRd d v).eval t := by
  rw [toRd_mul hd, Polynomial.eval_mul]

/-- `S(α) = A + i·B` is nonzero where the certificate's polynomial for `α` is. -/
theorem svalK_ne_zero {d : ℚ} (hd : 0 ≤ d) {qs : List (Poly ℚ)} {r : KE} {x : ℝ}
    (h : evalR (if r.2 = (0, 0) then qnorm d (partAK d qs r)
      else qnorm d (qmul d (partAK d qs r) (partAK d qs r) + qmul d (partBK d qs r) (partBK d qs r))) x ≠ 0) :
    (((toRd d (partAK d qs r)).eval x : ℝ) : ℂ) + (((toRd d (partBK d qs r)).eval x : ℝ) : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  apply h
  split_ifs
  · rw [evalR_qnorm hd, h1, zero_mul]
  · rw [evalR_qnorm hd, toRd_add, Polynomial.eval_add, toRd_mul hd, toRd_mul hd, Polynomial.eval_mul,
      Polynomial.eval_mul, h1, h2]
    ring

theorem mem_nonzeroK_v (d : ℚ) (v : Poly ℚ × Poly ℚ) (logs : List (Poly ℚ × Poly ℚ)) (rootW : List RootWK) :
    v.2 ∈ nonzeroPolysK d v logs rootW := by simp [nonzeroPolysK]

theorem mem_nonzeroK_log {d : ℚ} {v : Poly ℚ × Poly ℚ} {logs : List (Poly ℚ × Poly ℚ)} {rootW : List RootWK}
    {w : Poly ℚ × Poly ℚ} (hw : w ∈ logs) :
    w.1 ∈ nonzeroPolysK d v logs rootW ∧ w.2 ∈ nonzeroPolysK d v logs rootW := by
  constructor <;>
  · simp only [nonzeroPolysK, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨w, hw, by simp⟩)

theorem mem_nonzeroK_root {d : ℚ} {v : Poly ℚ × Poly ℚ} {logs : List (Poly ℚ × Poly ℚ)} {rootW : List RootWK}
    {w : RootWK} (hw : w ∈ rootW) {r : KE} (hr : r ∈ w.roots) :
    (if r.2 = (0, 0) then qnorm d (partAK d w.qs r)
      else qnorm d (qmul d (partAK d w.qs r) (partAK d w.qs r) + qmul d (partBK d w.qs r) (partBK d w.qs r))) ∈
      nonzeroPolysK d v logs rootW := by
  simp only [nonzeroPolysK, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨w, hw, r, hr, rfl⟩

end Risch.Analytic.A6r
