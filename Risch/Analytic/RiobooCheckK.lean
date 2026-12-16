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

/-! ## Part 3: the interval certificate over `ℚ(√d, i)` -/

/-- **D-RCK (certificate language).** R2-Q's interval certificate with roots in `ℚ(√d, i)`. -/
structure RiobooCertK where
  d : ℚ
  gen : Option ℕ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWK
  l : ℚ
  u : ℚ
  pts : List ℚ
  prec : ℕ

/-- Its `v` and log witnesses as an R2-Q certificate (for R2-Q's representatives `vFnQ`, `uFnQ`, which read only
those). -/
abbrev RiobooCertK.vq (cert : RiobooCertK) : RiobooCertQ :=
  ⟨cert.d, cert.gen, cert.v, cert.logs, [], cert.l, cert.u, cert.pts, cert.prec⟩

/-- **D-RKK (checker, trust base).** R2's `checkRioboo` over `ℚ(√d, i)`: the generator names a represented subterm; the
witnesses, read at the generator, equal the run's own elements; the roots and chains check; the subdivision covers
`[l, u]` with `l < a, b < u`; on every piece no listed polynomial vanishes at the generator's real value, and the
conditions of `e` and of the generator's expression hold. -/
def checkRiobooK (e : Expr) {n : ℕ} (vals : List (ℕ × Lvl n)) {T : Tower n} {f : Lvl n}
    (c : TowerIntegralCert T f) (cert : RiobooCertK) (a b : ℚ) : Bool :=
  let θ := genElt vals cert.gen
  let s := genExpr e vals cert.gen
  checkGen e vals cert.gen &&
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
  decide (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) &&
  checkSubdiv cert.pts cert.l cert.u &&
  (pairs cert.pts).all (fun p =>
    let I := Inclusion.Interval.Icc (Risch.Interval.dDown p.1 cert.prec) (Risch.Interval.dUp p.2 cert.prec)
    (nonzeroPolysK cert.d cert.v cert.logs cert.rootW).all (fun q => noRootOn cert.prec q s p.1 p.2) &&
    e.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd) &&
    s.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd))

/-! ### Lemmas for R2K-I -/

/-- The facts an accepted certificate gives, unpacked. -/
theorem checkRiobooK_spec {e : Expr} {n : ℕ} {vals : List (ℕ × Lvl n)} {T : Tower n} {f : Lvl n}
    {c : TowerIntegralCert T f} {cert : RiobooCertK} {a b : ℚ} (hk : checkRiobooK e vals c cert a b = true) :
    checkGen e vals cert.gen = true ∧
    c.v = polyIn (genElt vals cert.gen) cert.v.1 / polyIn (genElt vals cert.gen) cert.v.2 ∧
    c.logs.length = cert.logs.length ∧
    (∀ p ∈ c.logs.zip cert.logs,
      p.1.2 = polyIn (genElt vals cert.gen) p.2.1 / polyIn (genElt vals cert.gen) p.2.2) ∧
    c.roots.length = cert.rootW.length ∧
    (∀ p ∈ c.roots.zip cert.rootW, checkRootWK cert.d (genElt vals cert.gen) p.1 p.2 = true) ∧
    (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) ∧
    (∀ t : ℝ, (cert.l : ℝ) ≤ t → t ≤ cert.u →
      (∀ q ∈ nonzeroPolysK cert.d cert.v cert.logs cert.rootW, evalR q (realValAt t (genExpr e vals cert.gen)) ≠ 0) ∧
      (∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ ∀ cd ∈ (genExpr e vals cert.gen).conditions, cd.RealHoldsAt t) := by
  simp only [checkRiobooK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, hv⟩, hll⟩, hlog⟩, hrl⟩, hroot⟩, hab⟩, hsub⟩, hall⟩ := hk
  refine ⟨hg, hv, hll, hlog, hrl, hroot, hab, fun t ht1 ht2 => ?_⟩
  simp only [checkSubdiv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsub
  obtain ⟨⟨hh, hl⟩, hs⟩ := hsub
  have hlu : cert.l < cert.u := hab.1.trans hab.2.1
  obtain ⟨p, hp, hp1, hp2⟩ := pairs_cover cert.pts cert.l cert.u hh hl hs t ht1 ht2 hlu
  obtain ⟨⟨hnz, hcd⟩, hgd⟩ := hall p hp
  exact ⟨fun q hq => noRootOn_sound (hnz q hq) hp1 hp2,
    fun cd hcd' => Risch.Interval.checkRealAt_sound (mem_Icc_du hp1 hp2) (hcd cd hcd'),
    fun cd hcd' => Risch.Interval.checkRealAt_sound (mem_Icc_du hp1 hp2) (hgd cd hcd')⟩


open Classical in
noncomputable def rootWOfK {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertK)
    (rs : RootSumX n) : Option RootWK :=
  ((c.roots.zip cert.rootW).find? (fun p => decide (p.1 = rs))).map (·.2)

noncomputable def sFnK {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertK)
    (g : ℝ → ℝ) (rs : RootSumX n) (α : ℂ) (t : ℝ) : ℂ :=
  match rootWOfK c cert rs with
  | some w => ((List.range w.qs.length).map fun k => (evalR (w.qs.getD k 0) (g t) : ℂ) * α ^ k).sum
  | none => 0

open Classical in
/-- The chain's arctangent arguments for `α` (looked up), as real polynomials (`√d` read in `ℝ`). -/
noncomputable def psOfK {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertK)
    (rs : RootSumX n) (α : ℂ) : List ℝ[X] :=
  match rootWOfK c cert rs with
  | some w =>
    match (w.roots.zip w.chains).find? (fun rc => decide (toCK cert.d rc.1 = α)) with
    | some rc =>
      ((checkChainQ cert.d (partAK cert.d w.qs rc.1) (partBK cert.d w.qs rc.1) rc.2).getD []).map
        (toRd cert.d)
    | none => []
  | none => []

/-- **The data of R2K-I and R2K-L.** The unpacked checks of a certificate over `ℚ(√d, i)`, on an open preconnected
`J` where the listed polynomials do not vanish and the conditions hold, give R-F′'s hypotheses: the run's maps, the
certificate's real representatives of `v`, the log arguments and the root-sum terms, and the checked chains. -/
theorem definiteK_data (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertK)
    (hgen : checkGen e o.vals cert.gen = true)
    (hv : c.v = polyIn (genElt o.vals cert.gen) cert.v.1 / polyIn (genElt o.vals cert.gen) cert.v.2)
    (hll : c.logs.length = cert.logs.length)
    (hlog : ∀ p ∈ c.logs.zip cert.logs,
      p.1.2 = polyIn (genElt o.vals cert.gen) p.2.1 / polyIn (genElt o.vals cert.gen) p.2.2)
    (hrl : c.roots.length = cert.rootW.length)
    (hroot : ∀ p ∈ c.roots.zip cert.rootW, checkRootWK cert.d (genElt o.vals cert.gen) p.1 p.2 = true)
    {J : Set ℝ}
    (hJ : ∀ t ∈ J,
      (∀ q ∈ nonzeroPolysK cert.d cert.v cert.logs cert.rootW, evalR q (realValAt t (genExpr e o.vals cert.gen)) ≠ 0) ∧
      (∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ ∀ cd ∈ (genExpr e o.vals cert.gen).conditions, cd.RealHoldsAt t)
:
    ∃ (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
      (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
      (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
      (A B : RootSumX o.n → ℂ → ℝ[X]),
      RealRep (J \ ∅) (fun s hs => φ s hs.1 c.v) (vFnQ cert.vq (gFn e o.vals cert.gen)) ∧
      (∀ cu ∈ c.logs, RealRep (J \ ∅) (fun s hs => φ s hs.1 cu.2) (uFnQ c cert.vq (gFn e o.vals cert.gen) cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
        RealRep (J \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (sFnK c cert (gFn e o.vals cert.gen) rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J \ ∅, uFnQ c cert.vq (gFn e o.vals cert.gen) cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ ∅, sFnK c cert (gFn e o.vals cert.gen) rs α s ≠ 0) ∧
      ContinuousOn (gFn e o.vals cert.gen) J ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → RiobooChain (A rs α) (B rs α) (psOfK c cert rs α) ∧
        ∀ s ∈ J \ ∅, sFnK c cert (gFn e o.vals cert.gen) rs α s =
          (((A rs α).eval (gFn e o.vals cert.gen s) : ℝ) : ℂ) +
            (((B rs α).eval (gFn e o.vals cert.gen s) : ℝ) : ℂ) * Complex.I) := by
  classical
  set g := gFn e o.vals cert.gen with hgdef
  set θ := genElt o.vals cert.gen with hθdef
  set d := cert.d with hddef
  have hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => (hJ s hs).2.1
  have hcondg : ∀ s ∈ J, ∀ cd ∈ (genExpr e o.vals cert.gen).conditions, cd.RealHoldsAt s :=
    fun s hs => (hJ s hs).2.2
  have hnz : ∀ s ∈ J, ∀ q ∈ nonzeroPolysK d cert.v cert.logs cert.rootW, evalR q (g s) ≠ 0 :=
    fun s hs => (hJ s hs).1
  choose φ hφ using fun s (hs : s ∈ J) => (integral_germ_real e rc o h c hc hr s (hcond s hs)).2.1
  have hGex : ∀ s (hs : s ∈ J), ∃ G : ℂ → ℂ, ∃ hG : AnalyticAt ℂ G s,
      φ s hs θ = mk (s : ℂ) G hG.meromorphicAt ∧ ∀ᶠ t : ℝ in 𝓝 s, G t = (g t : ℂ) := fun s hs =>
    gen_germ hgen (hcond s hs) (hcondg s hs) (φ s hs) (hφ s hs).1
  choose G hG hθ hGg using hGex
  have hGs : ∀ s (hs : s ∈ J), G s hs s = (g s : ℂ) := fun s hs => (hGg s hs).self_of_nhds
  have hgc : ContinuousOn g J := fun s hs => by
    have hc : ContinuousAt (fun t : ℝ => (G s hs t).re) s :=
      Complex.continuous_re.continuousAt.comp ((hG s hs).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hGg s hs] with t ht
    rw [ht]; simp
  have hW : ∀ rs ∈ c.roots, ∃ w, rootWOfK c cert rs = some w ∧ w ∈ cert.rootW ∧ checkRootWK d θ rs w = true := by
    intro rs hrs
    obtain ⟨p, hfind, hp, hp1⟩ := find_zip c.roots cert.rootW hrl (fun r => r = rs) hrs rfl
    refine ⟨p.2, by simp [rootWOfK, hfind], (List.of_mem_zip hp).2, ?_⟩
    have := hroot p hp
    rwa [hp1] at this
  have hRW : ∀ {rs : RootSumX o.n} {w : RootWK}, checkRootWK d θ rs w = true →
      w.qs.length = rs.S.natDegree + 1 ∧ (∀ k < w.qs.length, rs.S.coeff k = polyIn θ (w.qs.getD k 0)) ∧
      checkRootsK d rs.R w.roots = true ∧ w.chains.length = w.roots.length ∧
      ∀ rc ∈ w.roots.zip w.chains, rc.1.2 = (0, 0) ∨
        (checkChainQ d (partAK d w.qs rc.1) (partBK d w.qs rc.1) rc.2).isSome := by
    intro rs w hw
    simp only [checkRootWK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
      List.mem_range, Bool.or_eq_true] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
    exact ⟨h1, h2, h3, h4, h5⟩
  let Af : RootSumX o.n → ℂ → ℝ[X] := fun rs α =>
    match rootWOfK c cert rs with
    | some w => match (w.roots.zip w.chains).find? (fun rc => decide (toCK d rc.1 = α)) with
      | some rc => toRd d (partAK d w.qs rc.1)
      | none => 0
    | none => 0
  let Bf : RootSumX o.n → ℂ → ℝ[X] := fun rs α =>
    match rootWOfK c cert rs with
    | some w => match (w.roots.zip w.chains).find? (fun rc => decide (toCK d rc.1 = α)) with
      | some rc => toRd d (partBK d w.qs rc.1)
      | none => 0
    | none => 0
  have hSab : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, nonSq d = true ∧ ∃ w r, rootWOfK c cert rs = some w ∧ w ∈ cert.rootW ∧
      r ∈ w.roots ∧ toCK d r = α ∧ ∀ s : ℝ, sFnK c cert g rs α s =
        (((toRd d (partAK d w.qs r)).eval (g s) : ℝ) : ℂ) + (((toRd d (partBK d w.qs r)).eval (g s) : ℝ) : ℂ) * Complex.I := by
    intro rs hrs α hα
    obtain ⟨w, hw, hwm, hck⟩ := hW rs hrs
    obtain ⟨-, -, hroots, -, -⟩ := hRW hck
    obtain ⟨hns, heq⟩ := checkRootsK_sound rs hroots
    rw [heq] at hα
    simp only [List.mem_toFinset, List.mem_map] at hα
    obtain ⟨r, hr, rfl⟩ := hα
    exact ⟨hns, w, r, hw, hwm, hr, rfl, fun s => by simp only [sFnK, hw]; exact sum_gaussK (nonSq_pos hns).le w.qs r (g s)⟩
  have hV : RealRep (J \ ∅) (fun s hs => φ s hs.1 c.v) (vFnQ cert.vq g) := by
    intro t ht
    have htJ : t ∈ J := Set.sdiff_subset ht
    have h2 : evalC cert.v.2 (G t htJ t) ≠ 0 := by
      rw [hGs, evalC_ofReal]; exact_mod_cast hnz t htJ _ (mem_nonzeroK_v _ _ _ _)
    obtain ⟨hga, eg⟩ := quot_germ (φ t htJ) (hG t htJ) (hθ t htJ) cert.v.1 cert.v.2 h2
    refine ⟨_, hga, by rw [hv]; exact eg, ?_⟩
    filter_upwards [hGg t htJ] with s hs
    simp only [vFnQ, hs, evalC_ofReal]; push_cast; rfl
  have hlogW : ∀ cu ∈ c.logs, ∃ w, (c.logs.zip cert.logs).find? (fun p => decide (p.1.2 = cu.2)) = some w ∧
      w.2 ∈ cert.logs ∧ cu.2 = polyIn θ w.2.1 / polyIn θ w.2.2 := by
    intro cu hcu
    obtain ⟨p, hfind, hp, hp1⟩ := find_zip c.logs cert.logs hll (fun cu' => cu'.2 = cu.2) hcu rfl
    exact ⟨p, hfind, (List.of_mem_zip hp).2, by rw [← hp1]; exact hlog p hp⟩
  have hU : ∀ cu ∈ c.logs, RealRep (J \ ∅) (fun s hs => φ s hs.1 cu.2) (uFnQ c cert.vq g cu.2) := by
    intro cu hcu t ht
    have htJ : t ∈ J := Set.sdiff_subset ht
    obtain ⟨w, hfind, hwm, hw⟩ := hlogW cu hcu
    have h2 : evalC w.2.2 (G t htJ t) ≠ 0 := by
      rw [hGs, evalC_ofReal]; exact_mod_cast hnz t htJ _ (mem_nonzeroK_log hwm).2
    obtain ⟨hga, eg⟩ := quot_germ (φ t htJ) (hG t htJ) (hθ t htJ) w.2.1 w.2.2 h2
    refine ⟨_, hga, by rw [hw]; exact eg, ?_⟩
    filter_upwards [hGg t htJ] with s hs
    simp only [uFnQ, hfind, hs, evalC_ofReal]; push_cast; rfl
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ ∅, uFnQ c cert.vq g cu.2 s ≠ 0 := by
    intro cu hcu s hs
    have hsJ : s ∈ J := Set.sdiff_subset hs
    obtain ⟨w, hfind, hwm, -⟩ := hlogW cu hcu
    simp only [uFnQ, hfind]
    exact_mod_cast div_ne_zero (hnz s hsJ _ (mem_nonzeroK_log hwm).1) (hnz s hsJ _ (mem_nonzeroK_log hwm).2)
  have hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (sFnK c cert g rs α) := by
    intro rs hrs α _ t ht
    have htJ : t ∈ J := Set.sdiff_subset ht
    obtain ⟨w, hw, -, hck⟩ := hW rs hrs
    obtain ⟨hlen, hcoef, -, -, -⟩ := hRW hck
    have hA : ∀ k, AnalyticAt ℂ (fun z => evalC (w.qs.getD k 0) (G t htJ z) * α ^ k) (t : ℂ) := fun k =>
      (((Polynomial.differentiable _).analyticAt _).comp (hG t htJ)).mul analyticAt_const
    have hSA : AnalyticAt ℂ (fun z => ∑ k ∈ Finset.range w.qs.length, evalC (w.qs.getD k 0) (G t htJ z) * α ^ k)
        (t : ℂ) := Finset.analyticAt_fun_sum _ fun k _ => hA k
    refine ⟨_, hSA, ?_, ?_⟩
    · show rootArg (t : ℂ) (φ t htJ) rs α = _
      rw [rootArg_coeffs, ← hlen, ← mk_finset_sum _ _ hA hSA]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hcoef k (Finset.mem_range.1 hk)]
      obtain ⟨hga, hge⟩ := polyIn_germ (φ t htJ) (hG t htJ) (hθ t htJ) (w.qs.getD k 0)
      rw [hge, ← map_pow]
      show _ = mk (t : ℂ) _ ((hA k).meromorphicAt)
      rw [show algebraMap ℂ (M (t : ℂ)) (α ^ k) = mk (t : ℂ) (fun _ => α ^ k) (MeromorphicAt.const _ _) from rfl,
        mk_mul]
      rfl
    · filter_upwards [hGg t htJ] with s hs
      simp only [sFnK, hw, list_range_sum, hs, evalC_ofReal]
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ ∅, sFnK c cert g rs α s ≠ 0 := by
    intro rs hrs α hα s hs
    have hsJ : s ∈ J := Set.sdiff_subset hs
    obtain ⟨hns, w, r, -, hwm, hr, -, hSe⟩ := hSab rs hrs α hα
    rw [hSe]
    exact svalK_ne_zero (nonSq_pos hns).le (hnz s hsJ _ (mem_nonzeroK_root hwm hr))
  have hch : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      RiobooChain (Af rs α) (Bf rs α) (psOfK c cert rs α) ∧
        ∀ s ∈ J \ ∅, sFnK c cert g rs α s =
          (((Af rs α).eval (g s) : ℝ) : ℂ) + (((Bf rs α).eval (g s) : ℝ) : ℂ) * Complex.I := by
    intro rs hrs α hα him
    obtain ⟨hns, w, r, hw, -, hr, hrα, hSe⟩ := hSab rs hrs α hα
    have hd := nonSq_pos hns
    obtain ⟨w', hw', -, hck⟩ := hW rs hrs
    rw [hw] at hw'; cases hw'
    obtain ⟨-, -, -, hcl, hchains⟩ := hRW hck
    obtain ⟨rc, hfind, hrc, hrc1⟩ := find_zip w.roots w.chains hcl.symm (fun r' => toCK d r' = α) hr hrα
    have hrc1' : rc.1 = r := toCK_injective hns (hrc1.trans hrα.symm)
    rcases hchains rc hrc with h0 | hsome
    · exfalso; apply him; rw [← hrα, ← hrc1', toCK, h0]; simp [toS]
    obtain ⟨Ps', hPs'⟩ := Option.isSome_iff_exists.1 hsome
    have hA : Af rs α = toRd d (partAK d w.qs rc.1) := by simp only [Af, hw, hfind]
    have hB : Bf rs α = toRd d (partBK d w.qs rc.1) := by simp only [Bf, hw, hfind]
    have hP : psOfK c cert rs α = Ps'.map (toRd d) := by
      simp only [psOfK, ← hddef, hw, hfind, hPs', Option.getD_some]
    refine ⟨by rw [hA, hB, hP]; exact checkChainQ_sound hd.le hPs', fun s _ => ?_⟩
    rw [hSe s, hA, hB, hrc1']
  exact ⟨φ, fun s hs => (hφ s hs).1, fun s hs => (hφ s hs).2, Af, Bf, hV, hU, hS, hU0, hS0, hgc, hch⟩

/-- **The core of R2K-I and R2K-L.** The unpacked checks of a certificate over `ℚ(√d, i)`, on an open preconnected
`J` where the listed polynomials do not vanish and the conditions hold, give R-F′'s closed form on `J`. -/
theorem definiteK_core (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertK)
    (hgen : checkGen e o.vals cert.gen = true)
    (hv : c.v = polyIn (genElt o.vals cert.gen) cert.v.1 / polyIn (genElt o.vals cert.gen) cert.v.2)
    (hll : c.logs.length = cert.logs.length)
    (hlog : ∀ p ∈ c.logs.zip cert.logs,
      p.1.2 = polyIn (genElt o.vals cert.gen) p.2.1 / polyIn (genElt o.vals cert.gen) p.2.2)
    (hrl : c.roots.length = cert.rootW.length)
    (hroot : ∀ p ∈ c.roots.zip cert.rootW, checkRootWK cert.d (genElt o.vals cert.gen) p.1 p.2 = true)
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hJ : ∀ t ∈ J,
      (∀ q ∈ nonzeroPolysK cert.d cert.v cert.logs cert.rootW, evalR q (realValAt t (genExpr e o.vals cert.gen)) ≠ 0) ∧
      (∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ ∀ cd ∈ (genExpr e o.vals cert.gen).conditions, cd.RealHoldsAt t)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    ∫ x in a..b, realValAt x e =
      realForm c (vFnQ cert.vq (gFn e o.vals cert.gen)) (uFnQ c cert.vq (gFn e o.vals cert.gen))
          (sFnK c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfK c cert rs α) (gFn e o.vals cert.gen x)) b -
        realForm c (vFnQ cert.vq (gFn e o.vals cert.gen)) (uFnQ c cert.vq (gFn e o.vals cert.gen))
          (sFnK c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfK c cert rs α) (gFn e o.vals cert.gen x)) a := by
  obtain ⟨φ, hφ1, hφ2, Af, Bf, hV, hU, hS, hU0, hS0, hgc, hch⟩ :=
    definiteK_data e rc o h c hc hr cert hgen hv hll hlog hrl hroot hJ
  have hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => (hJ s hs).2.1
  exact realForm_rioboo_integral_comp e rc o h c hc hr J hJo hJc hcond φ hφ1 hφ2 ∅ (by simp)
    _ _ _ hV hU hS hU0 hS0 Af Bf (psOfK c cert) _ hgc hch (a := a) (b := b) ⟨ha, id⟩ ⟨hb, id⟩ (by simp)

/-- **R2K-I (the definite integral, checked, over `ℚ(√d, i)`).** If `integrateExpr e` answers `integral` with
certificate `c` and the Rioboo certificate over `ℚ(√d, i)` is accepted for `a`, `b`, then `∫_a^b realValAt · e` is the
real form with Rioboo's arguments `θ_α = −Σ arctan P(g t)` (`P` over `ℚ(√d)`, read in `ℝ[X]`), all read off the
certificate: a closed form. -/
theorem integrateExpr_definiteK (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertK) (a b : ℚ)
    (hk : checkRiobooK e o.vals c cert a b = true) :
    ∫ x in (a : ℝ)..b, realValAt x e =
      realForm c (vFnQ cert.vq (gFn e o.vals cert.gen)) (uFnQ c cert.vq (gFn e o.vals cert.gen))
          (sFnK c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfK c cert rs α) (gFn e o.vals cert.gen x)) b -
        realForm c (vFnQ cert.vq (gFn e o.vals cert.gen)) (uFnQ c cert.vq (gFn e o.vals cert.gen))
          (sFnK c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfK c cert rs α) (gFn e o.vals cert.gen x)) a := by
  obtain ⟨hgen, hv, hll, hlog, hrl, hroot, ⟨hla, hau, hlb, hbu⟩, hJ⟩ := checkRiobooK_spec hk
  exact definiteK_core e rc o h c hc hr cert hgen hv hll hlog hrl hroot isOpen_Ioo isPreconnected_Ioo
    (fun t ht => hJ t ht.1.le ht.2.le) ⟨by exact_mod_cast hla, by exact_mod_cast hau⟩
    ⟨by exact_mod_cast hlb, by exact_mod_cast hbu⟩


/-! ## Part 4: the whole-line and half-line certificates over `ℚ(√d, i)` -/

/-- **D-RCKL (certificate language).** The whole-line certificate (generator `x`): the field parameter, `v`, the log
arguments and the root sums' witnesses as in `RiobooCertK`; a nonvanishing witness per listed polynomial; a witness
per condition of `e`. -/
structure RiobooCertKL where
  d : ℚ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWK
  nzW : List NzW
  condW : List NzW

/-- Its witnesses as an interval certificate with generator `x` (the interval fields unused). -/
def RiobooCertKL.toK (cert : RiobooCertKL) : RiobooCertK := ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩

/-- **D-RKKL (checker, trust base).** The witnesses, read at `x`, equal the run's elements; the roots and chains check;
every listed polynomial and every condition of `e` holds on all of `ℝ` by its witness. -/
def checkRiobooKL (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertKL) :
    Bool :=
  let θ := Lvl.x n
  let nz := nonzeroPolysK cert.d cert.v cert.logs cert.rootW
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
  nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNz p.1 p.2) &&
  e.conditions.length == cert.condW.length && (e.conditions.zip cert.condW).all (fun p => checkCondL p.1 p.2)

/-- The facts an accepted whole-line certificate gives, unpacked. -/
theorem checkRiobooKL_spec {e : Expr} {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    {cert : RiobooCertKL} (hk : checkRiobooKL e c cert = true) :
    c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2 ∧ c.logs.length = cert.logs.length ∧
    (∀ p ∈ c.logs.zip cert.logs, p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2) ∧
    c.roots.length = cert.rootW.length ∧
    (∀ p ∈ c.roots.zip cert.rootW, checkRootWK cert.d (Lvl.x n) p.1 p.2 = true) ∧
    (∀ t : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
    ∀ t : ℝ, ∀ q ∈ nonzeroPolysK cert.d cert.v cert.logs cert.rootW, evalR q t ≠ 0 := by
  simp only [checkRiobooKL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, hll⟩, hlog⟩, hrl⟩, hroot⟩, hnl⟩, hnz⟩, hcl⟩, hcw⟩ := hk
  refine ⟨hv, hll, hlog, hrl, hroot, fun t cd hcd => ?_, fun t q hq => ?_⟩
  · obtain ⟨w, hw⟩ := zip_all_left hcl (P := fun cd w => checkCondL cd w = true) hcw cd hcd
    exact checkCondL_sound hw t
  · obtain ⟨w, hw⟩ := zip_all_left hnl (P := fun q w => checkNz q w = true) hnz q hq
    exact checkNz_sound hw t

/-- **R2K-L (the whole line, checked).** If `integrateExpr e` answers `integral` and the whole-line certificate is
accepted, then `e`'s conditions hold on all of `ℝ`, and the real form `H` read off the certificate (Rioboo's
arguments `−Σ arctan P(t)`, `P` over `ℚ(√d)`, roots in `ℚ(√d, i)`) is an antiderivative of `realValAt · e` on all of `ℝ`: every
`∫_a^b` is `H b − H a`. -/
theorem integrateExpr_lineK (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertKL)
    (hk : checkRiobooKL e c cert = true) :
    let H := realForm c (vFnQ cert.toK.vq id) (uFnQ c cert.toK.vq id) (sFnK c cert.toK id)
      (fun rs α x => -atanSum (psOfK c cert.toK rs α) x)
    (∀ t : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ (∀ a b : ℝ, ∫ x in a..b, realValAt x e = H b - H a) ∧
      ∀ t : ℝ, HasDerivAt H (realValAt t e) t := by
  intro H
  obtain ⟨hv, hll, hlog, hrl, hroot, hcond, hnzL⟩ := checkRiobooKL_spec hk
  have hg : gFn e o.vals cert.toK.gen = id := funext fun t => rfl
  have hI : ∀ a b : ℝ, ∫ x in a..b, realValAt x e = H b - H a := by
    intro a b
    have := definiteK_core e rc o h c hc hr cert.toK rfl hv hll hlog hrl hroot isOpen_univ isPreconnected_univ
      (fun t _ => ⟨fun q hq => hnzL t q hq, hcond t, fun cd hcd => by simp [genExpr, RiobooCertKL.toK, Expr.post, Expr.ins,
        Expr.conditions, Expr.subterms] at hcd⟩) (Set.mem_univ a) (Set.mem_univ b)
    rw [hg] at this
    exact this
  refine ⟨hcond, hI, fun t => ?_⟩
  have hgc : Continuous fun x => realValAt x e :=
    continuousOn_univ.1 (integrand_continuousOn e isOpen_univ fun s _ => hcond s)
  have hd : HasDerivAt (fun u => H 0 + ∫ x in (0 : ℝ)..u, realValAt x e) (realValAt t e) t :=
    (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.aestronglyMeasurable.stronglyMeasurableAtFilter) hgc.continuousAt).const_add _
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp only [hI 0 u]; ring


/-! ## The half-line certificate -/

/-- **D-RCKH (certificate language).** `RiobooCertKL`'s witnesses with a side (`up`: `(b, ∞)`) and a rational
endpoint `b`, and half-line witnesses per listed polynomial and per condition of `e`. -/
structure RiobooCertKH where
  d : ℚ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWK
  up : Bool
  b : ℚ
  nzW : List NzWH
  condW : List NzWH

/-- Its witnesses as an interval certificate with generator `x` (the interval fields unused). -/
def RiobooCertKH.toK (cert : RiobooCertKH) : RiobooCertK := ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩

/-- **D-RKKH (checker, trust base).** As `checkRiobooKL`, with every listed polynomial and every condition of `e`
certified on the half-line. -/
def checkRiobooKH (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertKH) :
    Bool :=
  let θ := Lvl.x n
  let nz := nonzeroPolysK cert.d cert.v cert.logs cert.rootW
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
  nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzH p.1 cert.b cert.up p.2) &&
  e.conditions.length == cert.condW.length &&
  (e.conditions.zip cert.condW).all (fun p => checkCondH p.1 cert.b cert.up p.2)

theorem checkRiobooKH_spec {e : Expr} {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    {cert : RiobooCertKH} (hk : checkRiobooKH e c cert = true) :
    c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2 ∧ c.logs.length = cert.logs.length ∧
    (∀ p ∈ c.logs.zip cert.logs, p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2) ∧
    c.roots.length = cert.rootW.length ∧
    (∀ p ∈ c.roots.zip cert.rootW, checkRootWK cert.d (Lvl.x n) p.1 p.2 = true) ∧
    (∀ t ∈ halfLine cert.b cert.up, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
    ∀ t ∈ halfLine cert.b cert.up, ∀ q ∈ nonzeroPolysK cert.d cert.v cert.logs cert.rootW, evalR q t ≠ 0 := by
  simp only [checkRiobooKH, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, hll⟩, hlog⟩, hrl⟩, hroot⟩, hnl⟩, hnz⟩, hcl⟩, hcw⟩ := hk
  refine ⟨hv, hll, hlog, hrl, hroot, fun t ht cd hcd => ?_, fun t ht q hq => ?_⟩
  · obtain ⟨w, hw⟩ := zip_all_left hcl (P := fun cd w => checkCondH cd cert.b cert.up w = true) hcw cd hcd
    exact checkCondH_sound hw ht
  · obtain ⟨w, hw⟩ := zip_all_left hnl (P := fun q w => checkNzH q cert.b cert.up w = true) hnz q hq
    exact checkNzH_sound hw ht

/-- **R2K-H (the half-line, checked).** If `integrateExpr e` answers `integral` and the half-line certificate is
accepted, then on `J = (b, ∞)` (or `(−∞, b)`) `e`'s conditions hold, and the real form `H` read off the certificate
(as R2K-L) is an antiderivative of `realValAt · e` on `J`: `∫_a^{a′} = H a′ − H a` for `a, a′ ∈ J`. -/
theorem integrateExpr_halfK (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertKH)
    (hk : checkRiobooKH e c cert = true) :
    let H := realForm c (vFnQ cert.toK.vq id) (uFnQ c cert.toK.vq id) (sFnK c cert.toK id)
      (fun rs α x => -atanSum (psOfK c cert.toK rs α) x)
    let J := halfLine cert.b cert.up
    (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
      (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
      ∀ t ∈ J, HasDerivAt H (realValAt t e) t := by
  intro H J
  obtain ⟨hv, hll, hlog, hrl, hroot, hcond, hnzL⟩ := checkRiobooKH_spec hk
  have hg : gFn e o.vals cert.toK.gen = id := funext fun t => rfl
  have hJo := halfLine_open cert.b cert.up
  have hI : ∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a := by
    intro a ha a' ha'
    have := definiteK_core e rc o h c hc hr cert.toK rfl hv hll hlog hrl hroot hJo
      (halfLine_preconnected cert.b cert.up)
      (fun t ht => ⟨fun q hq => hnzL t ht q hq, hcond t ht, fun cd hcd => by
        simp [genExpr, RiobooCertKH.toK, Expr.post, Expr.ins, Expr.conditions, Expr.subterms] at hcd⟩) ha ha'
    rw [hg] at this
    exact this
  refine ⟨hcond, hI, fun t ht => ?_⟩
  have hgc : ContinuousOn (fun x => realValAt x e) J := integrand_continuousOn e hJo hcond
  have hnhds : J ∈ 𝓝 t := hJo.mem_nhds ht
  have hint : ∀ u ∈ J, IntervalIntegrable (fun x => realValAt x e) MeasureTheory.volume t u := fun u hu =>
    (hgc.mono ((halfLine_ord cert.b cert.up).uIcc_subset ht hu)).intervalIntegrable
  have hd : HasDerivAt (fun u => H t + ∫ x in t..u, realValAt x e) (realValAt t e) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (hint t ht)
      (hgc.stronglyMeasurableAtFilter hJo t ht) (hgc.continuousAt hnhds)).const_add _
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with u hu
  simp only [hI t ht u hu]; ring


end Risch.Analytic.A6r
