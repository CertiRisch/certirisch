import Risch.Analytic.Coverage4c
import Risch.Analytic.Coverage4d

/-!
# ADR 0068 step (1), EP: continuity at the computed intervals' endpoints (frozen draft signed off 2026-12-21, ADR 0068 §17.18; proved)

At a finite endpoint `a` of one of AC-4's computed gaps, where the integrand has an integrable singularity (or none),
every antiderivative on the gap has a one-sided limit at `a`, and the definite integral from `a` is its difference.
Integrability is certified by **`checkEnd`** (new trusted check, witnesses only, exact arithmetic, no gcds):

* an annihilating polynomial `G(x, Z) = Σ cₖ(x) Zᵏ` of the integrand `f = num(y)/den`, checked by the identity
  `Σₖ cₖ·num(y)ᵏ·den^(n−k) = H·curve` in `ℚ[x][y]` (`H` a witness);
* a polynomial `s` with a simple root at `a` (`s ∣ E`, `u·s + v·s′ = 1`, a sign change of `s` across the cell, or
  `s(r) = 0` at a point cell `r`);
* multiplicities: `cₙ = s^d·q` with `u′·s + v′·q = 1` (so `q(a) ≠ 0`), and `cₖ = s^(jₖ)·qₖ` for `k < n`;
* the exponent test `d < jₖ + (n − k)` for every `k < n` with `cₖ ≠ 0`; then (Fujiwara's bound)
  `|f(t)| ≤ K·|t − a|^(−α)` near `a` with `α = maxₖ (d − jₖ)/(n − k) < 1`.

The user-level statements (EP-U3) take *any* antiderivative of the user's integrand on the gap, so they apply to
every route's reading (the class runs' AC-4/P3 readings, the routed G0 reading) unchanged.
-/

open Polynomial Filter Topology MeasureTheory Set
open scoped Differential

noncomputable section

namespace Risch.Analytic.AC4.EP

open Risch Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.Analytic.A8 Risch.Analytic.AC1 Risch.C7a Risch.Sturm Risch.Interval Risch.G0 Risch.GCRoute
  Risch.Analytic.AC4.P3
open CompPoly

/-! ## Generic analysis (EP-G, EP-F, EP-B) -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **EP-G (left endpoint).** An antiderivative on `(a, b)` of a function integrable on every `[a, c]` has a limit at
`a⁺`, and every integral from `a` is its difference. -/
theorem limit_left_of_integrable {F f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) (hi : ∀ c ∈ Ioo a b, IntervalIntegrable f volume a c) :
    ∃ L, Tendsto F (𝓝[>] a) (𝓝 L) ∧ ∀ c ∈ Ioo a b, ∫ t in a..c, f t = F c - L := by
  set c₀ := (a + b) / 2 with hc₀
  have hc₀m : c₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hi₀ := hi c₀ hc₀m
  -- FTC between two points of `(a, b)`
  have ftc : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∫ t in x..y, f t = F y - F x := by
    intro x hx y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF t ?_) ?_
    · rcases le_total x y with h | h
      · rw [uIcc_of_le h] at ht; exact ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
      · rw [uIcc_of_ge h] at ht; exact ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    · have h1 := (hi x hx).symm.trans (hi y hy)
      exact h1
  refine ⟨F c₀ - ∫ t in a..c₀, f t, ?_, ?_⟩
  · have hIoc : IntegrableOn f (Ioc a c₀) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc₀m.1.le).1 hi₀
    have hint : IntegrableOn f (uIcc a c₀) volume := by
      rw [uIcc_of_le hc₀m.1.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hIoc
    have hcont := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) hint
    have ha : a ∈ uIcc a c₀ := left_mem_uIcc
    have htend : Tendsto (fun x => ∫ t in x..c₀, f t) (𝓝[>] a) (𝓝 (∫ t in a..c₀, f t)) := by
      refine (hcont a ha).tendsto.mono_left (nhdsWithin_le_of_mem ?_)
      rw [uIcc_of_le hc₀m.1.le]
      exact mem_of_superset (Ioo_mem_nhdsGT hc₀m.1) Ioo_subset_Icc_self
    have hev : (fun x => F c₀ - ∫ t in x..c₀, f t) =ᶠ[𝓝[>] a] F := by
      have : Ioo a c₀ ∈ 𝓝[>] a := Ioo_mem_nhdsGT hc₀m.1
      filter_upwards [this] with x hx
      rw [ftc x ⟨hx.1, hx.2.trans hc₀m.2⟩ c₀ hc₀m]; abel
    exact (tendsto_const_nhds.sub htend).congr' hev
  · intro c hc
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ ((hi₀.symm).trans (hi c hc)), ftc c₀ hc₀m c hc]
    abel

/-- **EP-G′ (right endpoint).** -/
theorem limit_right_of_integrable {F f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) (hi : ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b) :
    ∃ L, Tendsto F (𝓝[<] b) (𝓝 L) ∧ ∀ c ∈ Ioo a b, ∫ t in c..b, f t = L - F c := by
  set c₀ := (a + b) / 2 with hc₀
  have hc₀m : c₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hi₀ := hi c₀ hc₀m
  have ftc : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∫ t in x..y, f t = F y - F x := by
    intro x hx y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF t ?_) ?_
    · rcases le_total x y with h | h
      · rw [uIcc_of_le h] at ht; exact ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
      · rw [uIcc_of_ge h] at ht; exact ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    · exact (hi x hx).trans (hi y hy).symm
  refine ⟨F c₀ + ∫ t in c₀..b, f t, ?_, ?_⟩
  · have hIoc : IntegrableOn f (Ioc c₀ b) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc₀m.2.le).1 hi₀
    have hint : IntegrableOn f (uIcc c₀ b) volume := by
      rw [uIcc_of_le hc₀m.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hIoc
    have hcont := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    have hb : b ∈ uIcc c₀ b := right_mem_uIcc
    have htend : Tendsto (fun x => ∫ t in c₀..x, f t) (𝓝[<] b) (𝓝 (∫ t in c₀..b, f t)) := by
      refine (hcont b hb).tendsto.mono_left (nhdsWithin_le_of_mem ?_)
      rw [uIcc_of_le hc₀m.2.le]
      exact mem_of_superset (Ioo_mem_nhdsLT hc₀m.2) Ioo_subset_Icc_self
    have hev : (fun x => F c₀ + ∫ t in c₀..x, f t) =ᶠ[𝓝[<] b] F := by
      filter_upwards [Ioo_mem_nhdsLT hc₀m.2] with x hx
      rw [ftc c₀ hc₀m x ⟨hc₀m.1.trans hx.1, hx.2⟩]; abel
    exact (tendsto_const_nhds.add htend).congr' hev
  · intro c hc
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hi c hc).trans hi₀.symm) hi₀, ftc c hc c₀ hc₀m]
    abel

/-- The geometric sum `Σ_{i<n} 2^{−(i+1)} = 1 − 2^{−n}`. -/
theorem geom_half (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- **EP-F (Fujiwara's bound).** A root `z` of `Σ_{k ≤ n} cₖ zᵏ` with `cₙ ≠ 0` and `‖cₖ/cₙ‖ ≤ M^(n−k)` for `k < n`
satisfies `‖z‖ ≤ 2M`. -/
theorem fujiwara {n : ℕ} (c : ℕ → ℂ) (hn : c n ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ k < n, ‖c k / c n‖ ≤ M ^ (n - k)) {z : ℂ} (hz : ∑ k ∈ Finset.range (n + 1), c k * z ^ k = 0) :
    ‖z‖ ≤ 2 * M := by
  by_contra hlt
  push Not at hlt
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hlt
  rw [Finset.sum_range_succ] at hz
  -- `zⁿ = −Σ_{k<n} (cₖ/cₙ) zᵏ`
  have hzn : z ^ n = -∑ k ∈ Finset.range n, (c k / c n) * z ^ k := by
    have h0 : c n * z ^ n = -∑ k ∈ Finset.range n, c k * z ^ k := by linear_combination hz
    have h1 : z ^ n = (c n * z ^ n) / c n := by field_simp
    rw [h1, h0, neg_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hle : ‖z‖ ^ n ≤ ∑ k ∈ Finset.range n, (‖z‖ / 2) ^ (n - k) * ‖z‖ ^ k := by
    rw [← norm_pow, hzn, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ((hc k (Finset.mem_range.1 hk)).trans ?_) (by positivity)
    exact pow_le_pow_left₀ hM (by linarith) _
  have heq : ∑ k ∈ Finset.range n, (‖z‖ / 2) ^ (n - k) * ‖z‖ ^ k
      = ‖z‖ ^ n * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := (Finset.mem_range.1 hk).le
    rw [div_pow, one_div_pow, ← pow_sub_mul_pow ‖z‖ hk']
    field_simp
  have hgeo : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - k) < 1 := by
    have : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - k) = ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      congr 1; have := Finset.mem_range.1 hi; omega
    rw [this]
    rw [geom_half n]; have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  have hpos : 0 < ‖z‖ ^ n := by positivity
  rw [heq] at hle
  nlinarith

/-- **EP-B (left).** A growth bound `‖f t‖ ≤ K·(t − a)^(−α)` near `a⁺` with `α < 1`, and continuity on `(a, b)`, give
integrability on every `[a, c]`. -/
theorem integrable_left_of_bound {f : ℝ → V} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Ioo a b))
    {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1) (hb : ∀ t ∈ Ioo a b, t - a < δ → ‖f t‖ ≤ K * (t - a) ^ (-α)) :
    ∀ c ∈ Ioo a b, IntervalIntegrable f volume a c := by
  intro c hc
  set m := min (a + δ / 2) c with hm
  have hm1 : a < m := lt_min (by linarith) hc.1
  have hm2 : m ≤ c := min_le_right _ _
  have hmδ : m - a < δ := by have := min_le_left (a + δ / 2) c; linarith
  refine IntervalIntegrable.trans (b := m) ?_ ?_
  · -- dominated by `K·(t − a)^(−α)` on `(a, m]`
    have hg : IntervalIntegrable (fun t => K * (t - a) ^ (-α)) volume a m := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m - a) (r := -α) (by linarith)).comp_sub_right a
      simpa using this.const_mul K
    refine hg.mono_fun ?_ ?_
    · refine (hf.mono ?_).aestronglyMeasurable measurableSet_uIoc
      rw [uIoc_of_le hm1.le]; exact fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 (lt_of_le_of_lt hm2 hc.2)⟩
    · rw [uIoc_of_le hm1.le]
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
      have ht' : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_lt ht.2 (lt_of_le_of_lt hm2 hc.2)⟩
      exact (hb t ht' (by linarith [ht.2])).trans (le_abs_self _) |>.trans_eq (Real.norm_eq_abs _).symm
  · refine (hf.mono ?_).intervalIntegrable
    rw [uIcc_of_le hm2]; exact fun t ht => ⟨lt_of_lt_of_le hm1 ht.1, lt_of_le_of_lt ht.2 hc.2⟩

/-- **EP-B′ (right).** -/
theorem integrable_right_of_bound {f : ℝ → V} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Ioo a b))
    {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1) (hb : ∀ t ∈ Ioo a b, b - t < δ → ‖f t‖ ≤ K * (b - t) ^ (-α)) :
    ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b := by
  intro c hc
  set m := max (b - δ / 2) c with hm
  have hm1 : m < b := max_lt (by linarith) hc.2
  have hm2 : c ≤ m := le_max_right _ _
  have hmδ : b - m < δ := by have := le_max_left (b - δ / 2) c; linarith
  refine IntervalIntegrable.trans (b := m) ?_ ?_
  · refine (hf.mono ?_).intervalIntegrable
    rw [uIcc_of_le hm2]; exact fun t ht => ⟨lt_of_lt_of_le hc.1 ht.1, lt_of_le_of_lt ht.2 hm1⟩
  · have hg : IntervalIntegrable (fun t => K * (b - t) ^ (-α)) volume m b := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - m) (r := -α) (by linarith)).comp_sub_left b
      simpa using (this.symm.const_mul K)
    refine hg.mono_fun ?_ ?_
    · rw [uIoc_of_le hm1.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hf.mono fun t ht => ⟨lt_of_lt_of_le hc.1 (hm2.trans ht.1.le), ht.2⟩).aestronglyMeasurable
        measurableSet_Ioo
    · rw [uIoc_of_le hm1.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
      have ht' : t ∈ Ioo a b := ⟨lt_of_lt_of_le hc.1 (hm2.trans ht.1.le), ht.2⟩
      exact (hb t ht' (by linarith [ht.1])).trans (le_abs_self _) |>.trans_eq (Real.norm_eq_abs _).symm

/-! ## D-EC. The endpoint certificate and its check (trusted; for sign-off) -/

/-- **D-EC1.** Witnesses only (rule 9c): nothing here is problem data; `n`, the identity's left side and every
comparison are computed from the input, `E` and the cell. -/
structure EndCert where
  /-- `c₀, …, cₙ`: the annihilating polynomial `G(x, Z) = Σ cₖ Zᵏ`. -/
  G : List PQ
  /-- The quotient: `Σₖ cₖ·num(y)ᵏ·den^(n−k) = H·curve`. -/
  H : List PQ
  /-- A polynomial with a simple root at the endpoint. -/
  s : PQ
  /-- `E = s·sE`. -/
  sE : PQ
  /-- Bézout for `s`, `s′`: `su·s + sv·s′ = 1`. -/
  su : PQ
  sv : PQ
  /-- `cₙ = s^d·q`, with Bézout `qu·s + qv·q = 1`. -/
  d : ℕ
  q : PQ
  qu : PQ
  qv : PQ
  /-- `cₖ = s^(jₖ)·qsₖ` for `k < n`. -/
  j : List ℕ
  qs : List PQ

/-- `pᵏ` in `ℚ[x][y]`. -/
def bPow (p : List PQ) : ℕ → List PQ
  | 0 => [1]
  | k + 1 => bMul (bPow p k) p

/-- The identity's left side `Σₖ cₖ·den^(n−k)·num(y)ᵏ`, computed from the input and `G`. -/
def endLhs (inp : AlgInput) (G : List PQ) : List PQ :=
  let n := G.length - 1
  (List.range (n + 1)).foldr (fun k acc => bAdd (bScale (G.getD k 0 * inp.den ^ (n - k)) (bPow inp.num k)) acc) []

/-- `s` has a root in the cell: `s(r) = 0` at a point cell, a sign change across an open cell. -/
def rootInCell (s : PQ) : Cell → Bool
  | .pt r => s.eval r == 0
  | .ivl l u => decide (s.eval l * s.eval u < 0)

/-- **D-EC2 `checkEnd`.** Accepts when every witness checks and the exponent test holds. -/
def checkEnd (inp : AlgInput) (E : PQ) (c : Cell) (w : EndCert) : Bool :=
  let n := w.G.length - 1
  decide (1 ≤ n) && w.G.getLastD 0 != 0 &&
  (bAdd (endLhs inp w.G) (bScale (-1) (bMul w.H (curveList inp.C)))).all (· == 0) &&
  E == w.s * w.sE && w.su * w.s + w.sv * CPolynomial.derivative w.s == 1 && rootInCell w.s c &&
  w.G.getLastD 0 == w.s ^ w.d * w.q && w.qu * w.s + w.qv * w.q == 1 &&
  w.j.length == n && w.qs.length == n &&
  (List.range n).all fun k =>
    w.G.getD k 0 == w.s ^ w.j.getD k 0 * w.qs.getD k 0 &&
    (w.G.getD k 0 == 0 || decide (w.d < w.j.getD k 0 + (n - k)))

/-! ## Proof: decoding `checkEnd` -/

/-- `checkEnd`'s clauses as propositions. -/
structure EndFacts (inp : AlgInput) (E : PQ) (c : Cell) (w : EndCert) : Prop where
  n1 : 1 ≤ w.G.length - 1
  ident : ∀ x ∈ bAdd (endLhs inp w.G) (bScale (-1) (bMul w.H (curveList inp.C))), x = 0
  hE : E = w.s * w.sE
  sB : w.su * w.s + w.sv * CPolynomial.derivative w.s = 1
  root : rootInCell w.s c = true
  cn : w.G.getLastD 0 = w.s ^ w.d * w.q
  qB : w.qu * w.s + w.qv * w.q = 1
  ck : ∀ k < w.G.length - 1, w.G.getD k 0 = w.s ^ w.j.getD k 0 * w.qs.getD k 0 ∧
    (w.G.getD k 0 = 0 ∨ w.d < w.j.getD k 0 + (w.G.length - 1 - k))

theorem checkEnd_facts {inp : AlgInput} {E : PQ} {c : Cell} {w : EndCert} (h : checkEnd inp E c w = true) :
    EndFacts inp E c w := by
  simp only [checkEnd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, -⟩, hid⟩, hE⟩, hsB⟩, hr⟩, hcn⟩, hqB⟩, -⟩, -⟩, hk⟩ := h
  refine ⟨hn, hid, hE, hsB, hr, hcn, hqB, fun k hk' => ?_⟩
  obtain ⟨h1, h2⟩ := hk k hk'
  exact ⟨h1, h2⟩

/-! ## Proof: `G` annihilates the integrand -/

theorem bEval_bPow (z : ℂ) (p : List PQ) : ∀ k, bEval z (bPow p k) = bEval z p ^ k
  | 0 => by simp [bPow, bEval, ← polyHom_apply]
  | k + 1 => by rw [bPow, bEval_mul, bEval_bPow z p k, pow_succ]

theorem bEval_foldr (z : ℂ) (T : ℕ → List PQ) :
    ∀ L : List ℕ, bEval z (L.foldr (fun k acc => bAdd (T k) acc) []) = (L.map fun k => bEval z (T k)).sum
  | [] => by simp [bEval]
  | k :: L => by rw [List.foldr_cons, bEval_add, bEval_foldr z T L, List.map_cons, List.sum_cons]

theorem list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem bEval_endLhs (z : ℂ) (inp : AlgInput) (G : List PQ) :
    bEval z (endLhs inp G) = ∑ k ∈ Finset.range (G.length - 1 + 1),
      Polynomial.C (polyFn (G.getD k 0) z * polyFn inp.den z ^ (G.length - 1 - k)) * bEval z inp.num ^ k := by
  rw [endLhs, bEval_foldr, list_range_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bEval_scale, bEval_bPow, ← polyHom_apply, ← polyHom_apply, ← polyHom_apply, map_mul, map_pow]

/-- The integrand at a point `z` and a value `u` of `y`. -/
theorem gFn_eq_eval (inp : AlgInput) (Y : ℂ → ℂ) (z : ℂ) :
    gFn inp Y z = (bEval z inp.num).eval (Y z) / polyFn inp.den z := by
  rw [gFn, bEval_eq_sum, Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **Annihilation.** Where `den ≠ 0`, at every root `u` of the fibre, `Σ cₖ(z)·fᵏ = 0` for `f = num(u)/den`. -/
theorem annihilates {inp : AlgInput} {E : PQ} {c : Cell} {w : EndCert} (hf : EndFacts inp E c w) {z : ℂ}
    (hd : polyFn inp.den z ≠ 0) {u : ℂ} (hu : (fibreC inp.C z).eval u = 0) :
    ∑ k ∈ Finset.range (w.G.length - 1 + 1),
      polyFn (w.G.getD k 0) z * ((bEval z inp.num).eval u / polyFn inp.den z) ^ k = 0 := by
  have h0 : bEval z (bAdd (endLhs inp w.G) (bScale (-1) (bMul w.H (curveList inp.C)))) = 0 :=
    bEval_of_allZero z _ (List.all_eq_true.2 fun x hx => by simp [hf.ident x hx])
  rw [bEval_add, bEval_scale, bEval_mul, bEval_curveList, ← polyHom_apply, map_neg, map_one] at h0
  have h1 : (bEval z (endLhs inp w.G)).eval u = 0 := by
    have := congrArg (Polynomial.eval u) h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero, hu, mul_zero,
      add_zero] at this
    exact this
  rw [bEval_endLhs, Polynomial.eval_finsetSum] at h1
  set n := w.G.length - 1
  set D := polyFn inp.den z
  set N := (bEval z inp.num).eval u
  have hD : D ^ n ≠ 0 := pow_ne_zero _ hd
  have : ∑ k ∈ Finset.range (n + 1), polyFn (w.G.getD k 0) z * (N / D) ^ k
      = (∑ k ∈ Finset.range (n + 1), polyFn (w.G.getD k 0) z * D ^ (n - k) * N ^ k) / D ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [div_pow]
    field_simp
    rw [mul_assoc _ (D ^ k), ← pow_add, Nat.add_sub_cancel' hk']
  rw [this]
  have h2 : ∑ k ∈ Finset.range (n + 1), polyFn (w.G.getD k 0) z * D ^ (n - k) * N ^ k = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [N]
  rw [h2, zero_div]

/-! ## Proof: the endpoint is a simple root of `s`, and `q` does not vanish there -/

theorem toR_mul' (p q : PQ) : toR (p * q) = toR p * toR q := by
  simp [toR, Polynomial.map_mul]

theorem toR_add' (p q : PQ) : toR (p + q) = toR p + toR q := by
  rw [toR, toR, toR, ← CPolynomial.toPolyRingHom_apply, map_add, Polynomial.map_add]; rfl

theorem toR_one' : toR (1 : PQ) = 1 := by
  rw [toR, ← CPolynomial.toPolyRingHom_apply, map_one, Polynomial.map_one]

theorem toR_pow' (p : PQ) (k : ℕ) : toR (p ^ k) = toR p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, toR_one']
  | succ k ih => rw [pow_succ, toR_mul', ih, pow_succ]

theorem ac4Gaps_E {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) :
    E ≠ 0 ∧ gs = gapsOf (isolate E) := by
  unfold ac4Gaps at hw
  cases hD : checkSep inp.C w with
  | none => simp [hD] at hw
  | some D =>
    rw [hD] at hw
    change (if (D * inp.den == 0) = true then none else some (D * inp.den, gapsOf (isolate (D * inp.den)))) =
      some (E, gs) at hw
    split_ifs at hw with hE0
    cases hw
    exact ⟨fun h => by simp [h] at hE0, rfl⟩

theorem endCell_mem {cs : List Cell} {g : Gap} (hg : g ∈ gapsOf cs) {c : Cell}
    (hc : g.lo = some c ∨ g.hi = some c) : c ∈ cs := by
  cases cs with
  | nil => simp [gapsOf] at hg; subst hg; simp at hc
  | cons c₀ cs =>
    rcases mem_gapsOf.1 hg with h | ⟨p, hp, h⟩ | h <;> subst h
    · simp at hc; subst hc; exact List.mem_cons_self
    · rcases hc with hc | hc <;> simp at hc <;> subst hc
      · exact (List.of_mem_zip hp).1
      · exact List.mem_cons_of_mem _ (List.of_mem_zip hp).2
    · simp at hc; subst hc; exact List.getLast_mem _

theorem end_root {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) {c : Cell} (hc : g.lo = some c ∨ g.hi = some c) {cert : EndCert}
    (hf : EndFacts inp E c cert) :
    (toR cert.s).eval (cellRoot E c) = 0 ∧ (derivative (toR cert.s)).eval (cellRoot E c) ≠ 0 ∧
      (toR cert.q).eval (cellRoot E c) ≠ 0 := by
  obtain ⟨hE0, rfl⟩ := ac4Gaps_E hw
  have hcm := endCell_mem hg hc
  -- a root of `s` in the cell
  have hx : ∃ x ∈ c.set, (toR cert.s).eval x = 0 := by
    have hr := hf.root
    cases c with
    | pt r =>
      refine ⟨r, rfl, ?_⟩
      simp only [rootInCell, beq_iff_eq] at hr
      rw [toR_eval, hr]; simp
    | ivl l u =>
      simp only [rootInCell, decide_eq_true_eq] at hr
      obtain ⟨-, -, hcf⟩ := cell_facts hE0 hcm
      have hlu : ((l : ℚ) : ℝ) < u := by
        rcases hcf with ⟨r, hr', -⟩ | ⟨h1, h2, -⟩
        · cases hr'
        · exact h1.trans h2
      have hcont : ContinuousOn (fun x => (toR cert.s).eval x) (Icc (l : ℝ) u) :=
        (Polynomial.continuous _).continuousOn
      have hl := toR_eval cert.s l
      have hu := toR_eval cert.s u
      rcases mul_neg_iff.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hlu.le hcont
          (show (0 : ℝ) ∈ Ioo ((toR cert.s).eval (u : ℝ)) ((toR cert.s).eval (l : ℝ)) by
            rw [hl, hu]; exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩)
        exact ⟨x, hx, hx0⟩
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hlu.le hcont
          (show (0 : ℝ) ∈ Ioo ((toR cert.s).eval (l : ℝ)) ((toR cert.s).eval (u : ℝ)) by
            rw [hl, hu]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
        exact ⟨x, hx, hx0⟩
  obtain ⟨x, hxc, hx0⟩ := hx
  have hEx : (toR E).eval x = 0 := by rw [hf.hE, toR_mul', Polynomial.eval_mul, hx0, zero_mul]
  have hxa := cellRoot_unique hE0 hcm hxc hEx
  rw [← hxa]
  refine ⟨hx0, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun P => (toR P).eval x) hf.sB
    simp only [toR_add', toR_mul', toR_derivative, toR_one', Polynomial.eval_add, Polynomial.eval_mul, hx0, h,
      mul_zero, add_zero, Polynomial.eval_one] at this
    exact zero_ne_one this
  · have := congrArg (fun P => (toR P).eval x) hf.qB
    simp only [toR_add', toR_mul', toR_one', Polynomial.eval_add, Polynomial.eval_mul, hx0, h, mul_zero,
      add_zero, Polynomial.eval_one] at this
    exact zero_ne_one this

/-! ## Proof: bounds near the endpoint -/

theorem near_simple_root {p : ℝ[X]} {a : ℝ} (h0 : p.eval a = 0) (h1 : (derivative p).eval a ≠ 0) :
    ∃ δ > 0, ∃ m > 0, ∃ M ≥ 0, ∀ t, |t - a| < δ → m * |t - a| ≤ |p.eval t| ∧ |p.eval t| ≤ M * |t - a| := by
  set r := p /ₘ (Polynomial.X - Polynomial.C a)
  have hp : (Polynomial.X - Polynomial.C a) * r = p := Polynomial.mul_divByMonic_eq_iff_isRoot.2 h0
  have hra : r.eval a ≠ 0 := by
    have : (derivative p).eval a = r.eval a := by
      rw [← hp, derivative_mul]; simp
    rwa [← this]
  have hrp : 0 < |r.eval a| := abs_pos.2 hra
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (r.continuous.continuousAt (x := a)) (|r.eval a| / 2)
    (by linarith)
  refine ⟨δ, hδ, |r.eval a| / 2, by linarith, 3 * |r.eval a| / 2, by positivity, fun t ht => ?_⟩
  have hd : |r.eval t - r.eval a| < |r.eval a| / 2 := by
    have := hball (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this
  have hpt : p.eval t = (t - a) * r.eval t := by rw [← hp]; simp
  have hlo : |r.eval a| / 2 ≤ |r.eval t| := by
    have := abs_sub_abs_le_abs_sub (r.eval a) (r.eval t); rw [abs_sub_comm] at hd; linarith
  have hhi : |r.eval t| ≤ 3 * |r.eval a| / 2 := by
    have := abs_sub_abs_le_abs_sub (r.eval t) (r.eval a); linarith
  rw [hpt, abs_mul]
  constructor
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
  · rw [mul_comm (3 * |r.eval a| / 2)]; exact mul_le_mul_of_nonneg_left hhi (abs_nonneg _)

theorem near_nonzero {q : ℝ[X]} {a : ℝ} (h : q.eval a ≠ 0) :
    ∃ δ > 0, ∀ t, |t - a| < δ → |q.eval a| / 2 ≤ |q.eval t| := by
  have hp : 0 < |q.eval a| := abs_pos.2 h
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (q.continuous.continuousAt (x := a)) (|q.eval a| / 2)
    (by linarith)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hd : |q.eval t - q.eval a| < |q.eval a| / 2 := by
    have := hball (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this
  have := abs_sub_abs_le_abs_sub (q.eval a) (q.eval t); rw [abs_sub_comm] at hd; linarith

theorem bounded_near (q : ℝ[X]) (a : ℝ) : ∃ B ≥ 0, ∀ t, |t - a| < 1 → |q.eval t| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a - 1) (b := a + 1)).exists_bound_of_continuousOn
    q.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht => ?_⟩
  have := hB t ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem getD_last (L : List PQ) (h : L ≠ []) : L.getD (L.length - 1) 0 = L.getLastD 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some, List.getD_eq_getElem _ _
    (by have := List.length_pos_of_ne_nil h; omega), List.getLast_eq_getElem]

theorem polyFn_toR (S : PQ) (t : ℝ) : polyFn S t = (((toR S).eval t : ℝ) : ℂ) := polyFn_real S t

/-! ## EP-W. `checkEnd`'s soundness (for sign-off) -/

/-- **EP-W.** If `checkEnd` accepts at one of a gap's end cells, then near that endpoint `a` (inside the gap) the
integrand, read at **any** root of the fibre, is bounded by `K·|t − a|^(−α)` with `α < 1`. -/
theorem checkEnd_bound {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) {c : Cell} (hc : g.lo = some c ∨ g.hi = some c) {cert : EndCert}
    (hce : checkEnd inp E c cert = true) :
    ∃ δ > 0, ∃ K α : ℝ, α < 1 ∧ ∀ Y : ℂ → ℂ, ∀ t ∈ g.set E, |t - cellRoot E c| < δ →
      (fibreC inp.C t).IsRoot (Y t) → ‖gFn inp Y t‖ ≤ K * |t - cellRoot E c| ^ (-α) := by
  have hf := checkEnd_facts hce
  obtain ⟨hs0, hs1, hq0⟩ := end_root hw hg hc hf
  set a := cellRoot E c with ha
  obtain ⟨δs, hδs, m, hm, Ms, hMs, hsb⟩ := near_simple_root hs0 hs1
  obtain ⟨δq, hδq, hqb⟩ := near_nonzero hq0
  set n := cert.G.length - 1 with hn
  have hn1 : 1 ≤ n := hf.n1
  have hB : ∀ k, ∃ B ≥ 0, ∀ t, |t - a| < 1 → |(toR (cert.qs.getD k 0)).eval t| ≤ B :=
    fun k => bounded_near _ a
  choose Bf hBf0 hBf using hB
  set mq := |(toR cert.q).eval a| / 2 with hmqdef
  have hmq : 0 < mq := by have := abs_pos.2 hq0; positivity
  set C : ℕ → ℝ := fun k => (Ms ^ (cert.j.getD k 0) * Bf k) / (m ^ cert.d * mq) with hCdef
  have hC0 : ∀ k, 0 ≤ C k := fun k => by have := hBf0 k; positivity
  set Kc : ℝ := 1 + ∑ k ∈ Finset.range n, C k with hKcdef
  have hCK : ∀ k < n, C k ≤ Kc := fun k hk => by
    have := Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 hk); linarith
  have hKc1 : 1 ≤ Kc := by have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range n) => hC0 i); linarith
  set α : ℝ := 1 - 1 / n with hαdef
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  refine ⟨min (min δs δq) 1, by positivity, 2 * Kc, α, by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith, ?_⟩
  intro Y t ht hδ hroot
  have htδs : |t - a| < δs := lt_of_lt_of_le hδ ((min_le_left _ _).trans (min_le_left _ _))
  have htδq : |t - a| < δq := lt_of_lt_of_le hδ ((min_le_left _ _).trans (min_le_right _ _))
  have ht1 : |t - a| < 1 := lt_of_lt_of_le hδ (min_le_right _ _)
  have hta : t ≠ a := by
    rintro rfl
    rcases hc with h | h
    · exact lt_irrefl _ (ht.1 c h)
    · exact lt_irrefl _ (ht.2 c h)
  set ρ := |t - a| with hρdef
  have hρ : 0 < ρ := abs_pos.2 (sub_ne_zero.2 hta)
  obtain ⟨-, -, -, -, hden⟩ := ac4Gaps_gap hw hg
  have hann := annihilates hf (hden t ht) (u := Y t) hroot
  rw [← gFn_eq_eval] at hann
  set cf : ℕ → ℂ := fun k => polyFn (cert.G.getD k 0) t with hcf
  have hGne : cert.G ≠ [] := by
    intro h; have := hf.n1; rw [h] at this; simp at this
  have hst := hsb t htδs
  have hqt := hqb t htδq
  have hcn : cf n = ((((toR cert.s).eval t) ^ cert.d * (toR cert.q).eval t : ℝ) : ℂ) := by
    simp only [hcf, hn]
    rw [getD_last _ hGne, hf.cn, polyFn_toR, toR_mul', toR_pow', Polynomial.eval_mul, Polynomial.eval_pow]
  have hsabs : 0 < |(toR cert.s).eval t| := lt_of_lt_of_le (by positivity) hst.1
  have hqabs : 0 < |(toR cert.q).eval t| := lt_of_lt_of_le hmq hqt
  have hcn0 : cf n ≠ 0 := by
    rw [hcn, Complex.ofReal_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (abs_pos.1 hsabs)) (abs_pos.1 hqabs)
  have hMnn : 0 ≤ Kc * ρ ^ (-α) := by positivity
  have hck : ∀ k < n, ‖cf k / cf n‖ ≤ (Kc * ρ ^ (-α)) ^ (n - k) := by
    intro k hk
    obtain ⟨hGk, hor⟩ := hf.ck k hk
    rcases hor with h0 | hlt
    · have : cf k = 0 := by simp only [hcf, h0]; rw [polyFn_toR]; simp [toR]
      rw [this, zero_div, norm_zero]; positivity
    · set j := cert.j.getD k 0
      have hck' : cf k = ((((toR cert.s).eval t) ^ j * (toR (cert.qs.getD k 0)).eval t : ℝ) : ℂ) := by
        simp only [hcf]
        rw [hGk, polyFn_toR, toR_mul', toR_pow', Polynomial.eval_mul, Polynomial.eval_pow]
      rw [hck', hcn, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        abs_pow, abs_pow]
      have hnum : |(toR cert.s).eval t| ^ j * |(toR (cert.qs.getD k 0)).eval t| ≤ (Ms * ρ) ^ j * Bf k :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hst.2 j) (hBf k t ht1) (abs_nonneg _) (by positivity)
      have hden' : (m * ρ) ^ cert.d * mq ≤ |(toR cert.s).eval t| ^ cert.d * |(toR cert.q).eval t| :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hst.1 _) hqt hmq.le (by positivity)
      have h1 : |(toR cert.s).eval t| ^ j * |(toR (cert.qs.getD k 0)).eval t| /
          (|(toR cert.s).eval t| ^ cert.d * |(toR cert.q).eval t|) ≤ (Ms * ρ) ^ j * Bf k / ((m * ρ) ^ cert.d * mq) :=
        div_le_div₀ (by have := hBf0 k; positivity) hnum (by positivity) hden'
      have h2 : (Ms * ρ) ^ j * Bf k / ((m * ρ) ^ cert.d * mq) = C k * (ρ ^ (j : ℝ) / ρ ^ (cert.d : ℝ)) := by
        rw [Real.rpow_natCast, Real.rpow_natCast, hCdef]
        field_simp
        ring
      have hexp : -α * ((n - k : ℕ) : ℝ) ≤ (j : ℝ) - cert.d := by
        have hlt' : (cert.d : ℝ) + 1 ≤ j + ((n - k : ℕ) : ℝ) := by
          have : cert.d + 1 ≤ j + (n - k) := hlt
          exact_mod_cast this
        have hnk : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
        have : ((n - k : ℕ) : ℝ) / n ≤ 1 := (div_le_one hnpos).2 hnk
        have he : -α * ((n - k : ℕ) : ℝ) = -((n - k : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) / n := by
          rw [hαdef]; field_simp; ring
        rw [he]; linarith
      have h3 : ρ ^ (j : ℝ) / ρ ^ (cert.d : ℝ) ≤ ρ ^ (-α * ((n - k : ℕ) : ℝ)) := by
        rw [← Real.rpow_sub hρ]
        exact Real.rpow_le_rpow_of_exponent_ge hρ ht1.le hexp
      have h4 : (Kc * ρ ^ (-α)) ^ (n - k) = Kc ^ (n - k) * ρ ^ (-α * ((n - k : ℕ) : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hρ.le, Real.rpow_natCast]
      rw [h4]
      refine h1.trans (h2.le.trans (mul_le_mul ((hCK k hk).trans (le_self_pow₀ hKc1 (by omega))) h3
        (by positivity) (by positivity)))
  have := fujiwara cf hcn0 hMnn hck hann
  calc ‖gFn inp Y t‖ ≤ 2 * (Kc * ρ ^ (-α)) := this
    _ = 2 * Kc * ρ ^ (-α) := by ring

/-! ## Proof: the endpoint statements on a set, the gap's shape, the bounds along a branch -/

section Gen2
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exists_gt_mem {J : Set ℝ} (hJo : IsOpen J) {t : ℝ} (ht : t ∈ J) : ∃ t' ∈ J, t < t' := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJo t ht
  exact ⟨t + ε / 2, hb (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith), by linarith⟩

theorem exists_lt_mem {J : Set ℝ} (hJo : IsOpen J) {t : ℝ} (ht : t ∈ J) : ∃ t' ∈ J, t' < t := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJo t ht
  exact ⟨t - ε / 2, hb (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith), by linarith⟩

/-- EP-G and EP-B on a set whose left end is `a`. -/
theorem endpoint_left_set {F f : ℝ → V} {J : Set ℝ} {a : ℝ} (hJo : IsOpen J) (hJa : ∀ t ∈ J, a < t)
    (hJc : ∀ t ∈ J, ∀ s, a < s → s ≤ t → s ∈ J) (hne : J.Nonempty) (hfc : ContinuousOn f J)
    (hF : ∀ t ∈ J, HasDerivAt F (f t) t) {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1)
    (hb : ∀ t ∈ J, t - a < δ → ‖f t‖ ≤ K * (t - a) ^ (-α)) :
    ∃ L, Tendsto F (𝓝[>] a) (𝓝 L) ∧ ∀ t ∈ J, ∫ s in a..t, f s = F t - L := by
  have key : ∀ t ∈ J, ∃ L, Tendsto F (𝓝[>] a) (𝓝 L) ∧ ∫ s in a..t, f s = F t - L := by
    intro t ht
    obtain ⟨t', ht', htt'⟩ := exists_gt_mem hJo ht
    have hsub : Ioo a t' ⊆ J := fun s hs => hJc t' ht' s hs.1 hs.2.le
    have hat' : a < t' := hJa t' ht'
    have hi := integrable_left_of_bound hat' (hfc.mono hsub) hδ hα fun s hs h => hb s (hsub hs) h
    obtain ⟨L, hL, hint⟩ := limit_left_of_integrable hat' (fun s hs => hF s (hsub hs)) hi
    exact ⟨L, hL, hint t ⟨hJa t ht, htt'⟩⟩
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨L, hL, -⟩ := key t₀ ht₀
  refine ⟨L, hL, fun t ht => ?_⟩
  obtain ⟨L', hL', h⟩ := key t ht
  rw [h, tendsto_nhds_unique hL' hL]

/-- EP-G′ and EP-B′ on a set whose right end is `b`. -/
theorem endpoint_right_set {F f : ℝ → V} {J : Set ℝ} {b : ℝ} (hJo : IsOpen J) (hJb : ∀ t ∈ J, t < b)
    (hJc : ∀ t ∈ J, ∀ s, t ≤ s → s < b → s ∈ J) (hne : J.Nonempty) (hfc : ContinuousOn f J)
    (hF : ∀ t ∈ J, HasDerivAt F (f t) t) {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1)
    (hb : ∀ t ∈ J, b - t < δ → ‖f t‖ ≤ K * (b - t) ^ (-α)) :
    ∃ L, Tendsto F (𝓝[<] b) (𝓝 L) ∧ ∀ t ∈ J, ∫ s in t..b, f s = L - F t := by
  have key : ∀ t ∈ J, ∃ L, Tendsto F (𝓝[<] b) (𝓝 L) ∧ ∫ s in t..b, f s = L - F t := by
    intro t ht
    obtain ⟨t', ht', htt'⟩ := exists_lt_mem hJo ht
    have hsub : Ioo t' b ⊆ J := fun s hs => hJc t' ht' s hs.1.le hs.2
    have hat' : t' < b := hJb t' ht'
    have hi := integrable_right_of_bound hat' (hfc.mono hsub) hδ hα fun s hs h => hb s (hsub hs) h
    obtain ⟨L, hL, hint⟩ := limit_right_of_integrable hat' (fun s hs => hF s (hsub hs)) hi
    exact ⟨L, hL, hint t ⟨htt', hJb t ht⟩⟩
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨L, hL, -⟩ := key t₀ ht₀
  refine ⟨L, hL, fun t ht => ?_⟩
  obtain ⟨L', hL', h⟩ := key t ht
  rw [h, tendsto_nhds_unique hL' hL]

end Gen2

theorem gap_left_shape {E : PQ} {g : Gap} {cl : Cell} (hlo : g.lo = some cl) :
    (∀ t ∈ g.set E, cellRoot E cl < t) ∧ (∀ t ∈ g.set E, ∀ s, cellRoot E cl < s → s ≤ t → s ∈ g.set E) := by
  refine ⟨fun t ht => ht.1 cl hlo, fun t ht s hs hst => ⟨fun a ha => ?_, fun b hb => lt_of_le_of_lt hst (ht.2 b hb)⟩⟩
  rw [hlo] at ha; cases ha; exact hs

theorem gap_right_shape {E : PQ} {g : Gap} {cr : Cell} (hhi : g.hi = some cr) :
    (∀ t ∈ g.set E, t < cellRoot E cr) ∧ (∀ t ∈ g.set E, ∀ s, t ≤ s → s < cellRoot E cr → s ∈ g.set E) := by
  refine ⟨fun t ht => ht.2 cr hhi, fun t ht s hts hs => ⟨fun a ha => lt_of_lt_of_le (ht.1 a ha) hts, fun b hb => ?_⟩⟩
  rw [hhi] at hb; cases hb; exact hs

/-- `Re gFn` along a branch is continuous on the gap. -/
theorem gFn_re_cont {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) :
    ContinuousOn (fun t : ℝ => (gFn inp Y t).re) (g.set E) := by
  obtain ⟨-, -, -, -, hden⟩ := ac4Gaps_gap hw hg
  intro t ht
  exact (Complex.continuous_re.continuousAt.comp ((gFn_analytic inp (hY t ht).1 (hden t ht)).continuousAt.comp
    Complex.continuous_ofReal.continuousAt)).continuousWithinAt

/-- EP-W's bound for `Re gFn` along a branch, near the left endpoint. -/
theorem bound_left {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert}
    (hce : checkEnd inp E cl cert = true) :
    ∃ δ > 0, ∃ K α : ℝ, α < 1 ∧ ∀ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y →
      ∀ t ∈ g.set E, t - cellRoot E cl < δ → ‖(gFn inp Y t).re‖ ≤ K * (t - cellRoot E cl) ^ (-α) := by
  obtain ⟨δ, hδ, K, α, hα, hb⟩ := checkEnd_bound hw hg (Or.inl hlo) hce
  refine ⟨δ, hδ, K, α, hα, fun Y hY t ht htd => ?_⟩
  have hpos := (gap_left_shape (E := E) hlo).1 t ht
  have habs : |t - cellRoot E cl| = t - cellRoot E cl := abs_of_pos (by linarith)
  have := hb Y t ht (by rw [habs]; exact htd) (hY t ht).2.self_of_nhds
  rw [habs] at this
  exact (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm _).trans this

/-- EP-W's bound near the right endpoint. -/
theorem bound_right {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert}
    (hce : checkEnd inp E cr cert = true) :
    ∃ δ > 0, ∃ K α : ℝ, α < 1 ∧ ∀ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y →
      ∀ t ∈ g.set E, cellRoot E cr - t < δ → ‖(gFn inp Y t).re‖ ≤ K * (cellRoot E cr - t) ^ (-α) := by
  obtain ⟨δ, hδ, K, α, hα, hb⟩ := checkEnd_bound hw hg (Or.inr hhi) hce
  refine ⟨δ, hδ, K, α, hα, fun Y hY t ht htd => ?_⟩
  have hpos := (gap_right_shape (E := E) hhi).1 t ht
  have habs : |t - cellRoot E cr| = cellRoot E cr - t := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have := hb Y t ht (by rw [habs]; exact htd) (hY t ht).2.self_of_nhds
  rw [habs] at this
  exact (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm _).trans this

/-! ## EP-A. `integrateMC`'s real reading at an endpoint (for sign-off) -/

/-- **EP-A (left endpoint).** AC4-MCR's real antiderivative has a limit at the gap's left endpoint, and every
integral from it is the difference. -/
theorem endpoint_left_MC {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ))
    {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert} (hce : checkEnd inp E cl cert = true) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, (gFn inp Y s).re = F t - L := by
  obtain ⟨Y, hY, hYs, hre, F, hF, -⟩ := real_interval_gap_MC hv a h hw hg hc
  obtain ⟨ho, -, hs, -, -⟩ := ac4Gaps_gap hw hg
  obtain ⟨δ, hδ, K, α, hα, hb⟩ := bound_left hw hg hlo hce
  obtain ⟨hJa, hJc⟩ := gap_left_shape (E := E) hlo
  exact ⟨Y, hY, hYs, hre, F, fun t ht => (hF t ht).1, endpoint_left_set ho hJa hJc ⟨_, hs⟩
    (gFn_re_cont hw hg hY) (fun t ht => (hF t ht).1) hδ hα (hb Y hY)⟩

/-- **EP-A′ (right endpoint).** -/
theorem endpoint_right_MC {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ))
    {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert} (hce : checkEnd inp E cr cert = true) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), (gFn inp Y s).re = L - F t := by
  obtain ⟨Y, hY, hYs, hre, F, hF, -⟩ := real_interval_gap_MC hv a h hw hg hc
  obtain ⟨ho, -, hs, -, -⟩ := ac4Gaps_gap hw hg
  obtain ⟨δ, hδ, K, α, hα, hb⟩ := bound_right hw hg hhi hce
  obtain ⟨hJb, hJc⟩ := gap_right_shape (E := E) hhi
  exact ⟨Y, hY, hYs, hre, F, fun t ht => (hF t ht).1, endpoint_right_set ho hJb hJc ⟨_, hs⟩
    (gFn_re_cont hw hg hY) (fun t ht => (hF t ht).1) hδ hα (hb Y hY)⟩

/-- The user's integrand along form 3's branch. -/
theorem form3_user {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ ∀ t ∈ g.set E, realValAt t e = (gFn inp Y t).re := by
  obtain ⟨-, hn, hC⟩ := form3_facts hi hs
  obtain ⟨hapos, Y, hY, -, hYeq⟩ := form3_branch hn hC hw hg hpos
  exact ⟨Y, hY, fun t ht => (form3_value hp hi hs hw hg hapos hYeq t ht (hd t ht)).symm⟩

/-! ## EP-U3. The user's integrand (form 3), any antiderivative (for sign-off) -/

/-- **EP-U3 (left endpoint).** For a form-3 input (`p(x)^(k/n)`, `p > 0` on the gap) defined on the whole gap, and
**any** antiderivative `F` of the user's integrand there (from any route's reading): `F` has a limit at the left
endpoint, and every integral of the user's integrand from it is the difference. -/
theorem endpoint_left_form3 {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t)
    {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert} (hce : checkEnd inp E cl cert = true)
    {F : ℝ → ℝ} (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t e) t) :
    ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, realValAt s e = F t - L := by
  obtain ⟨Y, hY, hval⟩ := form3_user hp hi hs hw hg hpos hd
  obtain ⟨ho, -, hsm, -, -⟩ := ac4Gaps_gap hw hg
  obtain ⟨δ, hδ, K, α, hα, hb⟩ := bound_left hw hg hlo hce
  obtain ⟨hJa, hJc⟩ := gap_left_shape (E := E) hlo
  refine endpoint_left_set (K := K) ho hJa hJc ⟨_, hsm⟩ ((gFn_re_cont hw hg hY).congr fun t ht => hval t ht) hF hδ
    hα fun t ht htd => ?_
  rw [hval t ht]; exact hb Y hY t ht htd

/-- **EP-U3′ (right endpoint).** -/
theorem endpoint_right_form3 {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t)
    {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert} (hce : checkEnd inp E cr cert = true)
    {F : ℝ → ℝ} (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t e) t) :
    ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), realValAt s e = L - F t := by
  obtain ⟨Y, hY, hval⟩ := form3_user hp hi hs hw hg hpos hd
  obtain ⟨ho, -, hsm, -, -⟩ := ac4Gaps_gap hw hg
  obtain ⟨δ, hδ, K, α, hα, hb⟩ := bound_right hw hg hhi hce
  obtain ⟨hJb, hJc⟩ := gap_right_shape (E := E) hhi
  refine endpoint_right_set (K := K) ho hJb hJc ⟨_, hsm⟩ ((gFn_re_cont hw hg hY).congr fun t ht => hval t ht) hF hδ
    hα fun t ht htd => ?_
  rw [hval t ht]; exact hb Y hY t ht htd

end Risch.Analytic.AC4.EP

