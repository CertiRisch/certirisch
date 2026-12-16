import Risch.Analytic.HypAlong

/-!
# ADR 0069 stage A6e-1: tests

* D-L: `jumpLF_nil`, `jumpLF_one`, `exclLF_id`, `exclLF_pole`, `exclLF_none`; control `exclLF_zero_term`.
* D-F, D-HB: `lvlFn_one`, `hypAlong_one`, `hypAlong_zero_false`.
* A6e-C closed forms: `arctan_formB` (`1/(1 + z²) = (i/2)/(z + i) − (i/2)/(z − i)` on `ℝ`, nothing excluded, the
  lattice contains `2πi·(i/2) = −π`), `inv_formB` (`1/z` on `(0, ∞)`, lattice contains `2πi`), and
  `log_cancel_formB` (`log z − log z` on `ℝ`: `0` is excluded and the core still holds).
* A6e-CE: `contLogLF_id` (continuous logarithms of `z` off `0`).
-/

open Filter Topology

noncomputable section

namespace Adr69A6e1Test

open Risch Risch.Analytic Risch.Analytic.A6e

/-! ## D-L -/

/-- D-LΛ with no terms is `⊥`: jumps are claimed only where logs exist. -/
theorem jumpLF_nil : jumpLF [] = ⊥ := by
  rw [jumpLF, AddSubgroup.closure_eq_bot_iff]
  rintro w ⟨cu, hcu, -⟩
  simp at hcu

/-- D-LΛ is not everything: with one term `(c, U)` it contains `2πi·c`. -/
theorem jumpLF_one (c : ℂ) (U : ℂ → ℂ) : 2 * Real.pi * Complex.I * c ∈ jumpLF [(c, U)] :=
  AddSubgroup.subset_closure ⟨(c, U), by simp, rfl⟩

/-- D-LZ is not empty in general: `log z` excludes `0`. -/
theorem exclLF_id : (0 : ℝ) ∈ exclLF 0 [(1, id)] (Set.Ioo (-1) 1) :=
  ⟨by norm_num, Or.inr ⟨(1, id), by simp, Or.inr (by simp)⟩⟩

/-- D-LZ excludes poles of `V`: `1/z` excludes `0` with no log terms. -/
theorem exclLF_pole : (0 : ℝ) ∈ exclLF (fun z => z⁻¹) [] (Set.Ioo (-1) 1) := by
  refine ⟨by norm_num, Or.inl fun h => ?_⟩
  have h0 : (((0 : ℝ) : ℂ)) = 0 := by simp
  rw [h0] at h
  have hc : ContinuousAt (fun z : ℂ => z * z⁻¹) 0 := continuousAt_id.mul h.continuousAt
  have h1 : Tendsto (fun z : ℂ => z * z⁻¹) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (mul_inv_cancel₀ hz).symm)
  have := tendsto_nhds_unique h1 (hc.tendsto.mono_left nhdsWithin_le_nhds)
  simp at this

/-- D-LZ with no terms and an entire `V` is empty: nothing is excluded without a reason. -/
theorem exclLF_none (J : Set ℝ) : exclLF (fun z => z) [] J = ∅ := by
  ext t
  simp only [exclLF, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, List.not_mem_nil,
    false_and, exists_false, or_false, not_not]
  intro _
  exact analyticAt_id

/-- **Control (A6e-H's `hnz`, A6e-C's `order ≠ ⊤`).** A log argument that vanishes identically excludes every point:
the excluded set is all of `J`, so it is not discrete in a nonempty open `J`. -/
theorem exclLF_zero_term (J : Set ℝ) : exclLF 0 [(1, fun _ => 0)] J = J := by
  ext t
  refine ⟨fun h => h.1, fun ht => ⟨ht, Or.inr ⟨(1, fun _ => 0), by simp, Or.inr rfl⟩⟩⟩

/-! ## D-F, D-HB -/

/-- D-F0 on `1`. -/
theorem lvlFn_one : lvlFn 1 = fun _ => 1 := by
  funext z
  have h1 : ((show Frac ℚ from (1 : Lvl 0)).1).toRatFunc = 1 := Frac.toRF_one
  simp only [lvlFn, AC1.ratFnC, AC1.polyQ, h1, RatFunc.num_one, RatFunc.denom_one]
  simp

/-- D-HB holds for `P = 1`, `Y = 1` on all of `ℝ`. -/
theorem hypAlong_one : HypAlong 1 Set.univ (fun _ => 1) := fun t _ =>
  ⟨analyticAt_const, Eventually.of_forall fun z => by rw [lvlFn_one]; ring⟩

/-- D-HB fails for `Y = 0` when `P = 1`: a branch must square to `P`. -/
theorem hypAlong_zero_false : ¬ HypAlong 1 Set.univ (fun _ => 0) := fun h => by
  obtain ⟨-, hz⟩ := h 0 trivial
  obtain ⟨z, hz⟩ := hz.exists
  rw [lvlFn_one] at hz
  norm_num at hz

/-! ## A6e-C on closed forms -/

theorem logDeriv_add_const (a z : ℂ) : logDeriv (fun w => w + a) z = (z + a)⁻¹ := by
  rw [logDeriv_apply, deriv_add_const, deriv_id'', one_div]

/-- The terms of `1/(1 + z²)`: `(i/2)·log(z + i) − (i/2)·log(z − i)`. -/
def Tat : LTerms := [(Complex.I / 2, fun w => w + Complex.I), (-(Complex.I / 2), fun w => w + -Complex.I)]

theorem Tat_mero : ∀ cu ∈ Tat, ∀ t : ℝ, MeromorphicAt cu.2 t ∧ meromorphicOrderAt cu.2 t ≠ ⊤ := by
  intro cu hcu t
  simp only [Tat, List.mem_cons, List.not_mem_nil, or_false] at hcu
  have key : ∀ a : ℂ, MeromorphicAt (fun w => w + a) t ∧ meromorphicOrderAt (fun w => w + a) t ≠ ⊤ := fun a => by
    have hA : AnalyticAt ℂ (fun w : ℂ => w + a) t := by fun_prop
    refine ⟨hA.meromorphicAt, ?_⟩
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero hA.meromorphicAt]
    have : ∀ᶠ w in 𝓝[≠] (t : ℂ), w ≠ -a := by
      by_cases h : (t : ℂ) = -a
      · rw [h]; exact eventually_nhdsWithin_of_forall fun w hw => hw
      · exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne h)
    filter_upwards [this] with w hw
    intro h0; exact hw (by linear_combination h0)
  rcases hcu with rfl | rfl
  · exact key _
  · exact key _

theorem real_add_I_ne (t : ℝ) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) : (t : ℂ) + s ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rcases hs with rfl | rfl <;> simp at this

/-- **A6e-C, closed form (`1/(1 + z²)` on `ℝ`).** The core applies; nothing is excluded; the lattice contains
`2πi·(i/2) = −π` (`arctan` has no jump on `ℝ`, the log form's terms do not either). -/
theorem arctan_formB :
    FormB Set.univ (fun z => (1 + z ^ 2)⁻¹) 0 Tat ∧ exclLF 0 Tat Set.univ = ∅ ∧
      (-(Real.pi : ℂ)) ∈ jumpLF Tat := by
  refine ⟨?_, ?_, ?_⟩
  · refine logForm_along (g := fun z => (1 + z ^ 2)⁻¹) (V := 0) isOpen_univ isPreconnected_univ (fun t _ => ?_) (fun t _ => analyticAt_const.meromorphicAt)
      (fun cu hcu t _ => Tat_mero cu hcu t) (fun t _ => ?_)
    · have h : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp [sq] at this
        nlinarith [sq_nonneg t]
      exact (analyticAt_const.add ((analyticAt_id).pow 2)).inv h
    · have h1 : ∀ᶠ z in 𝓝 (t : ℂ), z + Complex.I ≠ 0 :=
        (continuous_id.add continuous_const).continuousAt.eventually_ne (real_add_I_ne t _ (Or.inl rfl))
      have h2 : ∀ᶠ z in 𝓝 (t : ℂ), z + -Complex.I ≠ 0 :=
        (continuous_id.add continuous_const).continuousAt.eventually_ne (real_add_I_ne t _ (Or.inr rfl))
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with z hz1 hz2
      have hz : (1 : ℂ) + z ^ 2 = (z + Complex.I) * (z + -Complex.I) := by
        ring_nf; rw [Complex.I_sq]; ring
      simp only [Tat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, logDeriv_add_const,
        Pi.zero_def, deriv_const, zero_add, add_zero]
      rw [hz]
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
  · ext t
    simp only [exclLF, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
    rintro (h | ⟨cu, hcu, h | h⟩)
    · exact h analyticAt_const
    · simp only [Tat, List.mem_cons, List.not_mem_nil, or_false] at hcu
      rcases hcu with rfl | rfl <;> exact h (by fun_prop)
    · simp only [Tat, List.mem_cons, List.not_mem_nil, or_false] at hcu
      rcases hcu with rfl | rfl
      · exact real_add_I_ne t _ (Or.inl rfl) h
      · exact real_add_I_ne t _ (Or.inr rfl) h
  · refine AddSubgroup.subset_closure ⟨(Complex.I / 2, fun w => w + Complex.I), by simp [Tat], ?_⟩
    ring_nf
    rw [Complex.I_sq]
    ring

/-- **A6e-C, closed form (`1/z` on `(0, ∞)`).** The core applies with `log z`; the lattice contains `2πi`. -/
theorem inv_formB : FormB (Set.Ioi 0) (fun z => z⁻¹) 0 [(1, id)] ∧ (2 * Real.pi * Complex.I : ℂ) ∈ jumpLF [(1, id)] := by
  refine ⟨logForm_along (g := fun z => z⁻¹) (V := 0) isOpen_Ioi (convex_Ioi 0).isPreconnected (fun t ht => ?_)
    (fun t _ => analyticAt_const.meromorphicAt) (fun cu hcu t ht => ?_) (fun t ht => ?_), ?_⟩
  · exact analyticAt_id.inv (show id (t : ℂ) ≠ 0 by simpa using (ne_of_gt (Set.mem_Ioi.1 ht)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu
    subst hcu
    refine ⟨analyticAt_id.meromorphicAt, ?_⟩
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero analyticAt_id.meromorphicAt]
    exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne (show id (t : ℂ) ≠ 0 by simpa using (ne_of_gt (Set.mem_Ioi.1 ht))))
  · refine eventually_nhdsWithin_of_forall fun z _ => ?_
    simp [logDeriv_apply]
  · simpa using jumpLF_one 1 id

/-- **A6e-C with an excluded point inside `J`** (`log z − log z` on `ℝ`, integrand `0`): `0` is excluded, and the
core's conclusion holds there. -/
theorem log_cancel_formB : FormB Set.univ (fun _ => 0) 0 [(1, id), (-1, id)] ∧
    (0 : ℝ) ∈ exclLF 0 [(1, id), (-1, id)] Set.univ := by
  refine ⟨logForm_along (g := fun _ => 0) (V := 0) isOpen_univ isPreconnected_univ (fun t _ => analyticAt_const)
    (fun t _ => analyticAt_const.meromorphicAt) (fun cu hcu t _ => ?_) (fun t _ => ?_), ⟨trivial, Or.inr ⟨(1, id),
      by simp, Or.inr (by simp)⟩⟩⟩
  · have hid : MeromorphicAt (id : ℂ → ℂ) t ∧ meromorphicOrderAt (id : ℂ → ℂ) t ≠ ⊤ := by
      refine ⟨analyticAt_id.meromorphicAt, ?_⟩
      rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero analyticAt_id.meromorphicAt]
      by_cases h : (t : ℂ) = 0
      · rw [h]; exact eventually_nhdsWithin_of_forall fun w hw => hw
      · exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu
    rcases hcu with rfl | rfl <;> exact hid
  · exact Eventually.of_forall fun z => by simp

/-- **A6e-CE on `log z`.** Continuous logarithms of `z` exist on `ℝ` off the excluded set. -/
theorem contLogLF_id : ∃ ℓ, ContLogLF [(1, id)] Set.univ (exclLF 0 [(1, id)] Set.univ) ℓ :=
  contLogLF_exists isOpen_univ 0 _

end Adr69A6e1Test

end
