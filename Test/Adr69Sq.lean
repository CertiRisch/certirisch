import Risch.Analytic.SqAlong

/-!
# ADR 0069 §29: tests for the sq stage

Sanity tests for §29.2's definitions, §29.4's controls (each perturbed statement shown false on a concrete
instance) and §29.5's probes. The path test (`√x/√(1−x)` on `(0, 1)`) is in `Test/Kernel/Adr69Sq.lean`.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e.SqTest

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Hyp Risch.Build Risch.G0 Risch.Sqrt Risch.Interval
  Risch.Analytic.A6e Risch.Analytic.Tau Risch.Analytic.Alg

/-- `x` at level 0. -/
abbrev xL : Lvl 0 := Lvl.x 0

/-! ## Polynomials as functions -/

theorem lvlFn_of_poly (a : Lvl 0) (p : ℚ[X]) (h : eRF a = algebraMap ℚ[X] (RatFunc ℚ) p) (z : ℂ) :
    lvlFn a z = (p.map (algebraMap ℚ ℂ)).eval z := by
  rw [lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp

theorem lvlFn_x (z : ℂ) : lvlFn xL z = z := by
  rw [lvlFn_of_poly xL Polynomial.X (by rw [eRF_x, RatFunc.algebraMap_X])]; simp

theorem lvlFn_x2 (z : ℂ) : lvlFn (xL ^ 2) z = z ^ 2 := by
  rw [lvlFn_of_poly (xL ^ 2) (Polynomial.X ^ 2) (by rw [map_pow, eRF_x, map_pow, RatFunc.algebraMap_X])]; simp

theorem lvlFn_one' (z : ℂ) : lvlFn 1 z = 1 := by
  rw [lvlFn_of_poly 1 1 (by rw [map_one, map_one])]; simp

theorem xL_ne_zero : xL ≠ 0 := fun h => RatFunc.X_ne_zero (by rw [← eRF_x]; exact (congrArg eRF h).trans (map_zero eRF))

/-! ## Two consequences of `FormB` and `FormRe` with no log terms (used by the controls) -/

/-- With no log terms, `FormB` pins `g` to `V`'s derivative wherever `V` is analytic. -/
theorem formB_nil_deriv {J : Set ℝ} {g V : ℂ → ℂ} (hB : FormB J g V []) {t : ℝ} (ht : t ∈ J)
    (hVa : AnalyticAt ℂ V t) {d : ℂ} (hd : HasDerivAt (fun s : ℝ => V s) d t) : g t = d := by
  obtain ⟨-, F, hF, hrest⟩ := hB
  have hℓ : ContLogLF [] J (exclLF V [] J) (fun _ _ => 0) := fun i hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨h1, -⟩ := hrest _ hℓ
  have htZ : t ∈ J \ exclLF V [] J := ⟨ht, fun h => by
    rcases h.2 with h | ⟨cu, hcu, -⟩
    · exact h hVa
    · simp at hcu⟩
  have hev := h1 t htZ
  have hanti : ∀ y, antiLF V [] (fun _ _ => 0) y = V y := fun y => by simp [antiLF]
  simp only [hanti] at hev
  have h2 : HasDerivAt (fun y => F y - V y) (g t - d) t := (hF t ht).sub hd
  have h3 : HasDerivAt (fun y => F y - V y) 0 t := (hasDerivAt_const t (F t - V t)).congr_of_eventuallyEq hev
  exact sub_eq_zero.1 (h2.unique h3)

/-- With no log terms, `FormRe` pins `G` to `Re V`'s derivative wherever `V` is analytic. -/
theorem formRe_nil_deriv {J : Set ℝ} {G : ℝ → ℝ} {V : ℂ → ℂ} (hB : FormRe J G V []) {t : ℝ} (ht : t ∈ J)
    (hVa : AnalyticAt ℂ V t) {d : ℝ} (hd : HasDerivAt (fun s : ℝ => (V s).re) d t) : G t = d := by
  obtain ⟨-, F, hF, hrest⟩ := hB
  have hℓ : ContLogLF [] J (exclLF V [] J) (fun _ _ => 0) := fun i hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨h1, -⟩ := hrest _ hℓ
  have htZ : t ∈ J \ exclLF V [] J := ⟨ht, fun h => by
    rcases h.2 with h | ⟨cu, hcu, -⟩
    · exact h hVa
    · simp at hcu⟩
  have hev := h1 t htZ
  have hanti : ∀ y, antiLF V [] (fun _ _ => 0) y = V y := fun y => by simp [antiLF]
  simp only [hanti] at hev
  have h2 : HasDerivAt (fun y => F y - (V y).re) (G t - d) t := (hF t ht).sub hd
  have h3 : HasDerivAt (fun y => F y - (V y).re) 0 t :=
    (hasDerivAt_const t (F t - (V t).re)).congr_of_eventuallyEq hev
  exact sub_eq_zero.1 (h2.unique h3)

theorem half_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-! ## Sanity tests for the definitions (§29.4) -/

theorem ySFn_zero (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (z : ℂ) : ySFn P Y 0 z = 1 := by
  simp [ySFn]

theorem ySFn_three (a b : Lvl 0) (Y : ℕ → ℂ → ℂ) (z : ℂ) : ySFn [a, b] Y 3 z = Y 0 z * Y 1 z := by
  simp [ySFn, List.range_succ, Nat.testBit]

/-- `SqAlong` fails for `Y = 0` on `(0, 1)` (`0² ≠ x` at `1/2`). -/
theorem sqAlong_zero_false : ¬ SqAlong [xL] (Set.Ioo 0 1) (fun _ _ => 0) := by
  intro h
  have h1 := ((h 0 (by simp) (1 / 2) half_mem).2).self_of_nhds
  simp only [List.getD_cons_zero, lvlFn_x] at h1
  norm_num at h1

/-- `SqAlong` holds for some branches on `(0, 1)` (`branch_exists`). -/
theorem sqAlong_exists : ∃ Y, SqAlong [xL] (Set.Ioo 0 1) Y := by
  obtain ⟨Y, hY⟩ := branch_exists (P := xL) (convex_Ioo (0 : ℝ) 1).isPreconnected fun t ht => by
    have : lvlFn xL = fun z => z := funext lvlFn_x
    rw [this]
    exact ⟨analyticAt_id, by simpa using ht.1.ne'⟩
  exact ⟨fun _ => Y, fun i hi => by
    have : i = 0 := by simpa using hi
    subst this; exact hY⟩

/-- `FormB` on `(0, 1)` for `g = 1`, `V = z`, no log terms. -/
theorem formB_id : FormB (Set.Ioo 0 1) (fun _ => 1) (fun z => z) [] :=
  logForm_along isOpen_Ioo (convex_Ioo (0 : ℝ) 1).isPreconnected (fun _ _ => analyticAt_const)
    (fun _ _ => MeromorphicAt.id _) (fun _ h => by simp at h)
    (fun _ _ => Eventually.of_forall fun z => by simp)

/-- `FormRe` holds for `G = 1`, `V = z` … -/
theorem formRe_id : FormRe (Set.Ioo 0 1) (fun _ => 1) (fun z => z) [] :=
  formRe_of_formB formB_id fun _ _ => by simp

/-- … and fails for `G = 1`, `V = 0`: `FormRe` is not vacuous. -/
theorem formRe_zero_false : ¬ FormRe (Set.Ioo 0 1) (fun _ => 1) (fun _ => 0) [] := by
  intro h
  have := formRe_nil_deriv h half_mem analyticAt_const (d := 0) (by simpa using hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ))
  norm_num at this

/-! ## Zero-length interval (§29.5): the empty case says nothing -/

theorem formB_empty (g V : ℂ → ℂ) (T : LTerms) : FormB ∅ g V T :=
  ⟨fun _ hx => hx.elim, 0, fun _ ht => ht.elim, fun _ _ => ⟨fun _ ht => ht.1.elim, fun _ ht => ht.1.elim⟩⟩

theorem formRe_empty (G : ℝ → ℝ) (V : ℂ → ℂ) (T : LTerms) : FormRe ∅ G V T :=
  ⟨fun _ hx => hx.elim, 0, fun _ ht => ht.elim, fun _ _ => ⟨fun _ ht => ht.1.elim, fun _ ht => ht.1.elim⟩⟩

theorem sqEAlong_empty (inp : SqInput) (e : Expr) : SqEAlong inp e ∅ :=
  ⟨0, fun _ _ _ ht => ht.elim, fun _ ht => ht.elim⟩

/-! ## Controls (§29.4) -/

/-- An honest small input: `P = [x]`, source `(3/2)·y₀`, its `log` certificate `w = x` (`w′ + w·P′/(2P) = 3/2`). -/
def inpC : SqInput := ⟨[xL], .mul (.rat (3 / 2)) (.y 0), [0, 3 / 2]⟩

def cC : SqCert := ⟨⟨[(0, 1)], []⟩, [.zero, .log xL []], none⟩

theorem checks_cC : (checkIndep inpC.P cC.indep && checkSrcQ inpC && checkAllComps inpC cC) = true := by
  decide +kernel

def isIntegralR {inp : SqInput} : SqResult inp → Bool
  | .integral .. => true
  | _ => false

def isRefusedR {inp : SqInput} : SqResult inp → Bool
  | .refused _ => true
  | _ => false

-- Honest-input control: the run answers `integral`.
#guard isIntegralR (rischSq (fun _ => some cC) inpC)

/-- **Control (Sq-H without `SqAlong`'s radicand clause): false.** With the analytic non-branch `Y₀ = 1` on `(0, 1)`
the source is `3/2`, the log form `V = z` with no log terms, and `FormB` would need `3/2 = 1`. -/
theorem ctl_sq_along_without_radicand : ¬ ∀ (inp : SqInput) (c : SqCert),
    (checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) →
    ∀ J : Set ℝ, IsOpen J → IsPreconnected J → ∀ Y : ℕ → ℂ → ℂ,
      (∀ i < inp.P.length, ∀ t ∈ J, AnalyticAt ℂ (Y i) t) → (∀ t ∈ J, AnalyticAt ℂ (sqSrcFn inp Y) t) →
      FormB J (sqSrcFn inp Y) (sqV inp c Y) (sqTerms inp c Y) := by
  intro H
  have hsrc : sqSrcFn inpC (fun _ _ => 1) = fun _ => ((3 / 2 : ℚ) : ℂ) := funext fun z => by
    simp [sqSrcFn, inpC, XYkExpr.eval]
  have hV : sqV inpC cC (fun _ _ => 1) = fun z => z := funext fun z => by
    simp [sqV, cC, compV, ySFn, inpC, lvlFn_x]
  have hT : sqTerms inpC cC (fun _ _ => 1) = [] := by simp [sqTerms, cC, compT, nzB]
  have hB := H inpC cC checks_cC _ isOpen_Ioo (convex_Ioo (0 : ℝ) 1).isPreconnected (fun _ _ => 1)
    (fun _ _ _ _ => analyticAt_const) (fun t _ => by rw [hsrc]; exact analyticAt_const)
  rw [hsrc, hV, hT] at hB
  have := formB_nil_deriv hB half_mem analyticAt_id (d := 1) (by simpa using (hasDerivAt_id (1 / 2 : ℝ)).ofReal_comp)
  norm_num at this

/-- A forged input: `P = [x²]` (a square), source `0`, a `log` component with the one term `(c, a, b) = (1, x, 1)`.
`checkLog` passes (`logOdd`'s norm `x² − x²` is `0`, so `logOdd = 0`); `checkIndep` refuses. -/
def inpZ : SqInput := ⟨[xL ^ 2], .rat 0, [0, 0]⟩

def cZ : SqCert := ⟨⟨[(0, 0)], []⟩, [.zero, .log 0 [⟨1, xL, 1⟩]], none⟩

theorem checks_cZ_but_indep : (checkSrcQ inpZ && checkAllComps inpZ cZ) = true := by decide +kernel

theorem indep_cZ_false : checkIndep inpZ.P cZ.indep = false := by decide +kernel

/-- **Control (Sq-Z without `checkIndep`): false.** Along the branch `Y = id` of `y² = x²` the pair term
`a − b·y_S = x − x` is identically zero. -/
theorem ctl_sq_hnz_without_indep : ¬ ∀ (inp : SqInput) (c : SqCert),
    (checkSrcQ inp && checkAllComps inp c = true) → ∀ (t : ℂ) (Y : ℕ → ℂ → ℂ),
      (∀ i < inp.P.length, AnalyticAt ℂ (Y i) t ∧ ∀ᶠ z in 𝓝 t, Y i z ^ 2 = lvlFn (inp.P.getD i 1) z) →
      ∀ cu ∈ sqTerms inp c Y, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0 := by
  intro H
  have hY : ∀ i < inpZ.P.length, AnalyticAt ℂ ((fun _ z => z : ℕ → ℂ → ℂ) i) 1 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), (fun _ z => z : ℕ → ℂ → ℂ) i z ^ 2 = lvlFn (inpZ.P.getD i 1) z := fun i hi => by
    have : i = 0 := by simpa [inpZ] using hi
    subst this
    exact ⟨analyticAt_id, Eventually.of_forall fun z => by simp [inpZ, lvlFn_x2]⟩
  have hnz : nzB [⟨1, xL, 1⟩] = [⟨1, xL, 1⟩] := by simp [nzB, xL_ne_zero]
  have hmem : ((-((1 : ℚ) : ℂ)), fun z => lvlFn xL z - lvlFn 1 z * ySFn inpZ.P (fun _ z => z) 1 z) ∈
      sqTerms inpZ cZ (fun _ z => z) := by
    simp [sqTerms, cZ, compT, hnz]
  have h := (H inpZ cZ checks_cZ_but_indep 1 _ hY _ hmem).2
  apply h
  refine Eventually.of_forall fun z => ?_
  simp [lvlFn_x, lvlFn_one', ySFn, inpZ]

/-- **Control (`formRe_of_formB` without `hg`): false.** `g = 0`, `V = 0`, no log terms: `FormB` holds, but `FormRe`
with `G = 1` does not. -/
theorem ctl_formRe_without_hg : ¬ ∀ (J : Set ℝ) (g V : ℂ → ℂ) (T : LTerms) (G : ℝ → ℝ),
    FormB J g V T → FormRe J G V T := by
  intro H
  have hB : FormB (Set.Ioo 0 1) (fun _ => 0) (fun _ => 0) [] :=
    logForm_along isOpen_Ioo (convex_Ioo (0 : ℝ) 1).isPreconnected (fun _ _ => analyticAt_const)
      (fun _ _ => MeromorphicAt.const _ _) (fun _ h => by simp at h)
      (fun _ _ => Eventually.of_forall fun z => by simp)
  exact formRe_zero_false (H _ _ _ _ _ hB)

/-! ## Probes (§29.5) -/

/-- `k = 0` is refused. -/
theorem probe_k0 (c : IndepCert) : checkIndep [] c = false := by simp [checkIndep]

/-- A radicand identically zero, with the nearest Bézout data, is refused. -/
theorem probe_zero_radicand : checkIndep [0] ⟨[(0, 1)], []⟩ = false := by decide +kernel

/-- A perfect square (`x²`), with the nearest Bézout data (`a·x² + b·2x = 1` has no polynomial solution), is
refused. -/
theorem probe_square_radicand : checkIndep [xL ^ 2] ⟨[(0, 1)], []⟩ = false := by decide +kernel

/-- A repeated root inside one radicand (`(x − 1)²(x + 1)`) is refused. -/
theorem probe_repeated_inside : checkIndep [(xL - 1) ^ 2 * (xL + 1)] ⟨[(0, 1)], []⟩ = false := by decide +kernel

/-- Repeated roots across radicands (`[x, x]` and `[x, x(x + 1)]`: not coprime) are refused. -/
theorem probe_repeated_across : checkIndep [xL, xL] ⟨[(0, 1), (0, 1)], [(1, 0)]⟩ = false := by decide +kernel

theorem probe_repeated_across' : checkIndep [xL, xL * (xL + 1)] ⟨[(0, 1), (0, 0)], [(1, 0)]⟩ = false := by
  decide +kernel

/-- **An interval touching a radicand's zero.** No branch of `√x` is analytic at `0` (`2·Y(0)·Y′(0) = 1` with
`Y(0) = 0`), so `SqAlong [x] J` is empty for every `J ∋ 0`, and Sq-H says nothing there. -/
theorem no_branch_at_zero : ¬ ∃ Y : ℂ → ℂ, AnalyticAt ℂ Y 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), Y z ^ 2 = z := by
  rintro ⟨Y, hY, h⟩
  have h0 : Y 0 = 0 := by simpa using h.self_of_nhds
  have hd1 : HasDerivAt (fun z => Y z ^ 2) ((2 : ℕ) * Y 0 ^ (2 - 1) * deriv Y 0) 0 :=
    hY.differentiableAt.hasDerivAt.pow 2
  have hd2 : HasDerivAt (fun z => Y z ^ 2) 1 0 := (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq h
  have := hd1.unique hd2
  simp [h0] at this

theorem sqAlong_empty_at_zero (Y : ℕ → ℂ → ℂ) : ¬ SqAlong [xL] (Set.Ioo (-1) 1) Y := by
  intro h
  obtain ⟨ha, hsq⟩ := h 0 (by simp) 0 ⟨by norm_num, by norm_num⟩
  refine no_branch_at_zero ⟨Y 0, by simpa using ha, ?_⟩
  simpa [lvlFn_x] using hsq

/-- `√x`'s real conditions fail at `0`: its `log x` needs `x > 0`. -/
def eSqrtX : Expr := .exp (.mul (.rat (1 / 2)) (.log .x))

theorem probe_conditions_fail_at_zero : ¬ ∀ cd ∈ eSqrtX.conditions, cd.RealHoldsAt 0 := by
  intro h
  have hmem : Expr.Cond.logArg .x ∈ eSqrtX.conditions := by decide
  have := h _ hmem
  simp [Expr.Cond.RealHoldsAt, realValAt] at this

/-- **Trivial-witness controls.** A certificate with every component `zero` for a nonzero source, the empty component
list, and `k = 0` are refused. -/
def cAllZero : SqCert := ⟨⟨[(0, 1)], []⟩, [.zero, .zero], none⟩

#guard isRefusedR (rischSq (fun _ => some cAllZero) inpC)
#guard isRefusedR (rischSq (fun _ => some (⟨⟨[(0, 1)], []⟩, [], none⟩ : SqCert)) inpC)
#guard isRefusedR (rischSq (fun _ => some (⟨⟨[], []⟩, [.zero], none⟩ : SqCert)) (⟨[], .rat 1, [1]⟩ : SqInput))

/-- **The mutation `checkComp := true`** (§29.5 trivial-witness probe (b)): a run whose component check accepts
everything (only the length is checked) passes the all-zero forgery, so the refusal `#guard` above fails under it. -/
def acceptAllChecks (inp : SqInput) (c : SqCert) : Bool :=
  checkIndep inp.P c.indep && checkSrcQ inp && c.comps.length == 2 ^ inp.P.length

#guard acceptAllChecks inpC cAllZero
#guard !(checkIndep inpC.P cAllZero.indep && checkSrcQ inpC && checkAllComps inpC cAllZero)

/-- The trivial witness's log form is `0` with no terms: Sq-H would claim `F′ = 0`; the checks refuse it for a
nonzero source (above). -/
theorem trivial_witness_form (Y : ℕ → ℂ → ℂ) : sqV inpC cAllZero Y = 0 ∧ sqTerms inpC cAllZero Y = [] := by
  refine ⟨funext fun z => ?_, ?_⟩ <;> simp [sqV, sqTerms, cAllZero, compV, compT]

end Risch.Analytic.A6e.SqTest
