"""Negative control for Test/Adr50Statements.lean, and the path-test statement check (run: python3 scripts/test_adr50_statements.py).

`Test/Adr50Statements.lean` restates ADR 0050's statements (A6b-L `realForm_hasDerivAt_at`; A6b-S
`realForm_hasDerivAt_struct`; A6b-R `realForm_hasDerivAt`; A6b-U `realRep_unique`; A6b-E
`realRep_exists`; A6b-E′ `contArg_exists`; A6b-E″ `realForm_reps_exist`; A6b-A `anG_of_deriv`,
`v_mem_AnG`; A6b-NV `realForm_nonvacuous`; the build's `isRep_unique`, `realRep_family_indep`,
`realRep_real`), with body pins of D-V (`RealRep`), D-θ (`ContArg`) and D-G (`realForm`), each
proved by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy
below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass.
On the pattern of `scripts/test_adr49_statements.py`, with one addition: a perturbation may name
the statement it applies to (`in_stmt`), and its pattern is then replaced only inside that
statement's block (A6b-S and A6b-R share most of their text). Copies are compiled from the repo
root in a fresh per-run directory ~/scratch/test_adr50_statements-XXXXXXXX/ (rule 8), removed when
the run passes and kept for inspection when it fails.

**The path-test statement check.** The test files cannot be imported, so `path_check` asserts that
the path tests' and controls' statements, from `theorem` to `:= by`, and the definitions they read
(the controls' data and the mutated statements `StructNoU0`, `StructNoS0`, `StructPointArg`,
`StructNotOpen`), occur verbatim in their files, exactly once. Its negative controls:
`path_log_atan`'s `log` half dropped from its closed form (review L-1: the term mutant G6 drops),
`path_invx_nv`'s `a < b` dropped (review nit 3), `StructNoS0` with `hU0` dropped too (review L-3),
and `path_atan`'s statement moved to another file must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr50Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('RealRep pin: punctured neighbourhoods (mutant V1)', None,
     '      p t ht = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s :=\n  Iff.rfl',
     '      p t ht = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝[≠] t, V s = g s :=\n  Iff.rfl',
     'a different body'),
    ('RealRep pin: without the germ clause (mutant V2)', None,
     '      p t ht = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s :=\n  Iff.rfl',
     '      ∀ᶠ s : ℝ in 𝓝 t, V s = g s :=\n  Iff.rfl',
     'a different body'),
    ('RealRep pin: the pointwise clause (review L-5)', None,
     '      p t ht = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s :=\n  Iff.rfl',
     '      p t ht = mk (t : ℂ) g hg.meromorphicAt ∧ V t = g t :=\n  Iff.rfl',
     'a different body (true for coherent families, but not the signed-off text)'),
    ('ContArg pin: without continuity (mutant A1)', None,
     '      ContinuousOn θ J ∧ ∀ t ∈ J, S t = (‖S t‖ : ℂ) * Complex.exp (θ t * Complex.I) :=',
     '      ∀ t ∈ J, S t = (‖S t‖ : ℂ) * Complex.exp (θ t * Complex.I) :=',
     'a different body'),
    ('ContArg pin: without the modulus (mutant A2)', None,
     '      ContinuousOn θ J ∧ ∀ t ∈ J, S t = (‖S t‖ : ℂ) * Complex.exp (θ t * Complex.I) :=',
     '      ContinuousOn θ J ∧ ∀ t ∈ J, S t = Complex.exp (θ t * Complex.I) :=',
     'a different body'),
    ('realForm pin: the argument term with + (mutant G1)', None,
     '          (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum := rfl',
     '          (α.re * Real.log ‖S rs α t‖ + α.im * θ rs α t)).sum := rfl',
     'a different body'),
    ('realForm pin: without Re v (mutant G3)', None,
     '      (V t).re + (c.logs.map fun cu',
     '      (c.logs.map fun cu',
     'a different body'),
    ('realForm pin: without Re α·log‖S_α‖ (mutant G4)', None,
     '          (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum := rfl',
     '          (- α.im * θ rs α t)).sum := rfl',
     'a different body'),
    ('realForm pin: log|Re S_α| (review mutant G5)', None,
     '          (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum := rfl',
     '          (α.re * Real.log |(S rs α t).re| - α.im * θ rs α t)).sum := rfl',
     'a different body'),
    ('A6b-S without hU0 (mutant S1; the proof drops the argument too)', 'realForm_hasDerivAt_struct',
     ['    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)\n', ' hU0 hS0 hθ'],
     ['', ' hS0 hθ'],
     'a stronger, false statement (structNoU0_false)'),
    ('A6b-S without hS0 (mutant S3, review L-3; the proof drops the argument too)', 'realForm_hasDerivAt_struct',
     ['    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)\n', ' hU0 hS0 hθ'],
     ['', ' hU0 hθ'],
     'a stronger, false statement (structNoS0_false)'),
    ('A6b-S without hJ (mutant S4, review L-2; the proof drops the argument too)', 'realForm_hasDerivAt_struct',
     ['(J : Set ℝ) (hJ : IsOpen J)', ' J hJ hcond'],
     ['(J : Set ℝ)', ' J hcond'],
     'a stronger, false statement (structNotOpen_false)'),
    ('A6b-S with θ an argument at each point only (mutant S2)', 'realForm_hasDerivAt_struct',
     '    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)) :',
     '    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →\n      ∀ t ∈ J, S rs α t = (‖S rs α t‖ : ℂ) * Complex.exp (θ rs α t * Complex.I)) :',
     'a stronger, false statement (structPointArg_false)'),
    ('A6b-R with the conclusion for f\'s antiderivative at one point only', 'realForm_hasDerivAt',
     '    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t :=',
     '    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) 0 :=',
     'a false statement'),
    ('A6b-E without coherence (mutant E1; the proof drops the argument too)', 'realRep_exists',
     ['(hp : CohF J p)', ' p hp han'],
     ['', ' p han'],
     'a stronger, false statement (realRepNoCoh_false)'),
    ("A6b-E′ without convexity (argued true: per component; not the signed-off text)", 'contArg_exists',
     ['(hJc : Convex ℝ J) ', ' hJ hJc S'],
     ['', ' hJ S'],
     'a different statement'),
    ('A6b-E′ with J implicit', 'contArg_exists',
     'theorem contArg_exists (J : Set ℝ)',
     'theorem contArg_exists {J : Set ℝ}',
     'a binder kind (only #same_binders catches it)'),
    ('A6b-NV: the interval may be empty (mutant N1)', 'realForm_nonvacuous',
     '    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧',
     '    ∃ a b : ℝ, r < a ∧ b < r + ε ∧',
     'a weaker statement than the library\'s'),
    ('A6b-NV at r itself', 'realForm_nonvacuous',
     '    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧',
     '    ∃ a b : ℝ, a < r ∧ r < b ∧ b < r + ε ∧',
     'a stronger, false statement (r may be an excluded point)'),
    ('isRep_unique without the conditions (the proof drops the argument too)', 'isRep_unique',
     ['    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) (φ ψ', ' r hcond φ ψ'],
     ['    (φ ψ', ' r φ ψ'],
     'a different statement'),
    ('realRep_family_indep for two different elements', 'realRep_family_indep',
     "    (hV' : RealRep J (fun s hs => ψ s hs a) V') : ∀ t ∈ J, V t = V' t :=",
     "    (a' : Lvl o.n) (hV' : RealRep J (fun s hs => ψ s hs a') V') : ∀ t ∈ J, V t = V' t :=",
     'a stronger, false statement'),
    ('realRep_real: the real part zero', 'realRep_real',
     '    ∀ t ∈ J, (V t).im = 0 :=',
     '    ∀ t ∈ J, (V t).re = 0 :=',
     'a false statement'),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem realRep_real (e', 'theorem  realRep_real (e')]

# (file, a statement from `theorem` to `:= by`, or a definition through its last line)
PATHS = [
    ('Test/Adr50.lean',
     'def viso (s : ℝ) : ℂ := if s = 0 then 1 else s'),
    ('Test/Adr50.lean',
     'def thetaJump (s : ℝ) : ℝ := Complex.arg ((s : ℂ) + Complex.I) + if 0 < s then 2 * Real.pi else 0'),
    ('Test/Adr50.lean',
     'def inv2x : Expr := .inv (.mul (.rat 2) .x)'),
    ('Test/Adr50.lean',
     "def viso' (s : ℝ) : ℂ := if s = 1 then 2 else s"),
    ('Test/Adr50.lean',
     'def ctlU {n : ℕ} (a : Lvl n) (s : ℝ) : ℂ := if a = Lvl.x n then (s : ℂ) else 2 * s'),
    ('Test/Adr50.lean',
     'def StructNoU0 : Prop :=\n  ∀ (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)\n    (_ : checkTowerIntegral o.T o.top c = true)\n    (J : Set ℝ) (_ : IsOpen J) (_ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)\n    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))\n    (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))\n    (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))\n    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)\n    (θ : RootSumX o.n → ℂ → ℝ → ℝ)\n    (_ : RealRep J (fun s hs => φ s hs c.v) V)\n    (_ : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,\n      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)),\n    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t'),
    ('Test/Adr50.lean',
     'def pconst (s : ℝ) (_ : s ∈ (Set.univ : Set ℝ)) : M (s : ℂ) := algebraMap ℂ (M (s : ℂ)) s'),
    ('Test/Adr50.lean',
     'def rsA (n : ℕ) : RootSumX n :=\n  ⟨CompPoly.CPolynomial.X - CompPoly.CPolynomial.C 1, CompPoly.CPolynomial.C (Lvl.x n), 0, 1,\n    CompPoly.CPolynomial.C 1, Lvl.x n, 0, 1, CompPoly.CPolynomial.C 1, CompPoly.CPolynomial.C 1⟩'),
    ('Test/Adr50.lean',
     'def rsB (n : ℕ) : RootSumX n :=\n  ⟨CompPoly.CPolynomial.X + CompPoly.CPolynomial.C 1, CompPoly.CPolynomial.C (2 * Lvl.x n), 0, 1,\n    CompPoly.CPolynomial.C 1, 2 * Lvl.x n, 0, 1, CompPoly.CPolynomial.C (-2),\n    CompPoly.CPolynomial.C 2⟩'),
    ('Test/Adr50.lean',
     'def ctlS {n : ℕ} (_ : RootSumX n) (α : ℂ) (s : ℝ) : ℂ := if α = 1 then (s : ℂ) else 2 * s'),
    ('Test/Adr50.lean',
     'def StructNoS0 : Prop :=\n  ∀ (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)\n    (_ : checkTowerIntegral o.T o.top c = true)\n    (J : Set ℝ) (_ : IsOpen J) (_ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)\n    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))\n    (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))\n    (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))\n    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)\n    (θ : RootSumX o.n → ℂ → ℝ → ℝ)\n    (_ : RealRep J (fun s hs => φ s hs c.v) V)\n    (_ : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,\n      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))\n    (_ : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)),\n    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t'),
    ('Test/Adr50.lean',
     'theorem realRep_X : RealRep Set.univ (fun s _ => X (s : ℂ)) (fun s => (s : ℂ)) :=\n  fun _ _ => ⟨id, analyticAt_id, rfl, Eventually.of_forall fun _ => rfl⟩\n\n/-- **D-V is not trivial.** `0` does not represent `X` (the germ clause matters; mutant V2). -/\ntheorem not_realRep_zero : ¬ RealRep Set.univ (fun s _ => X (s : ℂ)) (fun _ => 0) := by'),
    ('Test/Adr50.lean',
     'theorem not_realRep_zero : ¬ RealRep Set.univ (fun s _ => X (s : ℂ)) (fun _ => 0) := by'),
    ('Test/Adr50.lean',
     'theorem not_realRep_iso : ¬ RealRep Set.univ (fun s _ => X (s : ℂ)) viso := by'),
    ('Test/Adr50.lean',
     'theorem contArg_upper : ContArg Set.univ (fun s : ℝ => (s : ℂ) + Complex.I)\n    (fun s => Complex.arg ((s : ℂ) + Complex.I)) := by'),
    ('Test/Adr50.lean',
     'theorem not_contArg_jump :\n    (∀ t ∈ (Set.univ : Set ℝ), ((t : ℂ) + Complex.I) =\n      (‖(t : ℂ) + Complex.I‖ : ℂ) * Complex.exp (thetaJump t * Complex.I)) ∧\n    ¬ ContArg Set.univ (fun s : ℝ => (s : ℂ) + Complex.I) thetaJump := by'),
    ('Test/Adr50.lean',
     'theorem path_x : ∃ (rc : RepCert) (o : RepOut) (h : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr .x = .ran rc o h (.integral c hc) ∧\n    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),\n        IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧\n      RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) ∧\n      ∀ t : ℝ, realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0)\n          (fun _ _ _ => 0) t = t * t / 2 ∧\n        HasDerivAt (realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0)\n          (fun _ _ _ => 0)) t t := by'),
    ('Test/Adr50.lean',
     'theorem path_inv2x_neg : ∃ (rc : RepCert) (o : RepOut) (h : repOf inv2x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr inv2x = .ran rc o h (.integral c hc) ∧ c.logs = [((1/2 : ℚ), Lvl.x o.n)] ∧\n    ∃ φ : ∀ s : ℝ, s ∈ Set.Iio (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ Set.Iio (0 : ℝ)),\n        IsRep inv2x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧\n      RealRep (Set.Iio 0) (fun s hs => φ s hs c.v) (fun _ => 0) ∧\n      (∀ cu ∈ c.logs, RealRep (Set.Iio 0) (fun s hs => φ s hs cu.2) (fun s => (s : ℂ))) ∧\n      ∀ t < 0, realForm c (fun _ => 0) (fun _ s => (s : ℂ)) (fun _ _ _ => 0) (fun _ _ _ => 0) t =\n          Real.log |t| / 2 ∧\n        HasDerivAt (realForm c (fun _ => 0) (fun _ s => (s : ℂ)) (fun _ _ _ => 0)\n          (fun _ _ _ => 0)) (1 / (2 * t)) t := by'),
    ('Test/Adr50.lean',
     'theorem path_invx_nv : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧\n    ∃ a b : ℝ, 1 < a ∧ a < b ∧ b < 2 ∧\n      (∀ s ∈ Set.Ioo a b, ∀ cd ∈ (Expr.inv .x).conditions, cd.RealHoldsAt s) ∧\n      ∃ φ : ∀ s : ℝ, s ∈ Set.Ioo a b → (Lvl o.n →+* M (s : ℂ)),\n        (∀ s (hs : s ∈ Set.Ioo a b),\n          IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧\n        (∀ s (hs : s ∈ Set.Ioo a b),\n          φ s hs o.top = (Expr.inv .x).eval (cSDom s).toExpLog (X (s : ℂ))) ∧\n        ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)\n          (θ : RootSumX o.n → ℂ → ℝ → ℝ),\n          RealRep (Set.Ioo a b) (fun s hs => φ s hs c.v) V ∧\n          (∀ cu ∈ c.logs, RealRep (Set.Ioo a b) (fun s hs => φ s hs cu.2) (U cu.2)) ∧\n          (∀ cu ∈ c.logs, ∀ s ∈ Set.Ioo a b, U cu.2 s ≠ 0) ∧ c.roots = [] ∧\n          ∀ t ∈ Set.Ioo a b, HasDerivAt (realForm c V U S θ) t⁻¹ t := by'),
    ('Test/Adr50.lean',
     "theorem punct_rep_fails : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧\n    ∃ φ : ∀ s : ℝ, s ∈ Set.Ioi (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ Set.Ioi (0 : ℝ)),\n        IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧\n      (∀ cu ∈ c.logs, ∀ t (ht : t ∈ Set.Ioi (0 : ℝ)), ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,\n        φ t ht cu.2 = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝[≠] t, viso' s = g s) ∧\n      ¬ HasDerivAt (realForm c (fun _ => 0) (fun _ => viso') (fun _ _ _ => 0) (fun _ _ _ => 0))\n        (realValAt 1 (.inv .x)) 1 := by"),
    ('Test/Adr50.lean',
     'theorem excluded_point_fails : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)\n    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ))),\n      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),\n        IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧\n      (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = Expr.x.eval (cSDom s).toExpLog (X (s : ℂ))) ∧\n      RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) ∧\n      (∀ cu ∈ c.logs, RealRep Set.univ (fun s hs => φ s hs cu.2) (ctlU cu.2)) ∧\n      c.roots = [] ∧ (∃ cu ∈ c.logs, ctlU cu.2 0 = 0) ∧\n      ¬ HasDerivAt (realForm c (fun s => (s : ℂ) * s / 2) ctlU (fun _ _ _ => 0) (fun _ _ _ => 0))\n        (realValAt 0 .x) 0 := by'),
    ('Test/Adr50.lean',
     'theorem structNoU0_false : ¬ StructNoU0 := by'),
    ('Test/Adr50.lean',
     'theorem root_excluded_fails : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)\n    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ))),\n    (∀ s (hs : s ∈ (Set.univ : Set ℝ)),\n      IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧\n    (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = Expr.x.eval (cSDom s).toExpLog (X (s : ℂ))) ∧\n    RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) ∧ c.logs = [] ∧\n    (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,\n      RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (ctlS rs α)) ∧\n    (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im = 0) ∧\n    (∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, ctlS rs α 0 = 0) ∧\n    ¬ HasDerivAt (realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) ctlS (fun _ _ _ => 0))\n      (realValAt 0 .x) 0 := by'),
    ('Test/Adr50.lean',
     'theorem structNoS0_false : ¬ StructNoS0 := by'),
    ('Test/Adr50.lean',
     'theorem no_rep_pconst : ¬ ∃ V, RealRep Set.univ pconst V := by'),
    ('Test/Adr50.lean',
     "theorem realRepNoCoh_false : ¬ (∀ (J : Set ℝ), IsOpen J → ∀ p : ∀ s : ℝ, s ∈ J → M (s : ℂ),\n    (∀ s (hs : s ∈ J), p s hs ∈ AnG (s : ℂ)) → ∃ V, RealRep J p V) := fun H =>\n  no_rep_pconst (H Set.univ isOpen_univ pconst fun s _ => ⟨fun _ => s, analyticAt_const, rfl⟩)\n\n/-! ## Negative control: a root-sum term vanishing inside `J` (review L-3) -/\n\n/-- The control's first root sum on level `n`: `Σ_{Z = 1} Z·log x` (`R = Z − 1`, `S = x`; witnesses\n`u = 0`, `v = 1`, `A = 1`, `B = x`, `Q = 0`, `e = 1`, `g = H = 1`). -/\ndef rsA (n : ℕ) : RootSumX n :=\n  ⟨CompPoly.CPolynomial.X - CompPoly.CPolynomial.C 1, CompPoly.CPolynomial.C (Lvl.x n), 0, 1,\n    CompPoly.CPolynomial.C 1, Lvl.x n, 0, 1, CompPoly.CPolynomial.C 1, CompPoly.CPolynomial.C 1⟩\n\n/-- The second: `Σ_{Z = −1} Z·log 2x` (`R = Z + 1`, `S = 2x`; `B = 2x`, `g = −2`, `H = 2`). -/\ndef rsB (n : ℕ) : RootSumX n :=\n  ⟨CompPoly.CPolynomial.X + CompPoly.CPolynomial.C 1, CompPoly.CPolynomial.C (2 * Lvl.x n), 0, 1,\n    CompPoly.CPolynomial.C 1, 2 * Lvl.x n, 0, 1, CompPoly.CPolynomial.C (-2),\n    CompPoly.CPolynomial.C 2⟩\n\n/-- The control certificate on `x`'s run: `x²/2 + log x − log 2x`, the pair written as two root\nsums (checked: they cancel). -/\ndef ctlRoot : Bool :=\n  match integrateExpr .x with\n  | .ran _ o _ (.integral _ _) =>\n      checkTowerIntegral o.T o.top ⟨Lvl.x o.n * Lvl.x o.n / 2, [], [rsA o.n, rsB o.n]⟩\n  | _ => false\n\ntheorem ctlRoot_ok : ctlRoot = true := by"),
    ('Test/Adr50.lean',
     'theorem inv2x_rep_real : ∃ (rc : RepCert) (o : RepOut) (_ : repOf inv2x rc = .ok o),\n    ∀ φ : ∀ s : ℝ, s ∈ Set.Iio (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ Set.Iio (0 : ℝ)),\n        IsRep inv2x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →\n      ∀ U : ℝ → ℂ, RealRep (Set.Iio 0) (fun s hs => φ s hs (Lvl.x o.n)) U →\n        ∀ t < 0, (U t).im = 0 := by'),
    ('Test/Adr50.lean',
     'theorem realRep_const_I : RealRep Set.univ (fun s _ => algebraMap ℂ (M (s : ℂ)) Complex.I)\n    (fun _ => Complex.I) ∧ (Complex.I).im ≠ 0 := by'),
    ('Test/Kernel/Adr50Roots.lean',
     'def e2 : Expr := .inv (.add (.mul .x .x) (.rat 1))'),
    ('Test/Kernel/Adr50Roots.lean',
     'def thetaJ (α : ℂ) (s : ℝ) : ℝ :=\n  Complex.arg ((s : ℂ) + 2 * α) + if α = Complex.I / 2 ∧ 0 < s then 2 * Real.pi else 0'),
    ('Test/Kernel/Adr50Roots.lean',
     'def StructPointArg : Prop :=\n  ∀ (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)\n    (_ : checkTowerIntegral o.T o.top c = true)\n    (J : Set ℝ) (_ : IsOpen J) (_ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)\n    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))\n    (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))\n    (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))\n    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)\n    (θ : RootSumX o.n → ℂ → ℝ → ℝ)\n    (_ : RealRep J (fun s hs => φ s hs c.v) V)\n    (_ : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,\n      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))\n    (_ : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →\n      ∀ t ∈ J, S rs α t = (‖S rs α t‖ : ℂ) * Complex.exp (θ rs α t * Complex.I)),\n    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t'),
    ('Test/Kernel/Adr50Roots.lean',
     'def e3 : Expr := .inv (.add (.mul .x .x) (.rat (-2)))'),
    ('Test/Kernel/Adr50Roots.lean',
     'def StructNotOpen : Prop :=\n  ∀ (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)\n    (_ : checkTowerIntegral o.T o.top c = true)\n    (J : Set ℝ) (_ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)\n    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))\n    (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))\n    (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))\n    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)\n    (θ : RootSumX o.n → ℂ → ℝ → ℝ)\n    (_ : RealRep J (fun s hs => φ s hs c.v) V)\n    (_ : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,\n      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))\n    (_ : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)),\n    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t'),
    ('Test/Kernel/Adr50Roots.lean',
     'theorem path_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)\n    (rs : RootSumX o.n),\n    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.roots = [rs] ∧\n    rootsC rs = {Complex.I / 2, -(Complex.I / 2)} ∧\n    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),\n        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧\n      (∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)\n        (fun s => (s : ℂ) + 2 * α)) ∧\n      (∀ α ∈ rootsC rs, ContArg Set.univ (fun s : ℝ => (s : ℂ) + 2 * α)\n        (fun s => Complex.arg ((s : ℂ) + 2 * α))) ∧\n      ∀ t : ℝ,\n        realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)\n          (fun _ α s => Complex.arg ((s : ℂ) + 2 * α)) t = Real.arctan t - Real.pi / 2 ∧\n        HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)\n          (fun _ α s => Complex.arg ((s : ℂ) + 2 * α))) (1 / (t ^ 2 + 1)) t := by'),
    ('Test/Kernel/Adr50Roots.lean',
     'theorem path_real_roots : ∃ (rc : RepCert) (o : RepOut) (h : repOf e3 rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)\n    (rs : RootSumX o.n),\n    integrateExpr e3 = .ran rc o h (.integral c hc) ∧ c.roots = [rs] ∧\n    rootsC rs = {(a3 : ℂ), -(a3 : ℂ)} ∧\n    ∀ t ∈ Set.Ioo (-Real.sqrt 2) (Real.sqrt 2),\n      realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 4 * α)\n          (fun _ _ _ => 0) t =\n        a3 * (Real.log |t - Real.sqrt 2| - Real.log |t + Real.sqrt 2|) ∧\n      HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 4 * α)\n        (fun _ _ _ => 0)) (1 / (t ^ 2 - 2)) t := by'),
    ('Test/Kernel/Adr50Roots.lean',
     'theorem path_atan_nv : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.roots ≠ [] ∧\n    ∃ (a b : ℝ) (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)\n      (θ : RootSumX o.n → ℂ → ℝ → ℝ), 0 < a ∧ a < b ∧ b < 1 ∧\n      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (Set.Ioo a b) (S rs α) (θ rs α)) ∧\n      ∀ t ∈ Set.Ioo a b, HasDerivAt (realForm c V U S θ) (1 / (t ^ 2 + 1)) t := by'),
    ('Test/Kernel/Adr50Roots.lean',
     'theorem jump_arg_fails : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr e2 = .ran rc o h (.integral c hc) ∧\n    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),\n        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧\n      (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = e2.eval (cSDom s).toExpLog (X (s : ℂ))) ∧\n      RealRep Set.univ (fun s hs => φ s hs c.v) (fun _ => 0) ∧ c.logs = [] ∧\n      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep Set.univ\n        (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (fun s => (s : ℂ) + 2 * α)) ∧\n      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ (Set.univ : Set ℝ), (s : ℂ) + 2 * α ≠ 0) ∧\n      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ t ∈ (Set.univ : Set ℝ),\n        (t : ℂ) + 2 * α = (‖(t : ℂ) + 2 * α‖ : ℂ) * Complex.exp (thetaJ α t * Complex.I)) ∧\n      ¬ HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)\n        (fun _ α s => thetaJ α s)) (realValAt 0 e2) 0 := by'),
    ('Test/Kernel/Adr50Roots.lean',
     'theorem structPointArg_false : ¬ StructPointArg := by'),
    ('Test/Kernel/Adr50Roots.lean',
     'theorem structNotOpen_false : ¬ StructNotOpen := by'),
    ('Test/Kernel/Adr50LogAtan.lean',
     'def e4 : Expr := .mul (.add .x (.rat 1)) (.inv (.add (.mul .x .x) (.rat 1)))'),
    ('Test/Kernel/Adr50LogAtan.lean',
     'def αp : ℂ := (1 + Complex.I) / 2\ndef αm : ℂ := (1 - Complex.I) / 2'),
    ('Test/Kernel/Adr50LogAtan.lean',
     'def αm : ℂ := (1 - Complex.I) / 2'),
    ('Test/Kernel/Adr50LogAtan.lean',
     'theorem path_log_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e4 rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)\n    (rs : RootSumX o.n),\n    integrateExpr e4 = .ran rc o h (.integral c hc) ∧ c.roots = [rs] ∧ rootsC rs = {αp, αm} ∧\n    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),\n        IsRep e4.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧\n      (∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)\n        (fun s => (s : ℂ) - 1 + 2 * α)) ∧\n      (∀ α ∈ rootsC rs, ContArg Set.univ (fun s : ℝ => (s : ℂ) - 1 + 2 * α)\n        (fun s => Complex.arg ((s : ℂ) - 1 + 2 * α))) ∧\n      ∀ t : ℝ,\n        realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 1 + 2 * α)\n          (fun _ α s => Complex.arg ((s : ℂ) - 1 + 2 * α)) t =\n            Real.log (t ^ 2 + 1) / 2 + Real.arctan t - Real.pi / 2 ∧\n        HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 1 + 2 * α)\n          (fun _ α s => Complex.arg ((s : ℂ) - 1 + 2 * α))) ((t + 1) / (t ^ 2 + 1)) t := by')
]
FILES = sorted({f for f, _ in PATHS})


def path_check(texts):
    """Each path-test statement and definition occurs exactly once in its file. Returns failures."""
    fails = []
    for f, stmt in PATHS:
        n = texts.get(f, "").count(stmt)
        if n != 1:
            fails.append(f"path: {stmt.split()[1]} occurs {n} times in {f}")
    return fails


def path_controls(texts):
    """Negative controls for path_check (each must fail it) and its honest run."""
    fails = []
    honest = path_check(texts)
    if honest:
        fails.append("path check fails on the repository: " + "; ".join(honest))
    la = texts["Test/Kernel/Adr50LogAtan.lean"]
    # 1. path_log_atan's log half dropped (review L-1; mutant G6's term)
    old = "            Real.log (t ^ 2 + 1) / 2 + Real.arctan t - Real.pi / 2 ∧"
    bad = la.replace(old, "            Real.arctan t - Real.pi / 2 ∧", 1)
    if bad == la or not path_check({**texts, "Test/Kernel/Adr50LogAtan.lean": bad}):
        fails.append("path control (path_log_atan's log half dropped) was not rejected")
    t = texts["Test/Adr50.lean"]
    # 2. path_invx_nv's a < b dropped (review nit 3)
    old = "    ∃ a b : ℝ, 1 < a ∧ a < b ∧ b < 2 ∧"
    bad = t.replace(old, "    ∃ a b : ℝ, 1 < a ∧ b < 2 ∧", 1)
    if bad == t or not path_check({**texts, "Test/Adr50.lean": bad}):
        fails.append("path control (path_invx_nv's a < b dropped) was not rejected")
    # 3. StructNoS0 with hU0 dropped too (review L-3)
    i = t.index("def StructNoS0 ")
    old = "    (_ : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)\n"
    j = t.index(old, i)
    bad = t[:j] + t[j + len(old):]
    if not path_check({**texts, "Test/Adr50.lean": bad}):
        fails.append("path control (StructNoS0 without hU0) was not rejected")
    # 4. path_atan's statement in the wrong file
    k = texts["Test/Kernel/Adr50Roots.lean"]
    atan = [s for f, s in PATHS if s.startswith("theorem path_atan :")][0]
    if atan not in k:
        fails.append("path control: no path_atan statement")
    else:
        moved = {**texts, "Test/Kernel/Adr50Roots.lean": k.replace(atan, "", 1),
                 "Test/Adr50.lean": t + "\n" + atan}
        if not path_check(moved):
            fails.append("path control (path_atan moved to Test/Adr50.lean) was not rejected")
    return fails


def block(src, name):
    """The span of the statement `name` in the check file: its `-- ` comment to the next one."""
    i = src.index(f"\ntheorem {name} ") + 1
    j = src.find("\n-- ", i)
    return i, (len(src) if j < 0 else j)


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr50Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr50_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, stmt, old, new, why in PERTURB:
        olds, news = (old, new) if isinstance(old, list) else ([old], [new])
        i, j = block(src, stmt) if stmt else (0, len(src))
        part = src[i:j]
        bad = [o for o in olds if part.count(o) != 1]
        if bad:
            fails.append(f"{name}: a pattern does not occur exactly once (the file changed?): {bad[0][:60]!r}")
            continue
        for o, n in zip(olds, news):
            part = part.replace(o, n)
        rc, out = compile_copy(work, name, src[:i] + part + src[j:])
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    fails += path_controls({f: (ROOT / f).read_text(encoding="utf-8") for f in FILES})
    if fails:
        print("Adr50Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr50Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"definitions), 4 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
