"""Negative control for Test/Adr66Statements.lean, and the path-test statement check (run: python3 scripts/test_adr66_statements.py).

`Test/Adr66Statements.lean` restates ADR 0066's stage-A6c statements (A6c-K `cross_local`, K1
`cross_v_nonneg`, K′ `cross_real`, G `cross_global`, G∃ `cross_exists_shift`, C `integrand_continuousOn`,
S∀/R∀ `realForm_cross_struct`/`realForm_cross`, S∃/R∃ `realForm_cross_exists_struct`/`realForm_cross_exists`,
`realForm_shift`, X `jump_exact`, `contArg_exists_open`, E1 `exclSet_discrete`, E `cross_reps_exist`,
`run_maps_exist`, U `realForm_cross_unconditional`, Uq `antideriv_unique`, DI `cross_integral`, DIR
`realForm_cross_integral`), with body pins of D-ord (`ordZ`), D-Z (`exclSet`) and D-Λ (`jumpHom`,
`jumpLattice`), each proved by the repository lemma of the same name, with `type_of%` `rfl` and
`#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change)
must pass. On the pattern of `scripts/test_adr50_statements.py` (a perturbation may name the statement
it applies to, `in_stmt`). Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr66_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails.

**The path-test statement check.** The test files cannot be imported, so `path_check` asserts that
the path tests' and controls' statements, from `theorem` to `:= by`, and the definitions they read
(the control certificates and the mutated statements), occur verbatim in their files, exactly once.
Its negative controls: `path_cross_quad`'s closed form changed, `lattice_multiplicity`'s
non-membership dropped, `even_order_nonzero`'s limit value dropped, and `path_cross_excl` moved to the
kernel file must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr66Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('ordZ pin: a different body', None,
     'ordZ u x = (meromorphicOrderAt u x).untop₀ := rfl', 'ordZ u x = 0 := rfl', 'a different body'),
    ('exclSet pin: without the root-sum terms (mutant Z1)', None,
     ['      (∃ cu ∈ c.logs, ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2) ∨\n      (∃ rs ∈ c.roots, ∃ α ∈ rootsC rs,\n        ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α)} := rfl'],
     ['      (∃ cu ∈ c.logs, ¬ ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2)} := rfl'],
     'a different body'),
    ('jumpHom pin: Re α for Im α', None,
     '-(2 * Real.pi) * (c.roots.map fun rs => ∑ α ∈ rootsC rs, (k rs α : ℝ) * α.im).sum := rfl',
     '-(2 * Real.pi) * (c.roots.map fun rs => ∑ α ∈ rootsC rs, (k rs α : ℝ) * α.re).sum := rfl',
     'a different body'),
    ('jumpHom pin: without multiplicities (dedup)', None,
     '-(2 * Real.pi) * (c.roots.map fun rs => ∑ α ∈ rootsC rs, (k rs α : ℝ) * α.im).sum := rfl',
     '-(2 * Real.pi) * (c.roots.dedup.map fun rs => ∑ α ∈ rootsC rs, (k rs α : ℝ) * α.im).sum := rfl',
     'a different body'),
    ('jumpLattice pin: everything', None,
     'jumpLattice c = (jumpHom c).range := rfl', 'jumpLattice c = ⊤ := rfl', 'a different body'),
    ('A6c-K with f only meromorphic (mutant K1)', 'cross_local',
     '(hf : AnalyticAt ℂ f x) (hV : MeromorphicAt V x)', '(hf : MeromorphicAt f x) (hV : MeromorphicAt V x)',
     'a stronger, false statement (crossK_needs_analytic)'),
    ('A6c-K′ with the lattice read with Re c (mutant X1)', 'cross_real',
     '(k i : ℝ) * (c i).im', '(k i : ℝ) * (c i).re', 'a false statement (noJump_false)'),
    ('A6c-G without f continuous (mutant G1; the proof drops the argument too)', 'cross_global',
     ['    (hf : ContinuousOn f J) (hZd', ' f R hf hZd'], ['    (hZd', ' f R hZd'],
     'a stronger, false statement (globalNoCont_false)'),
    ('A6c-S∀ with no jumps (the lattice replaced by {0})', 'realForm_cross_struct',
     ' ∈ jumpLattice c :=', ' = 0 :=', 'a false statement (forced_jump, path_cross_pair)'),
    ('A6c-S∃ with the given θ (mutant S2)', 'realForm_cross_exists_struct',
     '        ∀ t ∈ J \\ Z, F t = realForm c V U S θ\' t :=', '        ∀ t ∈ J \\ Z, F t = realForm c V U S θ t :=',
     'a stronger, false statement (path_cross_pair)'),
    ('A6c-X with the left side moved too', 'jump_exact',
     '(∀ t ∈ Set.Ioo (z - ε) z, realForm c V U S θ\' t = realForm c V U S θ t)',
     '(∀ t ∈ Set.Ioo (z - ε) z, realForm c V U S θ\' t = realForm c V U S θ t + l)',
     'a different statement'),
    ('A6c-E1 at points of the excluded set only', 'exclSet_discrete',
     '    ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c :=', '    ∀ x ∈ exclSet J φ c, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ c :=',
     'a weaker statement (review G-3: closed and discrete in J)'),
    ('contArg_exists_open without continuity (mutant E2; the proof drops the argument too)', 'contArg_exists_open',
     ['(hS : ContinuousOn S J)\n    ', ' S hS hS0'], ['', ' S hS0'], 'a stronger, false statement'),
    ('A6c-Uq without the constant', 'antideriv_unique',
     '∀ t ∈ J, F t = G t + C :=', '∀ t ∈ J, F t = G t :=', 'a false statement'),
    ('A6c-DI with J implicit', 'cross_integral',
     'theorem cross_integral {J : Set ℝ}', 'theorem cross_integral (J : Set ℝ)',
     'a binder kind (only #same_binders catches it)'),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem cross_integral {J', 'theorem  cross_integral {J')]

# (file, a statement from `theorem` to `:= by`, or a definition through its last line)
PATHS = [
    ('Test/Adr66.lean',
     'theorem crossK_needs_analytic : ¬ ∀ (f V : ℂ → ℂ) (U : Fin 1 → ℂ → ℂ) (c : Fin 1 → ℂ),\n    MeromorphicAt V 0 →\n    (∀ i ∈ (Finset.univ : Finset (Fin 1)), MeromorphicAt (U i) 0 ∧ meromorphicOrderAt (U i) 0 ≠ ⊤) →\n    (f =ᶠ[𝓝[≠] (0 : ℂ)] fun z => deriv V z + ∑ i, c i * logDeriv (U i) z) →\n    ∑ i, c i * (ordZ (U i) 0 : ℂ) = 0 := by'),
    ('Test/Adr66.lean',
     'theorem forced_jump :\n    let c : Fin 2 → ℂ := ![Complex.I, -Complex.I]\n    let θ : Fin 2 → ℝ → ℝ := ![thL, thR]\n    let R := fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,\n      ((c i).re * Real.log ‖(t : ℂ)‖ - (c i).im * θ i t)\n    Tendsto R (𝓝[<] 0) (𝓝 (-(2 * Real.pi))) ∧ Tendsto R (𝓝[>] 0) (𝓝 0) := by'),
    ('Test/Adr66.lean',
     'theorem forced_jump_hyps :\n    (∀ i ∈ (Finset.univ : Finset (Fin 2)),\n      MeromorphicAt ((fun _ z => z : Fin 2 → ℂ → ℂ) i) ((0 : ℝ) : ℂ) ∧\n        meromorphicOrderAt ((fun _ z => z : Fin 2 → ℂ → ℂ) i) ((0 : ℝ) : ℂ) ≠ ⊤) ∧\n    ((fun _ => (0 : ℂ)) =ᶠ[𝓝[≠] ((0 : ℝ) : ℂ)] fun z => deriv (fun _ => (0 : ℂ)) z +\n      ∑ i : Fin 2, (![Complex.I, -Complex.I] : Fin 2 → ℂ) i * logDeriv (fun z : ℂ => z) z) ∧\n    (∀ i : Fin 2, ContArg (Set.Ioo (-1) 0) (fun s : ℝ => (s : ℂ)) ((![thL, thR] : Fin 2 → ℝ → ℝ) i)\n      ∧ ContArg (Set.Ioo 0 1) (fun s : ℝ => (s : ℂ)) ((![thL, thR] : Fin 2 → ℝ → ℝ) i)) := by'),
    ('Test/Adr66.lean',
     'theorem noJump_false : ¬ NoJump := by'),
    ('Test/Adr66.lean',
     'theorem globalNoCont_false : ¬ GlobalNoCont := by'),
    ('Test/Adr66.lean',
     'theorem globalNoLattice_false : ¬ GlobalNoLattice := by'),
    ('Test/Adr66.lean',
     'theorem no_antideriv_inv : ¬ ∃ F : ℝ → ℝ,\n    ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (realValAt t (.inv .x)) t := by'),
    ('Test/Adr66.lean',
     'theorem cont_not_cond :\n    ContinuousAt (fun t => realValAt t (.exp (.log .x))) (-1) ∧\n      ¬ ∀ cd ∈ (Expr.exp (.log .x)).conditions, cd.RealHoldsAt (-1) := by'),
    ('Test/Adr66.lean',
     'theorem cont_not_cond_interval :\n    (∀ t ∈ Set.Ioo (-2 : ℝ) (-1),\n      HasDerivAt (fun s : ℝ => -(s * s) / 2) (realValAt t (.exp (.log .x))) t) ∧\n    ∀ t ∈ Set.Ioo (-2 : ℝ) (-1), ¬ ∀ cd ∈ (Expr.exp (.log .x)).conditions, cd.RealHoldsAt t := by'),
    ('Test/Adr66.lean',
     'theorem removable_not_cont :\n    Tendsto (fun t => realValAt t (.mul .x (.inv .x))) (𝓝[≠] 0) (𝓝 1) ∧\n      ¬ ContinuousAt (fun t => realValAt t (.mul .x (.inv .x))) 0 ∧\n      ¬ ∀ cd ∈ (Expr.mul .x (.inv .x)).conditions, cd.RealHoldsAt 0 := by'),
    ('Test/Adr66.lean',
     'theorem path_cross_excl : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),\n    ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧\n      ∀ t ≠ 0, F t = t * t / 2 - Real.log 2 := by'),
    ('Test/Adr66.lean',
     'theorem crossRe_false : ¬ CrossRe := by'),
    ('Test/Adr66.lean',
     "theorem path_cross_pair : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),\n    (∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧\n      (F 1 - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))\n          (fun _ α s => thJ α s) 1) -\n        (F (-1) - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))\n          (fun _ α s => thJ α s) (-1)) = -(2 * Real.pi)) ∧\n    (∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,\n      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →\n        ContArg (Set.univ \\ {0}) (fun s : ℝ => (s : ℂ)) (θ' rs α)) ∧\n      ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧\n      ∀ t ≠ 0, F t = realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))\n        θ' t) ∧\n    ¬ ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧\n      ∀ t ≠ 0, F t = realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))\n        (fun _ α s => thJ α s) t := by"),
    ('Test/Adr66.lean',
     "theorem path_cross_pair2 : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),\n    c.roots = [rsPair o.n, rsPair o.n] ∧\n    (∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧\n      (F 1 - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))\n          (fun _ α s => thJ α s) 1) -\n        (F (-1) - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))\n          (fun _ α s => thJ α s) (-1)) = -(4 * Real.pi)) ∧\n    (∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,\n      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →\n        ContArg (Set.univ \\ {0}) (fun s : ℝ => (s : ℂ)) (θ' rs α)) ∧\n      ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧\n      ∀ t ≠ 0, F t = realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ))\n        θ' t) := by"),
    ('Test/Adr66.lean',
     'theorem even_order_no_jump :\n    ∃ Lm Lp : ℝ, Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,\n        (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re * Real.log ‖((t : ℂ)) ^ 2‖ -\n          ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im * (fun _ => (0 : ℝ)) t)) (𝓝[<] 0) (𝓝 Lm) ∧\n      Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,\n        (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re * Real.log ‖((t : ℂ)) ^ 2‖ -\n          ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im * (fun _ => (0 : ℝ)) t)) (𝓝[>] 0) (𝓝 Lp) ∧\n      Lm = Lp := by'),
    ('Test/Adr66.lean',
     'theorem lattice_multiplicity : ∃ (o : RepOut),\n    let c1 : TowerIntegralCert o.T o.top := ⟨0, [], [rsPair o.n]⟩\n    let c2 : TowerIntegralCert o.T o.top := ⟨0, [], [rsPair o.n, rsPair o.n]⟩\n    2 * Real.pi ∈ jumpLattice c1 ∧ 2 * Real.pi ∉ jumpLattice c2 ∧ 4 * Real.pi ∈ jumpLattice c2 := by'),
    ('Test/Adr66.lean',
     "theorem exact_removes_jump : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),\n    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,\n      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →\n        ContArg (Set.univ \\ {0}) (fun s : ℝ => (s : ℂ)) (θ' rs α)) ∧\n      ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →\n        realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ)) θ' t =\n          t * t / 2 - 2 * Real.pi := by"),
    ('Test/Adr66.lean',
     'theorem even_order_nonzero :\n    ∃ Lm Lp : ℝ, Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,\n        (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re *\n          Real.log ‖(![fun s : ℝ => (s : ℂ) ^ 2, fun s : ℝ => (s : ℂ) ^ 2 * ((s : ℂ) + Complex.I)] :\n            Fin 2 → ℝ → ℂ) i t‖ -\n          ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im *\n            (![fun _ => (0 : ℝ), fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)] : Fin 2 → ℝ → ℝ) i t))\n        (𝓝[<] 0) (𝓝 Lm) ∧\n      Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,\n        (((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).re *\n          Real.log ‖(![fun s : ℝ => (s : ℂ) ^ 2, fun s : ℝ => (s : ℂ) ^ 2 * ((s : ℂ) + Complex.I)] :\n            Fin 2 → ℝ → ℂ) i t‖ -\n          ((![Complex.I, -Complex.I] : Fin 2 → ℂ) i).im *\n            (![fun _ => (0 : ℝ), fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)] : Fin 2 → ℝ → ℝ) i t))\n        (𝓝[>] 0) (𝓝 Lp) ∧\n      Lm = Real.pi / 2 ∧ Lp = Real.pi / 2 := by'),
    ('Test/Adr66.lean',
     "theorem path_x_headline : ∃ (rc : RepCert) (o : RepOut) (h : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr .x = .ran rc o h (.integral c hc) ∧\n    ∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ, ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧\n      ∀ t, F t = realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0) θ' t ∧\n        F t = t * t / 2 := by"),
    ('Test/Kernel/Adr66Quad.lean',
     'theorem ctlQX_ok : ctlQX = true := by'),
    ('Test/Kernel/Adr66Quad.lean',
     "theorem path_cross_quad : ∃ (rc : RepCert) (o : RepOut) (_ : repOf e2x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),\n    (∀ t ≠ 0, realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s)\n      (fun _ α s => θQ α s) t = 2 * Real.arctan t - Real.pi) ∧\n    (∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t e2x) t) ∧\n      (F 1 - realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s)\n          (fun _ α s => θQ α s) 1) -\n        (F (-1) - realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s)\n          (fun _ α s => θQ α s) (-1)) = 0) ∧\n    (∃ θ' : RootSumX o.n → ℂ → ℝ → ℝ,\n      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →\n        ContArg (Set.univ \\ {0}) (fun s : ℝ => (s : ℂ) * s + α * s) (θ' rs α)) ∧\n      ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t e2x) t) ∧\n      ∀ t ≠ 0, F t = realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) * s + α * s)\n        θ' t) := by"),
    ('Test/Adr66.lean',
     'def NoJump : Prop :=\n  ∀ (c : Fin 2 → ℂ) (θ : Fin 2 → ℝ → ℝ),\n    (∀ i : Fin 2, ContArg (Set.Ioo (-1) 0) (fun s : ℝ => (s : ℂ)) (θ i) ∧\n      ContArg (Set.Ioo 0 1) (fun s : ℝ => (s : ℂ)) (θ i)) →\n    (∑ i : Fin 2, c i = 0) →\n    ∃ L : ℝ, Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,\n        ((c i).re * Real.log ‖(t : ℂ)‖ - (c i).im * θ i t)) (𝓝[<] 0) (𝓝 L) ∧\n      Tendsto (fun t : ℝ => ((0 : ℂ)).re + ∑ i : Fin 2,\n        ((c i).re * Real.log ‖(t : ℂ)‖ - (c i).im * θ i t)) (𝓝[>] 0) (𝓝 L)'),
    ('Test/Adr66.lean',
     'def GlobalNoCont : Prop :=\n  ∀ {J Z : Set ℝ} (_ : IsOpen J) (_ : IsPreconnected J) {f R : ℝ → ℝ}\n    (_ : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) (_ : ∀ t ∈ J \\ Z, HasDerivAt R (f t) t)\n    (Λ : AddSubgroup ℝ) (_ : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] z) (𝓝 Lm) ∧\n      Tendsto R (𝓝[>] z) (𝓝 Lp) ∧ Lp - Lm ∈ Λ),\n    ∃ F : ℝ → ℝ, ∀ t ∈ J, HasDerivAt F (f t) t'),
    ('Test/Adr66.lean',
     'def GlobalNoLattice : Prop :=\n  ∀ {J Z : Set ℝ} (_ : IsOpen J) (_ : IsPreconnected J) {f R : ℝ → ℝ} (_ : ContinuousOn f J)\n    (_ : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) (_ : ∀ t ∈ J \\ Z, HasDerivAt R (f t) t)\n    (Λ : AddSubgroup ℝ) (_ : ∀ z ∈ J, z ∈ Z → ∃ Lm Lp : ℝ, Tendsto R (𝓝[<] z) (𝓝 Lm) ∧\n      Tendsto R (𝓝[>] z) (𝓝 Lp)),\n    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (f t) t) ∧\n      ∀ t₁ ∈ J \\ Z, ∀ t₂ ∈ J \\ Z, (F t₂ - R t₂) - (F t₁ - R t₁) ∈ Λ'),
    ('Test/Adr66.lean',
     'def CrossRe : Prop :=\n  ∀ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)\n    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)))\n    (_ : ∀ s (hs : s ∈ (Set.univ : Set ℝ)),\n      IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))\n    (θ : RootSumX o.n → ℂ → ℝ → ℝ)\n    (_ : RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2))\n    (_ : c.logs = [])\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep (Set.univ \\ {0})\n      (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (fun s => (s : ℂ)))\n    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →\n      ContArg (Set.univ \\ {0}) (fun s : ℝ => (s : ℂ)) (θ rs α)),\n    ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (realValAt t .x) t) ∧\n      ∀ t₁ ∈ Set.univ \\ {(0 : ℝ)}, ∀ t₂ ∈ Set.univ \\ {(0 : ℝ)}, ∃ k : RootSumX o.n → ℂ → ℤ,\n        (F t₂ - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ)) θ t₂) -\n          (F t₁ - realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ s => (s : ℂ)) θ t₁)\n          = -(2 * Real.pi) * (c.roots.map fun rs => ∑ α ∈ rootsC rs, (k rs α : ℝ) * α.re).sum'),
    ('Test/Adr66.lean',
     'def ctlPairX : Bool :=\n  match integrateExpr .x with\n  | .ran _ o _ (.integral c _) =>\n      checkTowerIntegral o.T o.top ⟨c.v, c.logs, rsPair o.n :: c.roots⟩ &&\n      decide (c.v = Lvl.x o.n * Lvl.x o.n / 2) && c.logs.isEmpty && c.roots.isEmpty &&\n      decide ((rsPair o.n).R.natDegree = 2) && decide ((rsPair o.n).R.coeff 0 = 1) &&\n      decide ((rsPair o.n).R.coeff 1 = 0) && decide ((rsPair o.n).R.coeff 2 = 1) &&\n      decide ((rsPair o.n).S.natDegree = 0) && decide ((rsPair o.n).S.coeff 0 = Lvl.x o.n)\n  | _ => false'),
    ('Test/Adr66.lean',
     'def ctlPair2X : Bool :=\n  match integrateExpr .x with\n  | .ran _ o _ (.integral c _) =>\n      checkTowerIntegral o.T o.top ⟨c.v, c.logs, rsPair o.n :: rsPair o.n :: c.roots⟩ &&\n      decide (c.v = Lvl.x o.n * Lvl.x o.n / 2) && c.logs.isEmpty && c.roots.isEmpty &&\n      decide ((rsPair o.n).R.natDegree = 2) && decide ((rsPair o.n).R.coeff 0 = 1) &&\n      decide ((rsPair o.n).R.coeff 1 = 0) && decide ((rsPair o.n).R.coeff 2 = 1) &&\n      decide ((rsPair o.n).S.natDegree = 0) && decide ((rsPair o.n).S.coeff 0 = Lvl.x o.n)\n  | _ => false'),
    ('Test/Adr66.lean',
     'def ctlExcl : Bool :=\n  match integrateExpr .x with\n  | .ran _ o _ (.integral _ _) =>\n      checkTowerIntegral o.T o.top\n        ⟨Lvl.x o.n * Lvl.x o.n / 2, [((1 : ℚ), Lvl.x o.n), ((-1 : ℚ), 2 * Lvl.x o.n)], []⟩ &&\n      decide (2 * Lvl.x o.n ≠ Lvl.x o.n)\n  | _ => false'),
    ('Test/Adr66.lean',
     'def rsPair (n : ℕ) : RootSumX n :=\n  ⟨PQ [1, 0, 1], PL [Lvl.x n], PQ [1], PQ [0, -1/2], PL [1], Lvl.x n, 0, 1, PL [0, 1], 0⟩'),
    ('Test/Kernel/Adr66Quad.lean',
     'def ctlQX : Bool :=\n  match integrateExpr e2x with\n  | .ran _ o _ (.integral _ _) =>\n      checkTowerIntegral o.T o.top ⟨0, [], [rsQ o.n]⟩ &&\n      decide ((rsQ o.n).R.natDegree = 2) && decide ((rsQ o.n).R.coeff 0 = 1) &&\n      decide ((rsQ o.n).R.coeff 1 = 0) && decide ((rsQ o.n).R.coeff 2 = 1) &&\n      decide ((rsQ o.n).S.natDegree = 1) && decide ((rsQ o.n).S.coeff 0 = Lvl.x o.n * Lvl.x o.n) &&\n      decide ((rsQ o.n).S.coeff 1 = Lvl.x o.n)\n  | _ => false'),
    ('Test/Kernel/Adr66Quad.lean',
     'def rsQ (n : ℕ) : RootSumX n :=\n  let x := Lvl.x n\n  ⟨PQ [1, 0, 1], PL [x * x, x], PQ [1], PQ [0, -1/2], PL [x, -1], x * x * x + x, PL [-x], 1,\n    PL [x, 2 * x * x + 1], PL [-x, -1]⟩'),
    ('Test/Kernel/Adr66Quad.lean',
     'def e2x : Expr := .mul (.rat 2) (.inv (.add (.mul .x .x) (.rat 1)))'),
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
    k = texts["Test/Kernel/Adr66Quad.lean"]
    # 1. path_cross_quad's closed form changed
    old = "(fun _ α s => θQ α s) t = 2 * Real.arctan t - Real.pi) ∧"
    bad = k.replace(old, "(fun _ α s => θQ α s) t = 2 * Real.arctan t) ∧", 1)
    if bad == k or not path_check({**texts, "Test/Kernel/Adr66Quad.lean": bad}):
        fails.append("path control (path_cross_quad's closed form changed) was not rejected")
    t = texts["Test/Adr66.lean"]
    # 2. lattice_multiplicity's non-membership dropped
    old = "2 * Real.pi ∈ jumpLattice c1 ∧ 2 * Real.pi ∉ jumpLattice c2 ∧ 4 * Real.pi ∈ jumpLattice c2"
    bad = t.replace(old, "2 * Real.pi ∈ jumpLattice c1 ∧ 4 * Real.pi ∈ jumpLattice c2", 1)
    if bad == t or not path_check({**texts, "Test/Adr66.lean": bad}):
        fails.append("path control (lattice_multiplicity's non-membership dropped) was not rejected")
    # 3. even_order_nonzero's limit values dropped
    old = "      Lm = Real.pi / 2 ∧ Lp = Real.pi / 2 := by"
    bad = t.replace(old, "      Lm = Lp := by", 1)
    if bad == t or not path_check({**texts, "Test/Adr66.lean": bad}):
        fails.append("path control (even_order_nonzero's values dropped) was not rejected")
    # 4. path_cross_excl's statement in the wrong file
    ex = [s for f, s in PATHS if s.startswith("theorem path_cross_excl :")][0]
    if ex not in t:
        fails.append("path control: no path_cross_excl statement")
    else:
        moved = {**texts, "Test/Adr66.lean": t.replace(ex, "", 1),
                 "Test/Kernel/Adr66Quad.lean": k + "\n" + ex}
        if not path_check(moved):
            fails.append("path control (path_cross_excl moved to the kernel file) was not rejected")
    return fails


def block(src, name):
    """The span of the statement `name` in the check file: its `-- ` comment to the next one."""
    i = src.index(f"\ntheorem {name} ") + 1
    j = src.find("\n-- ", i)
    return i, (len(src) if j < 0 else j)


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr66Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr66_statements-", dir=SCRATCH))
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
        print("Adr66Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr66Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"definitions), 4 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
