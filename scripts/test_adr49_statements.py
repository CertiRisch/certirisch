"""Negative control for Test/Adr49Statements.lean, and the path-test statement check (run: python3 scripts/test_adr49_statements.py).

`Test/Adr49Statements.lean` restates ADR 0049's signed-off statements (A6-I `mk_inv'`; A6-G
`coherent_of_gens`; A6-G′ `run_gens`; A6-G″ `run_coherent`; A6-G‴ `rootArg_coherent`; A6-Z
`branch_eventually`, `branch_codiscrete`; A6-ZR `run_branches_codiscrete`; A6-NV
`run_branches_exist`; A6-O `conditions_eventually`; A6-NVR `integral_germ_real_nonvacuous`; A6-B0
`log_sub_log`; A6-B `antiGerm_sub_mem_periods`; A6-B′ `sub_antiGerm_const`; A6-C
`integrateC_hasDerivAt_all`), with body pins of D-C (`CohF`) and D-Π (`periods`), verbatim, each
proved by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy
below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass.
On the pattern of `scripts/test_adr42_statements.py`. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr49_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept for inspection when it fails.

**The path-test statement check.** The test files cannot be imported, so `path_check` asserts that
the signed-off statements of the path tests and controls, from `theorem` to `:= by`, occur verbatim
in their files, exactly once: `path_inv_x_a6`, `not_coh_jump`, `not_coh_iso` (review M-1),
`excluded_meets_I`, `one_not_mem_periods` (`Test/Adr49.lean`); `path_atan_a6` and the build's
root-sum A6-B test `branch_change_atan` (`Test/Kernel/Adr49Atan.lean`); `k1_mutant_false` (review
L-2, `Test/Kernel/Adr49K1.lean`). Its negative controls: the run's answer dropped from
`path_inv_x_a6`, its real-integrand clause dropped (review L-5), `branch_change_atan`'s period `−π`
changed to `π`, and `path_atan_a6`'s statement moved to another file must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr49Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('CohF pin: the punctured neighbourhood (v1 mutant C3, review M-1)',
     '      ∀ᶠ s : ℝ in 𝓝 r, ∀ hs : s ∈ I, ∃ h : MeromorphicAt A s, p s hs = mk (s : ℂ) A h :=\n  Iff.rfl',
     '      ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ hs : s ∈ I, ∃ h : MeromorphicAt A s, p s hs = mk (s : ℂ) A h :=\n  Iff.rfl',
     'a different body'),
    ('CohF pin: A chosen per point (mutant C1)',
     '    CohF I p ↔ ∀ r (_ : r ∈ I), ∃ A : ℂ → ℂ,\n      ∀ᶠ s : ℝ in 𝓝 r, ∀ hs : s ∈ I, ∃ h : MeromorphicAt A s, p s hs = mk (s : ℂ) A h :=\n  Iff.rfl',
     '    CohF I p ↔ ∀ r (_ : r ∈ I),\n      ∀ᶠ s : ℝ in 𝓝 r, ∀ hs : s ∈ I, ∃ A : ℂ → ℂ, ∃ h : MeromorphicAt A s, p s hs = mk (s : ℂ) A h :=\n  Iff.rfl',
     'a different body'),
    ('CohF pin: v1 text (the MeromorphicAt A r conjunct back; review L-1)',
     '    CohF I p ↔ ∀ r (_ : r ∈ I), ∃ A : ℂ → ℂ,\n      ∀ᶠ s',
     '    CohF I p ↔ ∀ r (_ : r ∈ I), ∃ A : ℂ → ℂ, MeromorphicAt A r ∧\n      ∀ᶠ s',
     'a different body (equivalent, but not the signed-off text)'),
    ('periods pin: without 2πi (mutant B1)',
     '      AddSubgroup.closure ({p | ∃ cu ∈ c.logs, p = 2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ)} ∪\n        {p | ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, p = 2 * Real.pi * Complex.I * α}) := rfl',
     '      AddSubgroup.closure ({p | ∃ cu ∈ c.logs, p = ((cu.1 : ℚ) : ℂ)} ∪\n        {p | ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, p = α}) := rfl',
     'a different body'),
    ('periods pin: without the root sums (mutant B2)',
     '      AddSubgroup.closure ({p | ∃ cu ∈ c.logs, p = 2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ)} ∪\n        {p | ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, p = 2 * Real.pi * Complex.I * α}) := rfl',
     '      AddSubgroup.closure {p | ∃ cu ∈ c.logs, p = 2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ)} := rfl',
     'a different body'),
    ('A6-G with I implicit',
     'theorem coherent_of_gens {n : ℕ} (I : Set ℝ)',
     'theorem coherent_of_gens {n : ℕ} {I : Set ℝ}',
     'a binder kind (only #same_binders catches it)'),
    ('A6-G with a weaker generator hypothesis (mutant G1)',
     '      φ s hs (Lvl.gens n i) = mk (s : ℂ) (g i) h.meromorphicAt)\n    (a : Lvl n) : CohF I fun s hs => φ s hs a :=',
     '      φ s hs (Lvl.gens n i) = mk (s : ℂ) (g i) h.meromorphicAt ∨ True)\n    (a : Lvl n) : CohF I fun s hs => φ s hs a :=',
     'a stronger, false statement'),
    ("A6-G' without ADR 0026's conditions (mutant R1)",
     '    ∃ g : Fin (o.n + 1) → ℂ → ℂ, ∀ i (r : ℝ), (∀ cd ∈ e.conditions, cd.RealHoldsAt r) →\n      ∀ φ',
     '    ∃ g : Fin (o.n + 1) → ℂ → ℂ, ∀ i (r : ℝ),\n      ∀ φ',
     'a stronger, false statement'),
    ('A6-Z without hne (mutant Z1; the proof drops the argument too)',
     ['theorem branch_codiscrete (I : Set ℝ) {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hI : IsOpen I) (hp : CohF I p)\n    (hne : ∀ s (hs : s ∈ I), p s hs ≠ 0) :', '  _root_.Risch.Analytic.A6.branch_codiscrete I hI hp hne'],
     ['theorem branch_codiscrete (I : Set ℝ) {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hI : IsOpen I) (hp : CohF I p) :', '  _root_.Risch.Analytic.A6.branch_codiscrete I hI hp'],
     'a stronger, false statement (the zero family)'),
    ('A6-ZR: every point of I has branches (mutant Z2)',
     '        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2} ∈ codiscreteWithin I) ∧',
     '        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2} ∈ Filter.principal I) ∧',
     'a false statement (excluded_meets_I)'),
    ('A6-NV at r itself (mutant N1)',
     '    {r : ℝ} (hr : r ∈ I) :\n    ∀ᶠ s : ℝ in 𝓝[≠] r, ∃ hs : s ∈ I,',
     '    {r : ℝ} (hr : r ∈ I) :\n    ∀ᶠ s : ℝ in 𝓝 r, ∃ hs : s ∈ I,',
     'a stronger, false statement'),
    ('A6-O for every t (mutant E1)',
     '    ∀ᶠ t : ℝ in 𝓝 r, ∀ cd ∈ e.conditions, cd.RealHoldsAt t :=',
     '    ∀ t : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt t :=',
     'a false statement'),
    ('A6-NVR without the real-integrand clause (mutant N3, review L-5)',
     '            ∀ᶠ t : ℝ in 𝓝 s, cval (toK e) t = (realValAt t e : ℂ) :=',
     '            True :=',
     "a weaker statement than the library's"),
    ('A6-B across two maps (mutant B4)',
     "    (hρ : RootBranches z₀ φ c ρ) (hρ' : RootBranches z₀ φ c ρ') :\n    ∃ p ∈ periods c, antiGerm z₀ φ c ℓ ρ - antiGerm z₀ φ c ℓ' ρ' = algebraMap ℂ (M z₀) p :=",
     "    (hρ : RootBranches z₀ φ c ρ) (hρ' : RootBranches z₀ φ c ρ') (φ' : Lvl n →+* M z₀) :\n    ∃ p ∈ periods c, antiGerm z₀ φ c ℓ ρ - antiGerm z₀ φ' c ℓ' ρ' = algebraMap ℂ (M z₀) p :=",
     'a stronger, false statement'),
    ('A6-B: the difference zero (no periods)',
     "    ∃ p ∈ periods c, antiGerm z₀ φ c ℓ ρ - antiGerm z₀ φ c ℓ' ρ' = algebraMap ℂ (M z₀) p :=",
     "    antiGerm z₀ φ c ℓ ρ - antiGerm z₀ φ c ℓ' ρ' = 0 :=",
     'a false statement (branch_change_nonzero)'),
    ('A6-B0 without ha (the proof drops the argument too)',
     ['theorem log_sub_log (z₀ : ℂ) {a b : M z₀} (ha : a ∈ AnG z₀) (hb : b ∈ AnG z₀)', '  _root_.Risch.Analytic.A6.log_sub_log z₀ ha hb h'],
     ['theorem log_sub_log (z₀ : ℂ) {a b : M z₀} (hb : b ∈ AnG z₀)', '  _root_.Risch.Analytic.A6.log_sub_log z₀ hb h'],
     'a stronger, false statement (expAn is 0 off AnG)'),
    ("A6-C with only e's conditions (mutant K1, review L-2)",
     '    (hr : ∀ cd ∈ e.conditions ++ G.conditions, cd.RealHoldsAt r) :',
     '    (hr : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :',
     'a stronger, false statement (k1_mutant_false)'),
    ('A6-I: the inverse read as the germ itself',
     '    (mk z₀ A h)⁻¹ = mk z₀ A⁻¹ h.inv :=',
     '    (mk z₀ A h)⁻¹ = mk z₀ A h :=',
     'a false statement'),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem run_gens (e', 'theorem  run_gens (e')]

# (file, the signed-off statement text from `theorem` to `:= by`)
PATHS = [
    ('Test/Adr49.lean',
     'theorem path_inv_x_a6 : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧\n    (∀ φ : ∀ s : ℝ, s ∈ Set.Ioi (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ Set.Ioi (0 : ℝ)),\n        IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →\n      {s : ℝ | ∀ hs : s ∈ Set.Ioi (0 : ℝ),\n        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)} ∈\n          codiscreteWithin (Set.Ioi (0 : ℝ)) ∧\n      ∀ s (hs : s ∈ Set.Ioi (0 : ℝ)), ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)) ∧\n    ∀ᶠ s : ℝ in 𝓝[≠] 1, ∃ φ : Lvl o.n →+* M (s : ℂ),\n      IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧\n      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),\n        LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧\n        ∃ hF : AnalyticAt ℂ (cval (toK (.inv .x))) s,\n          (antiGerm (s : ℂ) φ c ℓ ρ)′ = mk (s : ℂ) (cval (toK (.inv .x))) hF.meromorphicAt ∧\n          ∀ᶠ t : ℝ in 𝓝 s, cval (toK (.inv .x)) t = ((realValAt t (.inv .x) : ℝ) : ℂ) := by'),
    ('Test/Adr49.lean',
     'theorem not_coh_jump : ¬ CohF Set.univ fun s _ => jump s := by'),
    ('Test/Adr49.lean',
     'theorem not_coh_iso : ¬ CohF Set.univ fun s _ => iso s := by'),
    ('Test/Adr49.lean',
     'theorem excluded_meets_I : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),\n    ((1 : ℚ), Lvl.x o.n) ∈ c.logs ∧\n    ∀ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),\n        IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →\n      (0 : ℝ) ∉ {s : ℝ | ∀ hs : s ∈ (Set.univ : Set ℝ),\n        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)} ∧\n      {s : ℝ | ∀ hs : s ∈ (Set.univ : Set ℝ),\n        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)} ∈\n          codiscreteWithin (Set.univ : Set ℝ) := by'),
    ('Test/Adr49.lean',
     'theorem one_not_mem_periods : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧ (1 : ℂ) ∉ periods c := by'),
    ('Test/Kernel/Adr49Atan.lean',
     'theorem path_atan_a6 : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.roots ≠ [] ∧\n    (∀ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),\n      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),\n        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →\n      ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, {s : ℝ | ∀ hs : s ∈ (Set.univ : Set ℝ),\n        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α} ∈\n          codiscreteWithin (Set.univ : Set ℝ)) ∧\n    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∃ φ : Lvl o.n →+* M (s : ℂ),\n      IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧\n      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),\n        LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧\n        ∃ hF : AnalyticAt ℂ (cval (toK e2)) s,\n          (antiGerm (s : ℂ) φ c ℓ ρ)′ = mk (s : ℂ) (cval (toK e2)) hF.meromorphicAt ∧\n          ∀ᶠ t : ℝ in 𝓝 s, cval (toK e2) t = (realValAt t e2 : ℂ) := by'),
    ('Test/Kernel/Adr49Atan.lean',
     "theorem branch_change_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr e2 = .ran rc o h (.integral c hc) ∧\n    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∃ (φ : Lvl o.n →+* M (s : ℂ)) (ℓ : Lvl o.n → M (s : ℂ))\n      (ρ ρ' : RootSumX o.n → ℂ → M (s : ℂ)),\n      LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧ RootBranches (s : ℂ) φ c ρ' ∧\n      antiGerm (s : ℂ) φ c ℓ ρ' - antiGerm (s : ℂ) φ c ℓ ρ =\n        algebraMap ℂ (M (s : ℂ)) (-Real.pi) ∧\n      (-(Real.pi : ℂ)) ∈ periods c := by"),
    ('Test/Kernel/Adr49K1.lean',
     'theorem k1_mutant_false\n    (H : ∀ (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ} {hsample},\n      integrateC e G x₀ = .integral c s hw hid hfam p hsample → ∀ r : ℝ,\n      (∀ cd ∈ e.conditions, cd.RealHoldsAt r) →\n      HasDerivAt (fun t => realValAt t G) (realValAt r e) r) : False := by'),
]
FILES = sorted({f for f, _ in PATHS})


def path_check(texts):
    """Each signed-off path-test statement occurs exactly once in its file. Returns failures."""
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
    t = texts["Test/Adr49.lean"]
    # 1. the run's answer dropped from path_inv_x_a6
    run = "    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧\n    (∀ φ : ∀ s : ℝ, s ∈ Set.Ioi"
    bad = t.replace(run, "    (∀ φ : ∀ s : ℝ, s ∈ Set.Ioi", 1)
    if bad == t or not path_check({**texts, "Test/Adr49.lean": bad}):
        fails.append("path control (the run's answer dropped) was not rejected")
    # 2. the real-integrand clause dropped from path_inv_x_a6 (review L-5)
    real = " ∧\n          ∀ᶠ t : ℝ in 𝓝 s, cval (toK (.inv .x)) t = ((realValAt t (.inv .x) : ℝ) : ℂ) := by"
    bad = t.replace(real, " := by", 1)
    if bad == t or not path_check({**texts, "Test/Adr49.lean": bad}):
        fails.append("path control (the real-integrand clause dropped) was not rejected")
    k = texts["Test/Kernel/Adr49Atan.lean"]
    # 3. branch_change_atan's period changed to pi
    per = "        algebraMap ℂ (M (s : ℂ)) (-Real.pi) ∧\n      (-(Real.pi : ℂ)) ∈ periods c := by"
    bad = k.replace(per, "        algebraMap ℂ (M (s : ℂ)) (Real.pi) ∧\n      ((Real.pi : ℂ)) ∈ periods c := by", 1)
    if bad == k or not path_check({**texts, "Test/Kernel/Adr49Atan.lean": bad}):
        fails.append("path control (the period -pi changed to pi) was not rejected")
    # 4. path_atan_a6's statement in the wrong file
    atan = [s for f, s in PATHS if s.startswith("theorem path_atan_a6")][0]
    if atan not in k:
        fails.append("path control: no path_atan_a6 statement")
    else:
        moved = {**texts, "Test/Kernel/Adr49Atan.lean": k.replace(atan, "", 1),
                 "Test/Adr49.lean": t + "\n" + atan}
        if not path_check(moved):
            fails.append("path control (path_atan_a6 moved to Test/Adr49.lean) was not rejected")
    return fails


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr49Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr49_statements-", dir=SCRATCH))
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
    for name, old, new, why in PERTURB:
        olds, news = (old, new) if isinstance(old, list) else ([old], [new])
        bad = [o for o in olds if src.count(o) != 1]
        if bad:
            fails.append(f"{name}: a pattern does not occur exactly once (the file changed?): {bad[0][:60]!r}")
            continue
        text = src
        for o, n in zip(olds, news):
            text = text.replace(o, n)
        rc, out = compile_copy(work, name, text)
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    fails += path_controls({f: (ROOT / f).read_text(encoding="utf-8") for f in FILES})
    if fails:
        print("Adr49Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr49Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements), "
          f"4 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
