"""Negative control for Test/Adr42Statements.lean, and the path-test statement check (run: python3 scripts/test_adr42_statements.py).

`Test/Adr42Statements.lean` restates ADR 0042's signed-off statements (D-E′ `toK_eval`,
`toK_defined`; A5a-S `integral_germ_struct`; A5a-S′ `rep_exists`; A5a `integral_germ`; A5a-X
`branch_exists_iff`; A5a-NV `real_principal_hyps`; A5a-R `integral_germ_real`; v2's
`rep_exists_of_kbridge`, `logArg_ne_zero`, `rootArg_ne_zero`, `negq_nonvacuous`,
`negq_integral_nonvacuous`), with body pins of D-E, D-B0 to D-B2, D-A, D-P and D-N, verbatim, each
proved by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy
below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass.
On the pattern of `scripts/test_adr41_statements.py`. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr42_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept for inspection when it fails.

**The path-test statement check** (ADR 0042 review L-1). The test files cannot be imported, so
`path_check` asserts that the signed-off statements of `path_inv_x` and `inv_x_silent_at_zero`
(`Test/Adr42.lean`) and `path_atan` (`Test/Kernel/Adr42Atan.lean`), from `theorem` to `:= by`,
occur verbatim in those files, exactly once. Their conclusions name the run's answer
(`integrateExpr e = .ran rc o h (.integral c hc)`), so a change that drops it, or the real-integrand
conclusion, fails this script. Its negative controls: the run's answer dropped from `path_inv_x`,
the real-integrand conclusion dropped from `path_inv_x`, and `path_atan`'s statement moved to
another file must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr42Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('toK pin: rat q read as 2q (mutant E1)',
     'example (q : ℚ) : toK (.rat q) = .cst (q : QI) := rfl',
     'example (q : ℚ) : toK (.rat q) = .cst ((2 * q : ℚ) : QI) := rfl',
     'a different body'),
    ('toK pin: log read as exp (mutant E2)',
     'example (a : Expr) : toK (.log a) = .log (toK a) := rfl',
     'example (a : Expr) : toK (.log a) = .exp (toK a) := rfl',
     'a different body'),
    ('rootsC pin: the roots of S, not R',
     '    rootsC rs = ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ)).roots.toFinset := rfl',
     '    rootsC rs = ((CompPoly.CPolynomial.toPoly rs.u).map (algebraMap ℚ ℂ)).roots.toFinset := rfl',
     'a different body'),
    ('rootArg pin: S at -alpha (mutant R1)',
     '      ((CompPoly.CPolynomial.toPoly rs.S).map φ).eval (algebraMap ℂ (M z₀) α) := rfl',
     '      ((CompPoly.CPolynomial.toPoly rs.S).map φ).eval (algebraMap ℂ (M z₀) (-α)) := rfl',
     'a different body'),
    ('LogBranches pin: without analyticity (mutant B1)',
     '    LogBranches z₀ φ c ℓ ↔ ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = φ cu.2 := Iff.rfl',
     '    LogBranches z₀ φ c ℓ ↔ ∀ cu ∈ c.logs, expAn z₀ (ℓ cu.2) = φ cu.2 := Iff.rfl',
     'a different body (argued equivalent by meaning; a body pin catches it)'),
    ('RootBranches pin: the branch is S(alpha) itself (mutant B3)',
     '      ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArg z₀ φ rs α :=\n  Iff.rfl',
     '      ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ρ rs α ∈ AnG z₀ ∧ ρ rs α = rootArg z₀ φ rs α :=\n  Iff.rfl',
     'a different body'),
    ('antiGerm pin: without the root sums (mutant A1)',
     '    antiGerm z₀ φ c ℓ ρ = φ c.v + (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum +\n      (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum := rfl',
     '    antiGerm z₀ φ c ℓ ρ = φ c.v + (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum := rfl',
     'a different body'),
    ('antiGerm pin: every log coefficient 1 (mutant A2)',
     '    antiGerm z₀ φ c ℓ ρ = φ c.v + (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum +',
     '    antiGerm z₀ φ c ℓ ρ = φ c.v + (c.logs.map fun cu => ℓ cu.2).sum +',
     'a different body'),
    ('Lprin pin: without the logarithm (mutant P1)',
     'example (a : ExprK QI) (z : ℂ) : Lprin a z = Complex.log (cval a z) := rfl',
     'example (a : ExprK QI) (z : ℂ) : Lprin a z = cval a z := rfl',
     'a different body'),
    ('negq pin: x^2 + 1 (mutant V1)',
     'example : negq = .neg (.add (.mul .x .x) (.rat 1)) := rfl',
     'example : negq = .add (.mul .x .x) (.rat 1) := rfl',
     'a different body'),
    ('zI pin: the real point 0 (mutant V3)',
     'example : zI = 2 * Complex.I := rfl',
     'example : zI = 0 := rfl',
     'a different body'),
    ('negqDom pin: the trivial domain (mutant V2)',
     '    AddSubgroup.closure {mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt} := rfl',
     '    AddSubgroup.closure ∅ := rfl',
     'a different body'),
    ('toK_eval with sigma implicit',
     'theorem toK_eval {L : Type} [Field L] [Differential L] (σ : QI →+* L)',
     'theorem toK_eval {L : Type} [Field L] [Differential L] {σ : QI →+* L}',
     'a binder kind (only #same_binders catches it)'),
    ('A5a-S for any phi (no IsRep; mutant H2; the proof drops the argument too)',
     ['    (φ : Lvl o.n →+* M z₀) (hφ : IsRep e.subterms o.T o.vals S (X z₀) φ)\n    (htop : φ o.top = e.eval S (X z₀)) (ℓ : Lvl o.n → M z₀) (ρ : RootSumX o.n → ℂ → M z₀)\n    (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :\n    (antiGerm z₀ φ c ℓ ρ)′ = e.eval S (X z₀) :=', '  _root_.Risch.Analytic.integral_germ_struct e o c hc z₀ S φ hφ htop ℓ ρ hℓ hρ'],
     ['    (φ : Lvl o.n →+* M z₀)\n    (htop : φ o.top = e.eval S (X z₀)) (ℓ : Lvl o.n → M z₀) (ρ : RootSumX o.n → ℂ → M z₀)\n    (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :\n    (antiGerm z₀ φ c ℓ ρ)′ = e.eval S (X z₀) :=', '  _root_.Risch.Analytic.integral_germ_struct e o c hc z₀ S φ htop ℓ ρ hℓ hρ'],
     'a stronger, false statement'),
    ('A5a without hlogA (mutant H1; the proof drops the argument too)',
     ['      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)\n    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,\n      mk z₀ (L a) h.meromorphicAt ∈ D.A)\n    (φ : Lvl o.n →+* M z₀)', '  _root_.Risch.Analytic.integral_germ e rc o h c hc hr z₀ L D hL hnz hexp hlogA φ hφ htop ℓ ρ hℓ hρ'],
     ['      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)\n    (φ : Lvl o.n →+* M z₀)', '  _root_.Risch.Analytic.integral_germ e rc o h c hc hr z₀ L D hL hnz hexp φ hφ htop ℓ ρ hℓ hρ'],
     'a stronger statement than proved'),
    ('A5a: the germ of the principal reading cval, not cvalL L',
     '    ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,\n      (antiGerm z₀ φ c ℓ ρ)′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt :=\n  _root_.Risch.Analytic.integral_germ ',
     '    ∃ hF : AnalyticAt ℂ (cval (toK e)) z₀,\n      (antiGerm z₀ φ c ℓ ρ)′ = mk z₀ (cval (toK e)) hF.meromorphicAt :=\n  _root_.Risch.Analytic.integral_germ ',
     'a false statement (a non-principal L)'),
    ('A5a-X without g z0 /= 0 (mutant X1)',
     '      ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g z₀, g z₀ ≠ 0 ∧ p = mk z₀ g hg.meromorphicAt :=',
     '      ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g z₀, p = mk z₀ g hg.meromorphicAt :=',
     'a false statement (a zero has no logarithm)'),
    ("A5a-NV without ADR 0026's conditions (the proof drops the argument too)",
     ['theorem real_principal_hyps (r : ℝ) (e : Expr) (h : ∀ s ∈ e.subterms, RealLocal r s) :', '  _root_.Risch.Analytic.real_principal_hyps r e h'],
     ['theorem real_principal_hyps (r : ℝ) (e : Expr) :', '  _root_.Risch.Analytic.real_principal_hyps r e'],
     'a false statement (log x at r = -1)'),
    ('A5a-R without the real-integrand clause (review mutant Y1)',
     '          ∀ᶠ t : ℝ in 𝓝 r, cval (toK e) t = (realValAt t e : ℂ) :=',
     '          True :=',
     "a weaker statement than the library's (type_of% differs)"),
    ("A5a-S'' without hlogA (mutant H3; the proof drops the argument too)",
     ['      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)\n    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,\n      mk z₀ (L a) h.meromorphicAt ∈ D.A) :\n    e.Defined D.toExpLog', '  _root_.Risch.Analytic.rep_exists_of_kbridge e rc o h z₀ L D hL hnz hexp hlogA'],
     ['      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A) :\n    e.Defined D.toExpLog', '  _root_.Risch.Analytic.rep_exists_of_kbridge e rc o h z₀ L D hL hnz hexp'],
     'a stronger statement than proved'),
    ('A5a-D logArg_ne_zero for any certificate (mutant K1; the proof drops the argument too)',
     ['    (hc : checkTowerIntegral T f c = true) {L : Type*} [Field L]', '  _root_.Risch.Analytic.logArg_ne_zero c hc φ'],
     ['    {L : Type*} [Field L]', '  _root_.Risch.Analytic.logArg_ne_zero c φ'],
     'a false statement (logs = [(1, 0)])'),
    ('A5a-D rootArg_ne_zero for any certificate (mutant K2; the proof drops the argument too)',
     ['    (hc : checkTowerIntegral T f c = true) (φ : Lvl n →+* M z₀) :', '  _root_.Risch.Analytic.rootArg_ne_zero z₀ c hc φ'],
     ['    (φ : Lvl n →+* M z₀) :', '  _root_.Risch.Analytic.rootArg_ne_zero z₀ c φ'],
     'a false statement (a root sum with S = 0)'),
    ("A5a-NV' for log(x^2 + 1) at 2i (the argument -3 is off the slit plane)",
     'theorem negq_nonvacuous :\n    (∀ a, ExprK.log a ∈ (toK (.log negq)).subterms →',
     'theorem negq_nonvacuous :\n    (∀ a, ExprK.log a ∈ (toK (.log (.neg negq))).subterms →',
     'a different statement'),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem integral_germ (e', 'theorem  integral_germ (e')]

# (file, the signed-off statement text from `theorem` to `:= by`)
PATHS = [
    ('Test/Adr42.lean',
     'theorem path_inv_x : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧\n    ∃ (φ : Lvl o.n →+* M ((1 : ℝ) : ℂ)) (ℓ : Lvl o.n → M ((1 : ℝ) : ℂ)),\n    LogBranches ((1 : ℝ) : ℂ) φ c ℓ ∧\n    (antiGerm ((1 : ℝ) : ℂ) φ c ℓ (fun _ _ => 0))′ =\n      mk ((1 : ℝ) : ℂ) (fun z => z⁻¹) (analyticAt_id.inv (by norm_num)).meromorphicAt ∧\n    ∀ᶠ t : ℝ in 𝓝 1, (t : ℂ)⁻¹ = ((realValAt t (.inv .x) : ℝ) : ℂ) := by'),
    ('Test/Adr42.lean',
     'theorem inv_x_silent_at_zero : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧\n    ∀ S : ExpLog (M (0 : ℂ)),\n      (∃ φ : Lvl o.n →+* M (0 : ℂ), IsRep (Expr.inv .x).subterms o.T o.vals S (X 0) φ ∧\n        φ o.top = (Expr.inv .x).eval S (X 0)) ∧\n      ∀ φ : Lvl o.n →+* M (0 : ℂ), IsRep (Expr.inv .x).subterms o.T o.vals S (X 0) φ →\n        ¬ ∃ ℓ, LogBranches (0 : ℂ) φ c ℓ := by'),
    ('Test/Kernel/Adr42Atan.lean',
     'theorem path_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),\n    integrateExpr e2 = .ran rc o h (.integral c hc) ∧\n    ∃ (φ : Lvl o.n →+* M ((0 : ℝ) : ℂ)) (ρ : RootSumX o.n → ℂ → M ((0 : ℝ) : ℂ)),\n    RootBranches ((0 : ℝ) : ℂ) φ c ρ ∧ ∃ hF : AnalyticAt ℂ (fun z => (z * z + 1)⁻¹) ((0 : ℝ) : ℂ),\n    (antiGerm ((0 : ℝ) : ℂ) φ c (fun _ => 0) ρ)′ = mk ((0 : ℝ) : ℂ) _ hF.meromorphicAt := by'),
]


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
    t = texts["Test/Adr42.lean"]
    # 1. the run's answer dropped from path_inv_x
    run = "    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧\n    ∃ (φ : Lvl o.n →+* M ((1 : ℝ) : ℂ))"
    bad = t.replace(run, "    ∃ (φ : Lvl o.n →+* M ((1 : ℝ) : ℂ))", 1)
    if bad == t or not path_check({**texts, "Test/Adr42.lean": bad}):
        fails.append("path control (the run's answer dropped) was not rejected")
    # 2. the real-integrand conclusion dropped from path_inv_x
    real = " ∧\n    ∀ᶠ t : ℝ in 𝓝 1, (t : ℂ)⁻¹ = ((realValAt t (.inv .x) : ℝ) : ℂ) := by"
    bad = t.replace(real, " := by", 1)
    if bad == t or not path_check({**texts, "Test/Adr42.lean": bad}):
        fails.append("path control (the real-integrand conclusion dropped) was not rejected")
    # 3. path_atan's statement in the wrong file
    k = texts["Test/Kernel/Adr42Atan.lean"]
    atan = PATHS[2][1]
    if atan not in k:
        fails.append("path control: no path_atan statement")
    else:
        moved = {**texts, "Test/Kernel/Adr42Atan.lean": k.replace(atan, "", 1),
                 "Test/Adr42.lean": t + "\n" + atan}
        if not path_check(moved):
            fails.append("path control (path_atan moved to Test/Adr42.lean) was not rejected")
    return fails


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr42Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr42_statements-", dir=SCRATCH))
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
    fails += path_controls({f: (ROOT / f).read_text(encoding="utf-8")
                            for f in ("Test/Adr42.lean", "Test/Kernel/Adr42Atan.lean")})
    if fails:
        print("Adr42Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr42Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed, 3 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
