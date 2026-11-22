"""Negative control for Test/Adr46Statements.lean, and the path-test statement check (run: python3 scripts/test_adr46_statements.py).

`Test/Adr46Statements.lean` restates ADR 0046's signed-off statements (the structure forms
`g0_germ_struct`, `hyp_germ_struct`, `hypB_germ_struct`, `hypK_germ_struct`; the headlines
`g0_germ`, `g0_germ3`, `hyp_germ3`, `hypB_germ3`, `hypK_germ3` and their `_base` forms; the
excluded-point lemmas; the helpers they rest on), with body pins of every definition A7 signs off
(`nzB`, `nzK`, `PairBranches`, `antiHyp`, `antiHypB`, `antiHypK`, `KHyps`, `G0GermReads`, `embOf`,
`HypGermReads`, `HypBGermReads`, `HypKGermReads`), each proved by the repository lemma of the same
name, with `type_of%` `rfl` and `#same_binders` comparisons. This script shows the check has teeth
(CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy
(and a whitespace-only change) must pass. On the pattern of `scripts/test_adr42_statements.py`
(logic unchanged; rows and file names are ADR 0046's). Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr46_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept for inspection when it fails.

**The path-test statement check.** The test files cannot be imported, so `path_check` asserts that
the signed-off statements of `path_g0` (`Test/Adr46Path.lean`) and `path_hyp`, `path_hypB`,
`path_hypK` (`Test/Kernel/Adr46{Hyp,HypB,HypK}.lean`), from `theorem` to `:=` / `:= by`, occur
verbatim in those files, exactly once. Their conclusions name the run's complete certificate
(`r.fullCert = some f`) and its nondegeneracy. Negative controls: `path_hyp`'s nondegeneracy
(`f.odd ≠ 0`) dropped, `path_hypB`'s `r.fullCert = some f` dropped, `path_g0`'s `hr` dropped, and
`path_hypK`'s statement moved to `Test/Adr46.lean` must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr46Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('nzB pin: c = 0 terms kept (review L-1 undone)',
     '    nzB logs =\n    logs.filter fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0) := rfl',
     '    nzB logs =\n    logs.filter fun l => decide (l.a ≠ 0) && decide (l.b ≠ 0) := rfl',
     'a different body'),
    ('nzK pin: every term kept (mutant H11)',
     '    nzK logs =\n    logs.filter fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0) := rfl',
     '    nzK logs =\n    logs.filter fun _ => true := rfl',
     'a different body'),
    ('PairBranches pin: the branch is the argument itself (mutant H1)',
     '    ∀ l ∈ logs, lp l ∈ AnG z₀ ∧ expAn z₀ (lp l) = u l ∧ lm l ∈ AnG z₀ ∧ expAn z₀ (lm l) = v l := Iff.rfl',
     '    ∀ l ∈ logs, lp l ∈ AnG z₀ ∧ lp l = u l ∧ lm l ∈ AnG z₀ ∧ expAn z₀ (lm l) = v l := Iff.rfl',
     'a different body'),
    ('PairBranches pin: without the conjugate branch\'s analyticity (mutant H2, equivalent for the headlines)',
     '    ∀ l ∈ logs, lp l ∈ AnG z₀ ∧ expAn z₀ (lp l) = u l ∧ lm l ∈ AnG z₀ ∧ expAn z₀ (lm l) = v l := Iff.rfl',
     '    ∀ l ∈ logs, lp l ∈ AnG z₀ ∧ expAn z₀ (lp l) = u l ∧ expAn z₀ (lm l) = v l := Iff.rfl',
     'a different body (argued equivalent by meaning; the body pin catches it)'),
    ('PairBranches pin: the conjugate branch a log of u (mutant H3)',
     '    ∀ l ∈ logs, lp l ∈ AnG z₀ ∧ expAn z₀ (lp l) = u l ∧ lm l ∈ AnG z₀ ∧ expAn z₀ (lm l) = v l := Iff.rfl',
     '    ∀ l ∈ logs, lp l ∈ AnG z₀ ∧ expAn z₀ (lp l) = u l ∧ lm l ∈ AnG z₀ ∧ expAn z₀ (lm l) = u l := Iff.rfl',
     'a different body'),
    ('antiHyp pin: without the odd part (mutant H4)',
     '    antiGerm z₀ φ f.base ℓ ρ + φ f.odd * Y := rfl',
     '    antiGerm z₀ φ f.base ℓ ρ := rfl',
     'a different body'),
    ('antiHyp pin: without the even part, the pre-amendment gap (mutant H5)',
     '    antiGerm z₀ φ f.base ℓ ρ + φ f.odd * Y := rfl',
     '    φ f.odd * Y := rfl',
     'a different body'),
    ('antiHypB pin: the pair as lp + lm (mutant H6)',
     '((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * (lp l - lm l)).sum := rfl',
     '((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * (lp l + lm l)).sum := rfl',
     'a different body'),
    ('antiHypB pin: every log coefficient 1 (mutant H7)',
     '((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * (lp l - lm l)).sum := rfl',
     '((nzB f.logs).map fun l => (lp l - lm l)).sum := rfl',
     'a different body'),
    ('antiHypK pin: every log coefficient 1 (mutant H9)',
     '    ((nzK f.logs).map fun l => φk (LvlK.const l.c) * (lp l - lm l)).sum := rfl',
     '    ((nzK f.logs).map fun l => (lp l - lm l)).sum := rfl',
     'a different body'),
    ('KHyps pin: hlogA outside D.A',
     '      mk z₀ (L a) h.meromorphicAt ∈ D.A) :=\n  ⟨h.hL, h.hnz, h.hexp, h.hlogA⟩',
     '      mk z₀ (L a) h.meromorphicAt ∉ D.A) :=\n  ⟨h.hL, h.hnz, h.hexp, h.hlogA⟩',
     'a different field'),
    ('embOf pin: the outer inclusion only composed twice',
     '    embOf z₀ F K\' =\n    F.val.comp K\'.val := rfl',
     '    embOf z₀ F K\' =\n    F.val.comp (K\'.val.comp (AlgHom.id ℂ K\')) := rfl',
     'a provably equal body (rfl still holds): a positive check of the pin form'),
    ('G0GermReads pin: the existence half dropped (mutant G3)',
     '    G0GermReads e inp ic z₀ L D ↔\n    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,\n    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),\n      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : OrigRealization inp ℂ K,\n        ι (R.srcVal inp.src.f) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧',
     '    G0GermReads e inp ic z₀ L D ↔\n    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,\n    True ∧',
     'a different body'),
    ('G0GermReads pin: the antiderivative without root sums (mutant G1)',
     '          (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := Iff.rfl',
     '          (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ (fun _ _ => 0))′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := Iff.rfl',
     'a different body'),
    ('HypGermReads pin: embeddings not commuting with the derivation (mutant H12)',
     '    HypGermReads z₀ e inp f L D ↔\n    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,\n    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),\n      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,\n        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧\n    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),\n      (∀ a : K, ι a′ = (ι a)′) → ∀ R',
     '    HypGermReads z₀ e inp f L D ↔\n    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,\n    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),\n      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,\n        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧\n    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),\n      ∀ R',
     'a different body'),
    ('HypKGermReads pin: realizations over Q only (HypRealization, not HypRealizationK)',
     '      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealizationK k inp ℂ K,',
     '      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,',
     'a different body (or ill-typed)'),
    ('g0_germ_struct for any v1 certificate (no hic; mutant G5)',
     '    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) {z₀ : ℂ}\n',
     '    {z₀ : ℂ}\n',
     'a stronger statement than proved'),
    ('g0_germ_struct for any embedding (no hι; mutant G6)',
     '    {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)\n    (hι : ∀ a : K, ι a′ = (ι a)′) (R : OrigRealization inp ℂ K)',
     '    {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)\n    (R : OrigRealization inp ℂ K)',
     'a stronger, false statement'),
    ('hyp_germ_struct: the source value plus 1',
     '    (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by',
     '    (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal + 1 := by',
     'a false statement'),
    ('hypB_germ_struct: pair branches over every log term (D-NZ dropped in the hypothesis)',
     '    (hp : PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))',
     '    (hp : PairBranches z₀ f.logs (fun l => ι (R.ev l.a + R.ev l.b * R.y))',
     'a different statement (the vacuous form)'),
    ('hypK_germ_struct for any k (no IsAlgebraic)',
     '    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)\n    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))\n    (inp : HypInput) {f : HypKFull k inp}\n    (hf : (rischHypK',
     '    (prodA : HypInput → Option HypCert)\n    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))\n    (inp : HypInput) {f : HypKFull k inp}\n    (hf : (rischHypK',
     'a stronger statement than proved'),
    ('hyp_germ3 for any Hyp answer (no hf; mutant H14)',
     '    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hyp p hp nq hq s r)\n    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f)',
     '    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hyp p hp nq hq s r)\n    {f : HypFull (nq.q.toHyp s)}',
     'a stronger, false statement'),
    ('hypB_pair_ne_zero over every log term',
     '    ∀ l ∈ nzB f.logs, R.ev l.a + R.ev l.b * R.y ≠ 0 ∧ R.ev l.a - R.ev l.b * R.y ≠ 0 := by',
     '    ∀ l ∈ f.logs, R.ev l.a + R.ev l.b * R.y ≠ 0 ∧ R.ev l.a - R.ev l.b * R.y ≠ 0 := by',
     'a false statement (a = b = 0 terms)'),
    ('route3_model without KHyps',
     '    (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :\n    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,\n    ∃ hFs',
     '    (D : ExpDomain z₀) :\n    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,\n    ∃ hFs',
     'a stronger, false statement'),
    ('certVal_map with psi implicit',
     'theorem certVal_map {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* K)',
     'theorem certVal_map {n : ℕ} {T : Tower n} {g : Lvl n} {ψ : Lvl n →+* K}',
     'a binder kind (only #same_binders catches it)'),
    ('emb_ne_zero without its omit line',
     'omit [Differential K] in\n',
     '',
     'different binders (an extra Differential instance)'),
]
# the embOf row is a positive check (a provably equal body): it must pass, so move it to HONEST
EMB = [r for r in PERTURB if r[0].startswith('embOf pin')][0]
PERTURB = [r for r in PERTURB if not r[0].startswith('embOf pin')]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem hyp_germ3 (pr', 'theorem  hyp_germ3 (pr'),
          (EMB[0], EMB[1], EMB[2])]

# (file, the signed-off statement text from `theorem` to `:=` / `:= by`)
PATHS = [('Test/Adr46Path.lean', 'theorem path_g0 (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored)\n    (c : ParamCert) (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)\n    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))\n    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)\n    (hr : routeExpr3 pr pr2 e = .base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic)))))\n    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hK : KHyps e z₀ L D) :\n    G0GermReads e (p.toG0 s) ic z₀ L D :='), ('Test/Kernel/Adr46Hyp.lean', 'theorem path_hyp (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)\n    (s : HypStored) (r : HypResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hyp p hp nq hq s r)\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ f.odd ≠ 0 ∧\n      ∀ (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀), KHyps e z₀ L D →\n        HypGermReads z₀ e (nq.q.toHyp s) f L D := by'), ('Test/Kernel/Adr46HypB.lean', 'theorem path_hypB (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)\n    (s : HypStored) (r : HypBResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hypB p hp nq hq s r)\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ nzB f.logs ≠ [] ∧\n      ∀ (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀), KHyps e z₀ L D →\n        HypBGermReads z₀ e (nq.q.toHyp s) f L D := by'), ('Test/Kernel/Adr46HypK.lean', 'theorem path_hypK (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)\n    (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))\n    (hr : routeExpr3 pr pr2 e = .hypK p hp nq hq s o r) (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ nzK f.logs ≠ [] ∧\n      ∀ (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀), KHyps e z₀ L D →\n        HypKGermReads z₀ e (nq.q.toHyp s) f L D := by')]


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
    def must_fail(label, f, old, new):
        t = texts[f]
        bad = t.replace(old, new, 1)
        if bad == t or not path_check({**texts, f: bad}):
            fails.append(f"path control ({label}) was not rejected")
    must_fail("path_hyp's nondegeneracy dropped", "Test/Kernel/Adr46Hyp.lean",
              "r.fullCert = some f ∧ f.odd ≠ 0 ∧", "r.fullCert = some f ∧")
    must_fail("path_hypB's run certificate dropped", "Test/Kernel/Adr46HypB.lean",
              "∃ f, r.fullCert = some f ∧ nzB f.logs ≠ [] ∧", "∃ f, nzB f.logs ≠ [] ∧")
    must_fail("path_g0's hr dropped", "Test/Adr46Path.lean",
              "    (hr : routeExpr3 pr pr2 e = .base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic)))))\n", "")
    k = texts["Test/Kernel/Adr46HypK.lean"]
    stmt = [s for f, s in PATHS if f == "Test/Kernel/Adr46HypK.lean"][0]
    moved = {**texts, "Test/Kernel/Adr46HypK.lean": k.replace(stmt, "", 1),
             "Test/Adr46.lean": texts["Test/Adr46.lean"] + "\n" + stmt}
    if not path_check(moved):
        fails.append("path control (path_hypK moved to Test/Adr46.lean) was not rejected")
    return fails


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr46Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr46_statements-", dir=SCRATCH))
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
                            for f in ("Test/Adr46.lean", "Test/Adr46Path.lean", "Test/Kernel/Adr46Hyp.lean",
                                      "Test/Kernel/Adr46HypB.lean", "Test/Kernel/Adr46HypK.lean")})
    if fails:
        print("Adr46Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr46Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed, 4 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
