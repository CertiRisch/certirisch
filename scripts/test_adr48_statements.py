"""Negative control for Test/Adr48Statements.lean, and the trig path-test statement check (run: python3 scripts/test_adr48_statements.py).

`Test/Adr48Statements.lean` restates ADR 0048's signed-off statements (the scaled structure forms
`g0_germ_struct_w`, `hyp_germ_struct_w`, `hypB_germ_struct_w`, `hypK_germ_struct_w` and the ratio
forms `hypB_germ_struct_wr`, `hypK_germ_struct_wr`; `integral_germ_struct_w`; `trig_model`; the
trig headlines `trig_g0_germ`, `trig_hyp_germ`, `trig_hypB_germ`, `trig_hypK_germ`, their `_base`
forms, the four ratio headlines and `trig_direct_germ`; the lifts; the helpers they rest on, with
`pair_to_ratio` from the re-review's L-2), with body pins of every definition A5b signs off
(`RatioBranches`, `antiHypBr`, `antiHypKr`, `valAlg`, `embS`, `tGerm`, `KHypsK`, `TrigG0Reads`,
`TrigHypReads`, `TrigHypBReads`, `TrigHypKReads`, `TrigHypBReadsR`, `TrigHypKReadsR`,
`TrigDirectReads`), each proved by the repository lemma of the same name, with `type_of%` `rfl` and
`#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change, and a provably equal `embS` body) must pass. On the pattern of
`scripts/test_adr46_statements.py` (logic unchanged; rows and file names are ADR 0048's). Copies are
compiled from the repo root in a fresh per-run directory ~/scratch/test_adr48_statements-XXXXXXXX/
(rule 8), removed when the run passes and kept for inspection when it fails.

**The path-test statement check.** The test files cannot be imported, so `path_check` asserts that
the signed-off statements of `path_trig_g0` (`Test/Adr46Path.lean`) and `path_trig_hyp`,
`path_trig_hypB`, `path_trig_hypK` (`Test/Kernel/Adr46{Hyp,HypB,HypK}.lean`), from `theorem` to
`:=` / `:= by`, occur verbatim in those files, exactly once. Negative controls: `path_trig_hyp`'s
nondegeneracy (`f.odd ≠ 0`) dropped, `path_trig_hypB`'s `r.fullCert = some f` dropped,
`path_trig_g0`'s `hr3` dropped, and `path_trig_hypK`'s statement moved to `Test/Adr48.lean` must
each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr48Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('RatioBranches pin: the ratio inverted (mutant R1)',
     '    ∀ l ∈ logs, lam l ∈ AnG z₀ ∧ expAn z₀ (lam l) = u l / v l := Iff.rfl',
     '    ∀ l ∈ logs, lam l ∈ AnG z₀ ∧ expAn z₀ (lam l) = v l / u l := Iff.rfl',
     'a different body'),
    ('RatioBranches pin: the branch need not be analytic',
     '    ∀ l ∈ logs, lam l ∈ AnG z₀ ∧ expAn z₀ (lam l) = u l / v l := Iff.rfl',
     '    ∀ l ∈ logs, expAn z₀ (lam l) = u l / v l := Iff.rfl',
     'a different body'),
    ('antiHypBr pin: every log coefficient 1 (mutant R2)',
     '    antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + ((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * lam l).sum := rfl',
     '    antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + ((nzB f.logs).map fun l => lam l).sum := rfl',
     'a different body'),
    ('antiHypKr pin: without w·Y (mutant R3)',
     '    antiGerm z₀ φ f.base ℓ ρ + φk f.w * Y +\n    ((nzK f.logs).map fun l => φk (LvlK.const l.c) * lam l).sum := rfl',
     '    antiGerm z₀ φ f.base ℓ ρ +\n    ((nzK f.logs).map fun l => φk (LvlK.const l.c) * lam l).sum := rfl',
     'a different body'),
    ('tGerm pin: the conjugate chart u = exp(-iqz) (mutant P3)',
     '    tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) q) := rfl',
     '    tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) (-q)) := rfl',
     'a different body'),
    ('TrigG0Reads pin: the existence half without w = (t\')^-1 (mutant P1)',
     '    TrigG0Reads e q inp ic z₀ L D ↔\n    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,\n    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)\n        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧',
     '    TrigG0Reads e q inp ic z₀ L D ↔\n    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,\n    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)\n        (w : M z₀), w ≠ 0 ∧',
     'a different body'),
    ('TrigG0Reads pin: the existence half without the scale on the source value (mutant T1)',
     '        ∃ R : OrigRealization inp ℂ K,\n        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧\n        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧',
     '        ∃ R : OrigRealization inp ℂ K,\n        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧\n        ι (R.srcVal inp.src.f) = mk z₀ (cvalL L e) hF.meromorphicAt) ∧',
     'a different body'),
    ('TrigG0Reads pin: the for-all half for w = 0 too (mutant T2, equivalent by meaning; the pin catches it)',
     '      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : OrigRealization inp ℂ K,',
     '      (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : OrigRealization inp ℂ K,',
     'a different body (argued equivalent by meaning; the body pin catches it)'),
    ('TrigHypReads pin: realizations of the x read at t exactly (the offset c dropped)',
     '        ∃ R : HypRealization inp ℂ K,\n        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧\n        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧\n    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),\n      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,\n        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →\n        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),',
     '        ∃ R : HypRealization inp ℂ K,\n        ι (R.ev (Lvl.x 0)) = tGerm D q ∧\n        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧\n    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),\n      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,\n        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →\n        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),',
     'a different body'),
    ('TrigHypBReadsR pin: pair branches in place of ratio branches',
     '          RatioBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))',
     '          PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))',
     'a different body (or ill-typed)'),
    ('TrigDirectReads pin: the existence half without the pullback (mutant D2)',
     '        ∃ ψ : Lvl o.n →+* K, (∀ a, ψ (o.T.D a) = (ψ a)′) ∧ ι (ψ (Lvl.x o.n)) = tGerm D q ∧\n          ι (ψ o.top) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧',
     '        ∃ ψ : Lvl o.n →+* K, (∀ a, ψ (o.T.D a) = (ψ a)′) ∧\n          ι (ψ o.top) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧',
     'a different body'),
    ('KHypsK pin: hlogA outside D.A (mutant K1\'s field)',
     '      mk z₀ (L a) h.meromorphicAt ∈ D.A) :=\n  ⟨h.hL, h.hnz, h.hexp, h.hlogA⟩',
     '      mk z₀ (L a) h.meromorphicAt ∉ D.A) :=\n  ⟨h.hL, h.hnz, h.hexp, h.hlogA⟩',
     'a different field'),
    ('certVal_map_w: the scale dropped (mutant E1)',
     '    ι (certVal ℂ ψ ic) = w * certVal ℂ (ι.toRingHom.comp ψ) ic := by',
     '    ι (certVal ℂ ψ ic) = certVal ℂ (ι.toRingHom.comp ψ) ic := by',
     'a false statement'),
    ('map_logDeriv_w with a implicit',
     'theorem map_logDeriv_w (a : K) :',
     'theorem map_logDeriv_w {a : K} :',
     'a binder kind (only #same_binders catches it)'),
    ('ratioSum_deriv without the conjugates\' nonvanishing',
     '    (hc : ∀ l ∈ logs, (c l)′ = 0) (huv : ∀ l ∈ logs, u l ≠ 0 ∧ v l ≠ 0)\n    (h : RatioBranches z₀ logs u v lam) :',
     '    (hc : ∀ l ∈ logs, (c l)′ = 0)\n    (h : RatioBranches z₀ logs u v lam) :',
     'a stronger statement than proved'),
    ('pair_to_ratio with lp + lm (re-review L-2)',
     '    RatioBranches z₀ logs u v (fun l => lp l - lm l) := by',
     '    RatioBranches z₀ logs u v (fun l => lp l + lm l) := by',
     'a false statement'),
    ('g0_germ_struct_w without the scale on the left (mutant S1)',
     '    w * (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = ι (R.srcVal inp.src.f) := by',
     '    (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = ι (R.srcVal inp.src.f) := by',
     'a false statement'),
    ('integral_germ_struct_w for any certificate (no hc; mutant D1)',
     '    (hc : checkTowerIntegral T f c = true) {z₀ : ℂ} {K : Type} [Field K] [Differential K]',
     '    {z₀ : ℂ} {K : Type} [Field K] [Differential K]',
     'a stronger, false statement'),
    ('ev_x_offset without the constant (mutant P2)',
     '    ∃ c : ℂ, ι x = t + algebraMap ℂ (M z₀) c := by\n  apply _root_.Risch.Analytic.A5b.ev_x_offset',
     '    ι x = t := by\n  apply _root_.Risch.Analytic.A5b.ev_x_offset',
     'a false statement'),
    ('trig_model without KHypsK',
     '    (hp : toTrig e = some p) (hv : (routeExpr3 pr pr2 p.et).verdict = some true) {z₀ : ℂ}\n    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :',
     '    (hp : toTrig e = some p) (hv : (routeExpr3 pr pr2 p.et).verdict = some true) {z₀ : ℂ}\n    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :',
     'a stronger, false statement'),
    ('trig_hyp_germ for any Hyp answer (no hf; mutant H1)',
     '    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r)\n    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f)\n    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :\n    TrigHypReads e p.q (nq.q.toHyp s) f z₀ L D := by',
     '    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r)\n    {f : HypFull (nq.q.toHyp s)}\n    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :\n    TrigHypReads e p.q (nq.q.toHyp s) f z₀ L D := by',
     'a stronger, false statement'),
    ('trig_direct_germ without hr (re-review L-3: unused by the proof, still pinned)',
     '    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))\n    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :\n    TrigDirectReads e p.q o c z₀ L D := by',
     '    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :\n    TrigDirectReads e p.q o c z₀ L D := by',
     'different binders (true, but not the signed-off statement)'),
    ('rischHypK_none_ne_base with any stage-2a producer (mutant N1\'s direction)',
     '    (prodK : HypInput → Option (HypLogCertK k)) (inp : HypInput) (r\' : HypBResult inp) :\n    rischHypK (fun _ => none) (fun _ => none) prodK inp ≠ .base r\' := by',
     '    (prodA : HypInput → Option HypCert) (prodK : HypInput → Option (HypLogCertK k)) (inp : HypInput)\n    (r\' : HypBResult inp) :\n    rischHypK prodA (fun _ => none) prodK inp ≠ .base r\' := by',
     'a stronger statement than proved'),
]
# must still pass (the last: a provably equal body, a positive check of the pin form)
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem trig_hyp_germ (pr', 'theorem  trig_hyp_germ (pr'),
          ('embS pin: the outer inclusion composed with the identity',
           "    embS F w K' =\n    F.val.comp ((valAlg w).comp K'.val) := rfl",
           "    embS F w K' =\n    F.val.comp (((valAlg w).comp K'.val).comp (AlgHom.id ℂ K')) := rfl")]

# (file, the signed-off statement text from `theorem` to `:=` / `:= by`)
PATHS = [('Test/Adr46Path.lean', "theorem path_trig_g0 (p : TrigProblem) (hp : toTrig eK = some p) (pE : XYProblem)\n    (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0) (s : G0Stored) (c : ParamCert)\n    (hc : checkParam (pE.toG0 s) c = true) (hs : checkSrc (pE.toG0 s) c = true)\n    (ic : TowerIntegralCert (pE.toG0 s).T (gOf (pE.toG0 s) c))\n    (hic : checkTowerIntegral (pE.toG0 s).T (gOf (pE.toG0 s) c) ic = true)\n    (hr3 : routeExpr3 pr pr2 p.et =\n      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))\n    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hK : A5b.KHypsK eK z₀ L D) :\n    A5b.TrigG0Reads eK p.q (pE.toG0 s) ic z₀ L D :="), ('Test/Kernel/Adr46Hyp.lean', 'theorem path_trig_hyp (p : TrigProblem) (hp : toTrig eK = some p) (pE : XYProblem)\n    (hpE : toXY p.et = some pE) (nq : NormProblem) (hq : normXY pE = some nq) (s : HypStored)\n    (r : HypResult (nq.q.toHyp s)) (hr3 : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r)\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ f.odd ≠ 0 ∧\n      ∀ (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀), A5b.KHypsK eK z₀ L D →\n        A5b.TrigHypReads eK p.q (nq.q.toHyp s) f z₀ L D := by'), ('Test/Kernel/Adr46HypB.lean', 'theorem path_trig_hypB (p : TrigProblem) (hp : toTrig eK = some p) (pE : XYProblem)\n    (hpE : toXY p.et = some pE) (nq : NormProblem) (hq : normXY pE = some nq) (s : HypStored)\n    (r : HypBResult (nq.q.toHyp s)) (hr3 : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r)\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ nzB f.logs ≠ [] ∧\n      ∀ (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀), A5b.KHypsK eK z₀ L D →\n        A5b.TrigHypBReads eK p.q (nq.q.toHyp s) f z₀ L D := by'), ('Test/Kernel/Adr46HypK.lean', 'theorem path_trig_hypK (p : TrigProblem) (hp : toTrig eK = some p) (pE : XYProblem)\n    (hpE : toXY p.et = some pE) (nq : NormProblem) (hq : normXY pE = some nq) (s : HypStored)\n    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))\n    (hr3 : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r)\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ nzK f.logs ≠ [] ∧\n      ∀ (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀), A5b.KHypsK eK z₀ L D →\n        A5b.TrigHypKReads eK p.q (nq.q.toHyp s) f z₀ L D := by')]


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
    def must_fail_in(label, f, name, old, new):
        # perturb only inside the named theorem's statement (A7's path tests share the files)
        t = texts[f]
        stmt = [s for g, s in PATHS if g == f and s.split()[1] == name][0]
        bad = t.replace(stmt, stmt.replace(old, new, 1), 1)
        if bad == t or not path_check({**texts, f: bad}):
            fails.append(f"path control ({label}) was not rejected")
    must_fail_in("path_trig_hyp's nondegeneracy dropped", "Test/Kernel/Adr46Hyp.lean", "path_trig_hyp",
                 "r.fullCert = some f ∧ f.odd ≠ 0 ∧", "r.fullCert = some f ∧")
    must_fail_in("path_trig_hypB's run certificate dropped", "Test/Kernel/Adr46HypB.lean", "path_trig_hypB",
                 "∃ f, r.fullCert = some f ∧ nzB f.logs ≠ [] ∧", "∃ f, nzB f.logs ≠ [] ∧")
    must_fail_in("path_trig_g0's hr3 dropped", "Test/Adr46Path.lean", "path_trig_g0",
                 "    (hr3 : routeExpr3 pr pr2 p.et =\n      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))\n", "")
    k = texts["Test/Kernel/Adr46HypK.lean"]
    stmt = [s for f, s in PATHS if f == "Test/Kernel/Adr46HypK.lean"][0]
    moved = {**texts, "Test/Kernel/Adr46HypK.lean": k.replace(stmt, "", 1),
             "Test/Adr48.lean": texts["Test/Adr48.lean"] + "\n" + stmt}
    if not path_check(moved):
        fails.append("path control (path_trig_hypK moved to Test/Adr48.lean) was not rejected")
    return fails


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr48Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr48_statements-", dir=SCRATCH))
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
                            for f in ("Test/Adr48.lean", "Test/Adr46Path.lean", "Test/Kernel/Adr46Hyp.lean",
                                      "Test/Kernel/Adr46HypB.lean", "Test/Kernel/Adr46HypK.lean")})
    if fails:
        print("Adr48Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr48Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed, 4 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
