"""Negative control for Test/Adr69StatementsB.lean, and its path-test statement check (run: python3 scripts/test_adr69b_statements.py).

ADR 0069's statement checks for stages from §28 on, split from `scripts/test_adr69_statements.py` (lead, 2026-12-17,
ADR 0069 §29.13: that script's sequential compiles reached the trust-base step's 900 s limit). The rows, pins and path
pins moved unchanged; the code is that script's. Each perturbed copy must **fail** to compile, and the unmodified
copy (and a whitespace-only change) must pass (CLAUDE.md rules 9, 9b). Every statement perturbation is a false
statement (the reason is given; checklist item 12), a different statement, or a binder change. Copies are compiled
from the repo root in a fresh per-run directory ~/scratch/test_adr69b_statements-XXXXXXXX/ (rule 8), removed when the
run passes and kept when it fails.

Stage τ (§28, signed off §28.8) adds pins of D-τN and D-τT, copies of its signed statements (less the false
`rootFn_rational`) and of τ-N′ `rootFn_rational'`, `comp_hnz'`, `rootFn_rational_den` (signed off §28.10), 11 controls, and path pins on
`Test/Adr69Tau.lean`.

Stage sq (§29, signed off §29.11) adds pins of D-SA … D-SX (`compV`, `compT` per constructor), copies of its nine signed
statements and of the five Hyp-Re corollaries (signed by shape), 8 controls (among them Sq-RE with the router's answer
decoupled from its checks, §29.11's condition), and path pins on `Test/Adr69Sq.lean` and `Test/Kernel/Adr69Sq*.lean`.

Stage g0k (§31, signed off §31.10; G0K-X amended with `checkSrcK`, §31.11) adds pins of D-GA … D-GE, copies of its six
signed statements, 8 controls (four false statements, each proved false in the tests: G0K-H without the radicand
clause, G0K-Z without `checkParamK`, G0K-X without `checkSrcK`, G0K-R⁺ without `0 < d`), and path pins on
`Test/Adr69G0K.lean` and `Test/Kernel/Adr69G0K.lean`.

**The path-test statement check.** `path_check` asserts that each pinned statement and `#guard` occurs verbatim,
exactly once, in its file. Its negative controls: `rootFn_rsC5`'s value changed and `probe_reduced_den_false` renamed
(`Test/Adr69Tau.lean`), and the sq kernel file's `#guard` dropped, must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr69StatementsB.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('D-τN pin with ∃ c for ∀ c (a different body: a constant τ passes it)', None,
     'NonConstAt s τ = ∀ c : ℂ, ∃ᶠ w in 𝓝[≠] s, τ w ≠ c := rfl', 'NonConstAt s τ = ∃ c : ℂ, ∃ᶠ w in 𝓝[≠] s, τ w ≠ c := rfl',
     'a different body'),
    ('D-τT pin with τ dropped (a different body)', None,
     'termsComp T τ = T.map fun cu => (cu.1, fun w => cu.2 (τ w)) := rfl', 'termsComp T τ = T.map fun cu => (cu.1, cu.2) := rfl',
     'a different body'),
    ('τ-C without the chain rule (false: τ = 2z, v = x, no logs: certValAt is (2X)′ = 2, the mutant reads 1)',
     'germ_certValAt_comp', 'deriv (fun u => lvlFn v (τ u)) w', 'deriv (lvlFn v) (τ w)', 'a false statement'),
    ('τ-H reading a at w (false: τ = 2z, a = x, φ x = [2z], lvlFn x w = w)', 'germ_lvlFn_comp',
     'GermOf s (fun w => lvlFn a (τ w)) (φ a)', 'GermOf s (fun w => lvlFn a w) (φ a)', 'a false statement'),
    ('τ-N without NonConstAt (false: C1, τ ≡ 0, p = X, q = 1)', 'comp_eventually_ne', ' (hnc : NonConstAt s τ)', '',
     'a false statement'),
    ('τ-E without t ∉ range ℂ (false: C2, t = 0)', 'evalAt_eq_hom', ' (ht : t ∉ (algebraMap ℂ (M s)).range)', '',
     'a false statement'),
    ('τ-NC without t ∉ range ℂ (false: C3, a constant germ)', 'nonConst_of_germ',
     ' (ht : t ∉ (algebraMap ℂ (M s)).range)', '', 'a false statement'),
    ('τ-HK without hc (false: C4, ℚ(i) with ψ honest for σC read against conj ∘ σC)', 'germ_lvlKFn_comp',
     ' (hc : ∀ c : k, ψ (LvlK.const c) = algebraMap ℂ (M s) (σ c))', '', 'a false statement'),
    ('τ-H with φ implicit', 'germ_lvlFn_comp', '(φ : Lvl 0 →+* M s)', '{φ : Lvl 0 →+* M s}', 'a binder change'),
    ("τ-N′ without q ≠ 0 (a different statement: vacuous with q = 0, ctl_ratOff_without_q_ne_zero)", "rootFn_rational'",
     'q ≠ 0 ∧ ', '', 'a different statement'),
    ('τ-N′ with the explicit denominator dropped (false: rsC5 of Test/Adr69Tau.lean, rootFn = 1 + z⁻¹ off 0, no polynomial)', 'rootFn_rational_den',
     'rootFn rs α z = p.eval z / (∏ k ∈ Finset.range (N + 1), D k).eval z', 'rootFn rs α z = p.eval z', 'a false statement'),
    # ADR 0069 §29 (the sq stage, signed off §29.11)
    ("Sq-H without SqAlong's radicand clause (false: ctl_sq_along_without_radicand, P = [x], Y = 1)", 'sq_along',
     '(hY : SqAlong inp.P J Y)', '(hY : ∀ i < inp.P.length, ∀ t ∈ J, AnalyticAt ℂ (Y i) t)', 'a false statement'),
    ('Sq-Z without checkIndep (false: ctl_sq_hnz_without_indep, P = [x²], a − b·y = x − x)', 'sq_hnz',
     '(h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true)',
     '(h : checkSrcQ inp && checkAllComps inp c = true)', 'a false statement'),
    ("SqEAlong pin with pointwise equality (§19.3's withdrawn form)", None,
     'sqSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)) := rfl',
     'sqSrcFn inp Y t = cval (toK e) t ∧ cval (toK e) t = (realValAt t e : ℂ)) := rfl', 'a different statement'),
    ('SqRAlong pin without its real-value clause', None,
     '(∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧\n    FormB J (cval (toK e)) (sqV inp c Y) (sqTerms inp c Y)) := rfl',
     'FormB J (cval (toK e)) (sqV inp c Y) (sqTerms inp c Y)) := rfl', 'a different statement'),
    ('Re-B without hg (false: ctl_formRe_without_hg, g = 0, G = 1)', 'formRe_of_formB',
     ' (hB : FormB J g V T)\n    (hg : ∀ t ∈ J, g t = (G t : ℂ))', ' (hB : FormB J g V T)', 'a false statement'),
    ('Sq-H with Y explicit', 'sq_along', '{Y : ℕ → ℂ → ℂ} (hY : SqAlong', '(Y : ℕ → ℂ → ℂ) (hY : SqAlong', 'a binder change'),
    ('FormRe pinned with a complex antiderivative', None,
     '∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (G t) t) ∧\n    ∀ ℓ, ContLogLF T J Z ℓ →\n      (∀ t ∈ J \\ Z, ∀ᶠ y in 𝓝 t, F y - (antiLF V T ℓ y).re',
     '∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (G t) t) ∧\n    ∀ ℓ, ContLogLF T J Z ℓ →\n      (∀ t ∈ J \\ Z, ∀ᶠ y in 𝓝 t, F y - (antiLF V T ℓ y).re',
     'a different definition'),
    ("Sq-RE with the router's answer decoupled from the checks (§29.11's condition: hc no longer the answer's)", 'sq_e_formB',
     '(hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))',
     '(r : SqResult (p.toSq s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s r)))))',
     'a different statement'),
    # ADR 0069 §31 (g0k, signed off §31.10; G0K-X amended §31.11)
    ("G0K-H without PowAlong's radicand clause (false: ctl_g0k_along_without_radicand, y² = x, Y = 1)", 'g0k_along',
     '(hY : PowAlong inp.n inp.a J Y)', '(hY : ∀ t ∈ J, AnalyticAt ℂ Y t)', 'a false statement'),
    ('G0K-Z without checkParamK (false: ctl_g0k_hnz_without_param, coord = [0], τ ≡ 0)', 'g0k_hnz',
     '(hc : checkParamK inp w = true) ', '', 'a false statement'),
    ('G0K-X without checkSrcK (false: ctl_bridge_without_src, log(x)/√x; the unamended statement, §31.11)', 'g0k_bridge_evX',
     ' (hs : checkSrcK (p.toG0K o.s) w = true)', '', 'a false statement'),
    ('G0K-R⁺ without 0 < d (false: ctl_real_pos_neg, √(−3x²+4x+2), d = −3, at t₀ = 2/3)', 'g0k_e_real_pos',
     '(hd : 0 < o.d) ', '', 'a false statement'),
    ("G0KEAlong pin with pointwise equality (§19.3's withdrawn form)", None,
     'g0kSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)) := rfl',
     'g0kSrcFn inp Y t = cval (toK e) t ∧ cval (toK e) t = (realValAt t e : ℂ)) := rfl', 'a different statement'),
    ('SibG0K pin without its σ clause (the constants unpinned)', None,
     '((R.srcVal inp.src.f : K) : L) = e.eval S X ∧ ∀ c : k, ((R.ρ (LvlK.const c) : K) : L) = algebraMap ℂ L (σ c)) :=',
     '((R.srcVal inp.src.f : K) : L) = e.eval S X) :=', 'a different definition'),
    ('G0K-H with σ implicit', 'g0k_along', '(σ : k →+* ℂ) {J : Set ℝ}', '{σ : k →+* ℂ} {J : Set ℝ}', 'a binder change'),
    ("G0K-R⁺ with the router's answer decoupled from the checks (as Sq-RE's control)", 'g0k_e_real_pos',
     '(hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))',
     '(r : G0KResult (p.toG0K o.s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o r)))))',
     'a different statement'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem lvlFn_comp_mero :', 'theorem  lvlFn_comp_mero :')]

# (file, a statement from `theorem` to `:=`, or a `#guard` line)
T = 'Test/Adr69Tau.lean'
PATHS = []
PATHS += [('Test/Adr69Tau.lean', s) for s in ['theorem ctl_comp_without_nonconst :', 'theorem ctl_evalAt_without_ht :',
    'theorem ctl_nonConst_without_ht :', 'theorem ctl_lvlKFn_without_hc :', 'theorem ctl_rootFn_rational_false :\n    ¬ ∀ (rs : RootSumX 0) (α : ℂ), ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, rootFn rs α z = p.eval z / q.eval z :=',
    'theorem rootFn_rsC5 (z : ℂ) : rootFn rsC5 1 z = 1 + z⁻¹ :=', 'theorem sq_not_const : Analytic.X (0 : ℂ) ^ 2 ∉ (algebraMap ℂ (M 0)).range :=', 'theorem rootFn_rsP_zero : rootFn rsP 1 0 = 0 :=', 'theorem probe_reduced_den_false :', 'theorem probe_unreduced_den :', 'theorem ctl_ratOff_without_q_ne_zero :']]
PATHS += [('Test/Adr69Sq.lean', s) for s in ['theorem ctl_sq_along_without_radicand : ¬ ∀ (inp : SqInput) (c : SqCert),',
    'theorem ctl_sq_hnz_without_indep : ¬ ∀ (inp : SqInput) (c : SqCert),',
    'theorem ctl_formRe_without_hg : ¬ ∀ (J : Set ℝ) (g V : ℂ → ℂ) (T : LTerms) (G : ℝ → ℝ),',
    'theorem formRe_zero_false : ¬ FormRe (Set.Ioo 0 1) (fun _ => 1) (fun _ => 0) [] :=',
    'theorem sqAlong_zero_false : ¬ SqAlong [xL] (Set.Ioo 0 1) (fun _ _ => 0) :=',
    'theorem probe_k0 (c : IndepCert) : checkIndep [] c = false :=',
    'theorem probe_zero_radicand : checkIndep [0] ⟨[(0, 1)], []⟩ = false :=',
    'theorem probe_square_radicand : checkIndep [xL ^ 2] ⟨[(0, 1)], []⟩ = false :=',
    'theorem probe_repeated_inside : checkIndep [(xL - 1) ^ 2 * (xL + 1)] ⟨[(0, 1)], []⟩ = false :=',
    'theorem probe_repeated_across : checkIndep [xL, xL] ⟨[(0, 1), (0, 1)], [(1, 0)]⟩ = false :=',
    'theorem no_branch_at_zero : ¬ ∃ Y : ℂ → ℂ, AnalyticAt ℂ Y 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), Y z ^ 2 = z :=',
    'theorem probe_conditions_fail_at_zero : ¬ ∀ cd ∈ eSqrtX.conditions, cd.RealHoldsAt 0 :=',
    'theorem formB_empty (g V : ℂ → ℂ) (T : LTerms) : FormB ∅ g V T :=',
    '#guard isRefusedR (rischSq (fun _ => some cAllZero) inpC)']]
PATHS += [('Test/Kernel/Adr69Sq.lean', s) for s in ['theorem kernel_P : (toXYk e).map XYkProblem.P = some sqIn.P :=',
    'theorem kernel_IS : (checkIndep sqIn.P sqCLit.indep && checkSrcQ sqIn) = true :=',
    'theorem kernel_A : checkAllComps sqIn sqCLit = true :=', '#guard isSqIntegral (routeExpr2 pr pr2 e)',
    'theorem path_sq (prF : ProducerF) (prG : ProducerGC) (p : XYkProblem)']]
PATHS += [('Test/Kernel/Adr69SqK1.lean', s) for s in ['theorem probe_k1_sq : FormB (Set.Ioo (-1) 1) (sqSrcFn inp1 Y1) (sqV inp1 c1 Y1) (sqTerms inp1 c1 Y1) :=',
    'theorem probe_k1_agree (F : ℝ → ℂ)', 'theorem probe_k1_g0 (pr2 : Producers2)', '#guard isG0Integral (routeExpr pr e1)',
    '#guard isIntegralR (rischSq (fun _ => some c1) inp1)']]
PATHS += [('Test/Adr69G0K.lean', s) for s in ['theorem ctl_g0k_along_without_radicand :',
    'theorem ctl_g0k_hnz_without_param :', 'theorem ctl_bridge_without_src :',
    'theorem probe_zero_radicand :', 'theorem probe_square_radicand :', 'theorem probe_nodal :',
    'theorem probe_overlap_g0k :', 'theorem probe_overlap_agree (F : ℝ → ℂ)', 'theorem g0kEAlong_empty',
    '#guard !isRefusedK (rischG0K (fun _ => some wY) inpY)']]
PATHS += [('Test/Kernel/Adr69G0K.lean', s) for s in ['theorem kernel_pos :', 'theorem kernel_neg :',
    'theorem path_g0k_pos (prF : ProducerF)', 'theorem path_g0k_neg (prF : ProducerF)',
    'theorem ctl_real_pos_neg (p : XYProblem) (hp : toXY e = some p) (σ : QF (-3) →+* ℂ) :']]
PATHS += [('Test/Kernel/Adr69SqLog.lean', s) for s in ['theorem sq_along_log : FormB (Set.Ioi 0) (sqSrcFn sqIn Yb) (sqV sqIn sqC Yb) (sqTerms sqIn sqC Yb) :=']]
FILES = sorted({f for f, _ in PATHS})


def path_check(texts):
    """Each path-test statement and `#guard` occurs exactly once in its file. Returns failures."""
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
    controls = [
        ("rootFn_rsC5's value changed", 'theorem rootFn_rsC5 (z : ℂ) : rootFn rsC5 1 z = 1 + z⁻¹ :=',
         'theorem rootFn_rsC5 (z : ℂ) : rootFn rsC5 1 z = 1 + z :='),
        ("probe_reduced_den_false renamed", 'theorem probe_reduced_den_false :', 'theorem probe_reduced_den_false\' :'),
        ("the sq kernel file's #guard dropped", '#guard isSqIntegral (routeExpr2 pr pr2 e)', '-- dropped'),
    ]
    for name, old, new in controls:
        # the control's file: the pinned file whose text contains the pattern (exactly one must)
        hits = [f for f, t in texts.items() if old in t]
        if len(hits) != 1:
            fails.append(f"path control ({name}): its pattern is in {len(hits)} files, not 1")
            continue
        f = hits[0]
        bad = texts[f].replace(old, new, 1)
        if bad == texts[f] or not path_check({**texts, f: bad}):
            fails.append(f"path control ({name}) was not rejected")
    return fails


def block(src, name):
    """The span of the statement `name` in the check file: its `-- ` comment to the next one."""
    i = src.index(f"\ntheorem {name} ") + 1
    j = src.find("\n-- ", i)
    return i, (len(src) if j < 0 else j)


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr69Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr69b_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out or "sorry" in out:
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
        print("Adr69StatementsB negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr69StatementsB negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 3 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
