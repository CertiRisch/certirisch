"""Negative control for Test/Adr74Statements.lean, and its path-test statement check (run: python3 scripts/test_adr74_statements.py).

ADR 0074 (the display checker). The check file pins D-1 `derivD`, D-2 `Cond.Holds` and `defCond`, D-3 `sinE`,
`cosE`, `okMult`, `linX`, `encT`, D-5T `checkT`, and part 2's D-4 `RElt` operations, `encQ`, `radOf`, `encR`,
`witConds`, D-5R `checkR`, `evalQ`, `evalR` by their equations (case by case), and copies D-S1
`derivD_hasDerivAt`, D-S2T `encT_sound`, D-S3T `checkT_antiderivOn`, D-S2R `encR_sound` and D-S3R
`checkR_antiderivOn` in `∀`-form; §17.4's curve variable (`CurveQ`, `IsBranch`, `valY`, `DefinedAtY`, the readings,
`checkC`, `condsC`) by its equations, and `IsBranch.hasDerivAt`, the agreement lemmas, `isBranch_sqrt` and D-YS
`checkC_antiderivAlongY` in `∀`-form; the point check (`atY`, `denQ`, `valQ`, `branchAt`, the tool's `byC`) by its equations,
and `branchAt_sound` and the tool's `byC_branch` in `∀`-form. Each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass (CLAUDE.md rules 9, 9b). Copies
are compiled from the repo root in a fresh per-run directory ~/scratch/test_adr74_statements-XXXXXXXX/ (rule 8),
removed when the run passes and kept when it fails. The code is `scripts/test_adr73_statements.py`'s.

**The path-test statement check.** `path_check` asserts that each pinned `#guard` and test theorem occurs verbatim,
exactly once, in `Test/Adr74Display.lean`. Its negative controls: a target's check changed to a refusal, and
`tan_antiderivOn` renamed, must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr74Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail)
PERTURB = [
    ('D-S1 without the conditions (false: |x| at 0, log at 0)', 'derivD_hasDerivAt', ' (h : CondsAt env t (defCond a))', '',
     'a different statement'),
    ('D-S1 with derivative 2·derivD (false: x)', 'derivD_hasDerivAt', '((derivD a).val env t) t', '(2 * (derivD a).val env t) t',
     'a different statement'),
    ('D-S2T without q ≠ 0', 'encT_sound', '(hq : q ≠ 0) ', '', 'a different statement'),
    ('D-S2T without the conditions (false: 1/(cos x) at π/2)', 'encT_sound', '\n    (hd : CondsAt env t (defCond a))', '',
     'a different statement'),
    ('D-S2T with h implicit', 'encT_sound', '(h : encT q a = some v)', '{h : encT q a = some v}', 'a binder change'),
    ('D-S3T without the integrand\'s conditions', 'checkT_antiderivOn', ' ∧ CondsAt env t (defCond fD))', ')',
     'a different statement'),
    ('D-S3T without the display\'s conditions (false: tan x · cos x at π/2, decision 2)', 'checkT_antiderivOn',
     '(hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD))',
     '(hI : ∀ t ∈ I, CondsAt env t (defCond fD))', 'a different statement'),
    ('D-S3T for 2·the integrand', 'checkT_antiderivOn', '(fun t => fD.val env t) I', '(fun t => 2 * fD.val env t) I',
     'a different statement'),
    ('derivD sin: −cos', None, 'derivD (.sin a) = .mul (.cos a) (derivD a)', 'derivD (.sin a) = .neg (.mul (.cos a) (derivD a))',
     'a different definition'),
    ('derivD tan: sec (no square)', None, 'derivD (.tan a) = .mul (.zpow (.sec a) 2) (derivD a)',
     'derivD (.tan a) = .mul (.sec a) (derivD a)', 'a different definition'),
    ('derivD log|a|: a′·a', None, 'derivD (.log (.abs a)) = .mul (derivD a) (.inv a)', 'derivD (.log (.abs a)) = .mul (derivD a) a',
     'a different definition'),
    ('derivD c·a: drops c', None, 'derivD (.mul (.rat c) a) = .mul (.rat c) (derivD a)', 'derivD (.mul (.rat c) a) = derivD a',
     'a different definition'),
    ('defCond abs: no a ≠ 0', None, 'defCond (.abs a) = .ne0 a :: defCond a', 'defCond (.abs a) = defCond a',
     'a different definition'),
    ('defCond tan: no cos ≠ 0 (decision 2)', None, 'defCond (.tan a) = .cosNe0 a :: defCond a', 'defCond (.tan a) = defCond a',
     'a different definition'),
    ('defCond log: no a > 0', None, 'defCond (.log a) = .pos a :: defCond a', 'defCond (.log a) = defCond a',
     'a different definition'),
    ('Cond.Holds pos as ≥ 0', None, 'Cond.Holds env t (.pos a) = (0 < a.val env t)', 'Cond.Holds env t (.pos a) = (0 ≤ a.val env t)',
     'a different definition'),
    ('sinE: + for −', None, '(LvlK.x 0 ^ (r / q).num - LvlK.x 0 ^ (-(r / q).num)) * (LvlK.const 2 * LvlK.const ι)⁻¹',
     '(LvlK.x 0 ^ (r / q).num + LvlK.x 0 ^ (-(r / q).num)) * (LvlK.const 2 * LvlK.const ι)⁻¹', 'a different definition'),
    ('okMult without r ≠ 0', None, 'okMult q r = (r != 0 && (r / q).den == 1)', 'okMult q r = ((r / q).den == 1)',
     'a different definition'),
    ('checkT without the root-sum test', None, 'checkT d fD = (d.sums.isEmpty &&', 'checkT d fD = (true &&',
     'a different definition'),
    ('D-S2R without p(t) > 0 (false: rpow at p < 0)', 'encR_sound', '(hp : 0 < evalQ p t) ', '', 'a different statement'),
    ('D-S2R without the witnesses\' conditions', 'encR_sound', ' (hw : CondsAt env t (witConds wit))', '',
     'a different statement'),
    ('D-S2R without p\'s denominator', 'encR_sound', ' (hpd : Cond.Holds env t (.denNe0 p))', '', 'a different statement'),
    ('D-S2R without the conditions', 'encR_sound', ' (hd : CondsAt env t (defCond a))', '', 'a different statement'),
    ('D-S2R with n ≥ 1', 'encR_sound', '(hn : 2 ≤ n)', '(hn : 1 ≤ n)', 'a different statement'),
    ('D-S3R without the witnesses\' conditions (decision 2)', 'checkR_antiderivOn', ' ∧\n      CondsAt env t (witConds wit))', ')',
     'a different statement'),
    ('D-S3R for 2·the integrand', 'checkR_antiderivOn', '(fun t => fD.val env t) I', '(fun t => 2 * fD.val env t) I',
     'a different statement'),
    ('RElt.mul without yⁿ = p', None, '(if n ≤ i + j then p else 1)', '(if n ≤ i + j then 1 else 1)', 'a different definition'),
    ('encR inv: an unchecked witness', None, '      else wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]) := rfl',
     '      else wit.head?) := rfl', 'a different definition'),
    ('radOf: an integer power as the radical', None, 'radOf (.rpow a q) = if q.den ≠ 1 then', 'radOf (.rpow a q) = if True then',
     'a different definition'),
    ('checkR without p ≠ 0', None, 'decide (2 ≤ n) && decide (p ≠ 0) &&', 'decide (2 ≤ n) &&', 'a different definition'),
    ('witConds empty', None, 'witConds wit = wit.flatMap fun v => v.map Cond.denNe0', 'witConds wit = []',
     'a different definition'),
    ('evalR: y read as p', None, 'Real.rpow (evalQ p t) ((1 : ℝ) / n) ^ i', 'evalQ p t ^ i', 'a different definition'),
    # ADR 0074 §17.4: the curve variable's meaning and checkC (signed 2026-12-23, amendment (A))
    ('§17.4 IsBranch without the fifth condition (false: hasDerivAt_needs_coeffs)', None,
     ' ∧\n      ∀ t ∈ I, ∀ c ∈ C.F, ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0) := rfl',
     ') := rfl', 'a different definition'),
    ('§17.4 hasDerivAt with +F_x/F_y (false: y² = x)', 'IsBranch.hasDerivAt', 'HasDerivAt yb (-(C.evx t (yb t))',
     'HasDerivAt yb ((C.evx t (yb t))', 'a different statement'),
    ('§17.4 hasDerivAt without the branch', 'IsBranch.hasDerivAt', '(h : IsBranch C I yb) ', '', 'a different statement'),
    ('§17.4 valY reading y as 0', None, 'DExpr.valY env yb t .y = yb t := rfl', 'DExpr.valY env yb t .y = 0 := rfl',
     'a different definition'),
    ('§17.4 AntiderivAlongY without DefinedAtY', None,
     '(d.sums = [] ∧ ∀ t ∈ I,\n      d.main.DefinedAtY env yb t ∧ HasDerivAt', '(d.sums = [] ∧ ∀ t ∈ I,\n      HasDerivAt',
     'a different definition'),
    ('§17.4 checkC without the witness check (W·F_y ≡ 1)', None, ' && eqC C (mulC C (reduce C C.Fy) W) [1] &&', ' &&',
     'a different definition'),
    ('§17.4 condsC without the coefficients\' denominators', None, ' ++ C.F.map Cond.denNe0 ++', ' ++',
     'a different definition'),
    ('§17.4 D-YS without the branch', 'checkC_antiderivAlongY', ' (hb : IsBranch C I yb)', '', 'a different statement'),
    ('§17.4 D-YS without the conditions', 'checkC_antiderivAlongY',
     '\n    (hI : ∀ t ∈ I, ∀ c ∈ condsC d fD C W wit, Cond.HoldsY env yb t c)', '', 'a different statement'),
    ('§17.4 isBranch_sqrt on the whole line (false: no square root of a negative t)', 'isBranch_sqrt', '(Set.Ioi 0)',
     'Set.univ', 'a different statement'),
    ('point: atY keeps y', None, 'Curve.atY y₀ .y = .rat y₀', 'Curve.atY y₀ .y = .y', 'a different definition'),
    ('point: branchAt without F(x₀, y₀) = 0', None,
     '\n      (∑ i : Fin C.F.length, valQ (C.F.get i) x₀ * y₀ ^ (i : ℕ)) == 0 &&', '', 'a different definition'),
    ('point: branchAt without ∂F/∂y ≠ 0', None,
     '\n      (∑ i : Fin C.F.length, (i : ℚ) * valQ (C.F.get i) x₀ * y₀ ^ ((i : ℕ) - 1)) != 0 &&', '',
     'a different definition'),
    ('point: branchAt without the coefficients\' denominators', None, 'C.F.all (fun c => denQ c x₀ != 0) &&\n', '\n',
     'a different definition'),
    ('point: branchAt without the integrand\'s conditions', None, '(defCondY d ++ defCondY f).all', '(defCondY d).all',
     'a different definition'),
    ('point: branchAt_sound without the check (false: F = 0 has no branch)', 'branchAt_sound',
     ' (h : branchAt C x₀ y₀ d f = true)', '', 'a different statement'),
    ('point: branchAt_sound without yb x₀ = y₀', 'branchAt_sound', ' ∧ yb x₀ = y₀', '', 'a different statement'),
    ('point: branchAt_sound without the integrand\'s conditions', 'branchAt_sound',
     ' ∧\n        ∀ c ∈ defCondY f, Cond.HoldsY (Atoms.penv []) yb t c', '', 'a different statement'),
    ('point: byC without its denominators\' check', None,
     ' && (Risch.Tool.Proved.condPolys C W wit).all Risch.Tool.Proved.nzAll', '', 'a different definition'),
    ('point: byC_branch without byC', None, '(h : Risch.Tool.Proved.byC ⟨m, []⟩ f C W wit = true) ', '',
     'a different statement'),
    ('point: byC_branch without the conditions (its first version, which the signature did not cover)', None,
     '\n        (∀ t ∈ Set.Ioo p q, (∀ c ∈ defCondY m, Cond.HoldsY (Atoms.penv []) yb t c) ∧\n'
     '          ∀ c ∈ defCondY f, Cond.HoldsY (Atoms.penv []) yb t c) ∧', '', 'a different statement'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem encT_sound :', 'theorem  encT_sound :')]

T = 'Test/Adr74Display.lean'
PATHS = [(T, s) for s in [
    '#guard checkT (form (.neg (.log (.abs (.cos x))))) (.tan x)',
    '#guard checkT (form (.log (.abs (.sin x)))) (.cot x)',
    '#guard checkT (form (.log (.abs (.add (.sec x) (.tan x))))) (.sec x)',
    '#guard checkT (form (.neg (.log (.abs (.add (.csc x) (.cot x)))))) (.csc x)',
    '#guard !checkT (form (.mul (.rat 2) (.neg (.log (.abs (.cos x)))))) (.tan x)',
    '#guard checkT (form (.mul (.tan x) (.cos x))) (.cos x)',
    '#guard tags (.mul (.tan x) (.cos x)) = ["cosNe0"]',
    'theorem tan_antiderivOn :',
    '#guard checkR (form cheb) chebF wit',
    '#guard !checkR (form cheb) chebF [[aQ * nQ⁻¹, bQ * nQ⁻¹], [0, pQ⁻¹]]',
    '#guard !checkR (form cheb) chebF [[0, 0], [0, 0]]',
    '#guard checkR (form sq) sqF []',
    'theorem sq_antiderivOn :',
]]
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
        ("tan's check refused", '#guard checkT (form (.neg (.log (.abs (.cos x))))) (.tan x)', '#guard !checkT (form (.neg (.log (.abs (.cos x))))) (.tan x)'),
        ("tan_antiderivOn renamed", 'theorem tan_antiderivOn :', 'theorem tan_antiderivOn\' :'),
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
    f = d / "Adr74Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr74_statements-", dir=SCRATCH))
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
        print("Adr74Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr74Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 2 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
