"""Negative control for Test/Adr72Statements.lean, and its path-test statement check (run: python3 scripts/test_adr72_statements.py).

ADR 0072 (F1: one real semantics for printed formulas; provisional, §7). The check file pins D-F1-E (the recursor),
D-F1-R, D-F1-V, D-F1-D, D-F1-X (constructor by constructor), D-F1-O, D-F1-S and its readings, D-F1-W, D-F1-L, D-F1-F,
D-F1-RO, D-F1-A, and copies the four statements F1-E1, F1-E2, F1-U, F1-N in `∀`-form. Each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass (CLAUDE.md rules 9, 9b). Every
perturbation is a different statement or definition (several false: named in the row), or a binder change. Copies are
compiled from the repo root in a fresh per-run directory ~/scratch/test_adr72_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept when it fails. The code is `scripts/test_adr71_statements.py`'s.

**The path-test statement check.** `path_check` asserts that each pinned probe, control and `#guard` occurs verbatim,
exactly once, in `Test/Adr72Printed.lean`. Its negative controls: the root-sum probe renamed, and the probe's root sum
changed, must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr72Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail)
PERTURB = [
    ('F1-U without hI (false on a disconnected I: logarithms may jump by 2πi between components)', 'readsOn_sub_const',
     ' (hI : IsPreconnected I) {F G', ' {F G', 'a different statement'),
    ('F1-U with hI implicit', 'readsOn_sub_const', '(hI : IsPreconnected I)', '{hI : IsPreconnected I}', 'a binder change'),
    ('F1-N without convexity', 'exists_readsOn', ' (hIo : IsOpen I) (hIc : Convex ℝ I)\n', ' (hIo : IsOpen I)\n',
     'a different statement'),
    ('F1-N without the continuity hypothesis hc (false: a floor coefficient in S has no continuous logarithm)',
     'exists_readsOn', '      (hc : ∀ s ∈ d.sums, ∀ α ∈ s.roots env, ContinuousOn (s.argAt env α) I)\n', '',
     'a different statement'),
    ('F1-E2 one direction only', 'definedAt_ofExpr_iff', ' ↔ ∀ cd ∈ e.conditions', ' → ∀ cd ∈ e.conditions',
     'a different statement'),
    ('D-F1-D arcsin on the closed [−1, 1] (no derivative at ±1)', None, '|a.val env t| < 1', '|a.val env t| ≤ 1',
     'a different definition'),
    ('D-F1-D rpow with base ≥ 0 (√0 defined; no derivative there)', None,
     '(DExpr.rpow a q).DefinedAt env t = (a.DefinedAt env t ∧ 0 < a.val env t)',
     '(DExpr.rpow a q).DefinedAt env t = (a.DefinedAt env t ∧ 0 ≤ a.val env t)', 'a different definition'),
    ('D-F1-W without R ≠ 0 (a sum over the roots of 0 would read 0: ctl_rootSum_zero_R)', None,
     's.polyR env ≠ 0 ∧\n      ∀ t ∈ I', '\n      ∀ t ∈ I', 'a different definition'),
    ('D-F1-A without WellFormed', None, '((∀ s ∈ d.sums, s.WellFormed env I) ∧\n      ∃ F', '((True) ∧\n      ∃ F',
     'a different definition'),
    ('D-F1-RO reading the imaginary part', None, '(d.sums.get j).coefAt α * ℓ j α t).re := rfl',
     '(d.sums.get j).coefAt α * ℓ j α t).im := rfl', 'a different definition'),
    ('D-F1-E without arcsin in the recursor pin', None, ' (∀ a, motive a → motive (.arcsin a)) →', '',
     'a different definition'),
    ('D-F1-V arcsin read as arctan', None, '(DExpr.arcsin a).val env t = Real.arcsin (a.val env t)',
     '(DExpr.arcsin a).val env t = Real.arctan (a.val env t)', 'a different definition'),
    ('D-F1-X with x constant', None, 'DExpr.x.hasX = (true) := rfl', 'DExpr.x.hasX = (false) := rfl',
     'a different definition'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem exists_readsOn :', 'theorem  exists_readsOn :')]

T = 'Test/Adr72Printed.lean'
PATHS = [(T, s) for s in [
    'theorem probe_rootSum (env : ℕ → ℝ) : (dI 1).AntiderivOn env (fun t => -2 / (1 + t ^ 2)) Set.univ := by',
    'theorem ctl_rootSum_wrong_sign (env : ℕ → ℝ) :\n    ¬ (dI (-1)).AntiderivOn env (fun t => -2 / (1 + t ^ 2)) Set.univ := by',
    'theorem ctl_rootSum_zero_R (env : ℕ → ℝ) :\n    dZero.ReadsOn env Set.univ (fun _ => 0) ∧ (∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t) ∧\n      ¬ dZero.AntiderivOn env (fun _ => 0) Set.univ := by',
    'noncomputable def rsI (σ : ℚ) : RootSum := ⟨[.rat 1, .rat 0, .rat 1], C σ * X, [.x, .rat (-1)]⟩',
    'noncomputable def dZero : DForm := ⟨.rat 0, [⟨[.rat 0], X, [.x]⟩]⟩',
    '#guard (DExpr.add (.rat 1) (.sin .x)).hasX',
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
        ("the root-sum probe renamed", 'theorem probe_rootSum (env', 'theorem probe_rootSum\' (env'),
        ("the probe's root sum changed (R = α² − 1)", '⟨[.rat 1, .rat 0, .rat 1], C σ * X', '⟨[.rat (-1), .rat 0, .rat 1], C σ * X'),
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
    f = d / "Adr72Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr72_statements-", dir=SCRATCH))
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
        print("Adr72Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr72Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 2 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
