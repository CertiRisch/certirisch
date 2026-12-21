"""Negative control for Test/Adr75Statements.lean, and its path-test statement check (run: python3 scripts/test_adr75_statements.py).

ADR 0075 T0 (completeness of the trig route on rational functions of sin, cos, tan, cot, sec, csc). The check file
pins D-T0 (`T0Expr.argK`, `sinK`, `cosK`, `toK` case by case, `rs`, `invArgs`), D-IS (`InvsNonzero`, `InScopeT0`) and
D-SN (`sentenceT0`, as changed at sign-off), and copies T0-Z (as amended with `hr`), T0-S and T0-T in `∀`-form. Each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr75_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails. The code is
`scripts/test_adr73_statements.py`'s.

**The path-test statement check.** `path_check` asserts that each pinned `#guard` and test theorem occurs verbatim,
exactly once, in `Test/Adr75T0.lean`. Its negative controls: a route answer changed to `false`, and `sin0_eval`
renamed, must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr75Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail)
PERTURB = [
    ('T0-Z without hr (false: sin x·(sin 0x)⁻¹, ADR 0075 "T0-Z amended")', 'invArg_zero_exact',
     '(hr : ∀ r ∈ te.rs, r ≠ 0) ', '', 'a different statement'),
    ('T0-Z first half with ≠ 0', 'invArg_zero_exact', '= some [] → a.toK.eval σ S X = 0)',
     '= some [] → a.toK.eval σ S X ≠ 0)', 'a different statement'),
    ('T0-Z second half without φ injective', 'invArg_zero_exact', '(Function.Injective φ → nf', '(nf',
     'a different statement'),
    ('T0-Z with hr implicit', 'invArg_zero_exact', '(hr : ∀ r ∈ te.rs, r ≠ 0)', '{hr : ∀ r ∈ te.rs, r ≠ 0}',
     'a binder change'),
    ('T0-S answering notElementary', 'routeTrig3_complete_T0', 'verdict = some true', 'verdict = some false',
     'a different statement'),
    ('T0-S without InScopeT0 (false: a constant has no trig node)', 'routeTrig3_complete_T0', '(h : InScopeT0 te) ', '',
     'a different statement'),
    ('T0-T with exponent 1', 'toTrig_T0', 't.1 = 0', 't.1 = 1', 'a different statement'),
    ('T0-T with h implicit', 'toTrig_T0', '(h : InScopeT0 te)', '{h : InScopeT0 te}', 'a binder change'),
    ('argK without i', None, 'T0Expr.argK r = .mul (.cst ι) (.mul (.cst (r : QI)) .x)',
     'T0Expr.argK r = .mul (.cst (r : QI)) .x', 'a different definition'),
    ('sinK with + for −', None, '(.neg (.exp (.neg (T0Expr.argK r))))) (.inv', '(.exp (.neg (T0Expr.argK r)))) (.inv',
     'a different definition'),
    ('cosK with factor 1', None, '(.cst ((1 / 2 : ℚ) : QI)) := rfl', '(.cst ((1 : ℚ) : QI)) := rfl',
     'a different definition'),
    ('toK tan = cos/sin', None, '(T0Expr.tan r).toK = .mul (T0Expr.sinK r) (.inv (T0Expr.cosK r))',
     '(T0Expr.tan r).toK = .mul (T0Expr.cosK r) (.inv (T0Expr.sinK r))', 'a different definition'),
    ('invArgs: tan lists nothing', None, '(T0Expr.tan r).invArgs = [.cos r]', '(T0Expr.tan r).invArgs = []',
     'a different definition'),
    ('invArgs: zpow with k ≤ 0', None, '(if k < 0 then [a] else [])', '(if k ≤ 0 then [a] else [])',
     'a different definition'),
    ('InScopeT0 without r ≠ 0', None, '(te.rs ≠ [] ∧ (∀ r ∈ te.rs, r ≠ 0) ∧ InvsNonzero te)',
     '(te.rs ≠ [] ∧ InvsNonzero te)', 'a different definition'),
    ('InvsNonzero with ≠ none', None, 'nf q (.cst 1) a.toK ≠ some []) := rfl', 'nf q (.cst 1) a.toK ≠ none) := rfl',
     'a different definition'),
    ('sentenceT0 saying the tool finds it (refused at sign-off)', None, "CertiRisch's trig route always finds one",
     'the tool finds it', 'a different definition'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem toTrig_T0 :', 'theorem  toTrig_T0 :')]

T = 'Test/Adr75T0.lean'
PATHS = [(T, s) for s in [
    '#guard !inS (.inv pyth)',
    '#guard !inS (.inv (sub (.mul (.tan 1) (.cos 1)) (.sin 1)))',
    '#guard !inS (.inv (sub (.add (sq (.sin 3)) (sq (.cos 3))) (.add (sq (.sin 2)) (sq (.cos 2)))))',
    '#guard inS (.inv (sub (.sin 3) (.sin 2)))',
    '#guard !inS (.sin 0)',
    '#guard verdict (.sin 1) = some true',
    '#guard verdict (.mul (.sin 2) (.cos 3)) = some true',
    '#guard verdict (.mul (.sec (1/2)) (.csc (1/3))) = some true',
    '#guard chooseQ (trigRs teZ.toK) = some 1',
    '#guard (nf 1 (.cst 1) (T0Expr.sin 0).toK).isNone',
    'theorem sin0_eval {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L) :',
    'theorem teZ_not_hr : ¬ ∀ r ∈ teZ.rs, r ≠ 0 := fun h => h 0 (by simp [teZ, T0Expr.rs]) rfl',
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
        ("sin x answered notElementary", '#guard verdict (.sin 1) = some true', '#guard verdict (.sin 1) = some false'),
        ("sin0_eval renamed", 'theorem sin0_eval {L', 'theorem sin0_eval\' {L'),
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
    f = d / "Adr75Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr75_statements-", dir=SCRATCH))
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
        print("Adr75Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr75Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 2 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
