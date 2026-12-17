"""Negative control for Test/Adr71Statements.lean, and its path-test statement check (run: python3 scripts/test_adr71_statements.py).

ADR 0071 (F3: Sturm's theorem and verified real root isolation; signed off §12, F3-S′ amended §13.1). The check file
pins D-SV, D-SVinf, D-SC (its equation), D-CELL (the recursor's type and `Cell.set`), D-ISOI and its helpers, D-ISO,
and copies the seven signed statements in `∀`-form. Each perturbed copy below must **fail** to compile, and the
unmodified copy (and a whitespace-only change) must pass (CLAUDE.md rules 9, 9b). Every statement perturbation is a
false statement (proved false in `Test/Adr71Sturm.lean`, named in the row), a different statement or definition, or a
binder change. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr71_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails. The code is
`scripts/test_adr69b_statements.py`'s.

**The path-test statement check.** `path_check` asserts that each pinned control, probe and `#guard` occurs verbatim,
exactly once, in `Test/Adr71Sturm.lean`. Its negative controls: the permanent false control renamed, and the lead's
midpoint `#guard` dropped, must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr71Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail)
PERTURB = [
    ('F3-S without p.eval a ≠ 0 (false: ctl_Ioo_without_ha, X²(X − 2) on (0, 1))', 'card_roots_Ioo_eq_sturmVar',
     ' (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0)', ' (hb : p.eval b ≠ 0)', 'a false statement'),
    ('F3-S without a < b (false: ctl_Ioo_without_lt, X on (1, −1))', 'card_roots_Ioo_eq_sturmVar',
     ' (hab : a < b) (ha', ' (ha', 'a false statement'),
    ('F3-S counting with multiplicity (false: ctl_Ioo_multiplicity, X² on (−1, 1))', 'card_roots_Ioo_eq_sturmVar',
     '((p.roots.toFinset.filter fun x => a < x ∧ x < b).card : ℤ)', '(((p.roots.filter fun x => a < x ∧ x < b).card : ℕ) : ℤ)',
     'a false statement'),
    ('F3-S′ unamended, without hb (false: ctl_Ioc_multiple_root, X²(X − 2) on (−3, 0], §13)', 'card_roots_Ioc_eq_sturmVar',
     ' (ha : p.eval a ≠ 0)\n      (hb : p.eval b ≠ 0 ∨ (derivative p).eval b ≠ 0),', ' (ha : p.eval a ≠ 0),', 'a false statement'),
    ('D-SVinf pin of sturmVarBot without (-1) ^ natDegree (false through F3-S∞: ctl_bot_without_sign)', None,
     'sturmVarBot l = (l.map fun q => (-1) ^ q.natDegree * q.leadingCoeff).signVariations := rfl',
     'sturmVarBot l = (l.map fun q => q.leadingCoeff).signVariations := rfl', 'a different definition'),
    ("D-SC pin with CompPoly's unscaled mod (false through F3-C: ctl_unscaled_mod)", None,
     'p :: sturmSeqC q (-(CPolynomial.C q.leadingCoeff * p.mod q)) := by', 'p :: sturmSeqC q (-(p.mod q)) := by',
     'a different definition'),
    ('F3-I without p ≠ 0 (false: ctl_isolate_zero)', 'isolate_spec', '∀ {p : QP} (hp : p ≠ 0),', '∀ {p : QP},',
     'a false statement'),
    ('F3-II without its completeness clause (ii) (a different statement: [] meets the rest)', 'isolateIcc_spec',
     '      (∀ x : ℝ, x ∈ Set.Icc (a : ℝ) b → (toR p).eval x = 0 → ∃ c ∈ isolateIcc p a b, x ∈ c.set) ∧\n', '',
     'a different statement'),
    ('D-ISOI pin without the point cell at b (a different definition: a root at b is lost)', None,
     '        (if a ≠ b ∧ p.eval b = 0 then [.pt b] else [])) := rfl', '        []) := rfl', 'a different definition'),
    ('D-ISO pin with the root bound halved', None,
     'isolate p = isolateIcc p (-rootBound p) (rootBound p) := rfl',
     'isolate p = isolateIcc p (-(rootBound p / 2)) (rootBound p / 2) := rfl', 'a different definition'),
    ('D-CELL with a third constructor in the recursor pin', None,
     '(∀ l u, motive (.ivl l u)) →\n    ∀ t, motive t := rfl', '(∀ l u, motive (.ivl l u)) → (∀ r, motive (.pt r)) →\n    ∀ t, motive t := rfl',
     'a different definition'),
    ('F3-I′ with hp implicit', 'isolate_length', '∀ {p : QP} (hp : p ≠ 0), (isolate p).length',
     '∀ {p : QP} {hp : p ≠ 0}, (isolate p).length', 'a binder change'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem isolate_length :', 'theorem  isolate_length :')]

T = 'Test/Adr71Sturm.lean'
PATHS = [(T, s) for s in [
    'theorem ctl_Ioc_multiple_root : ¬ ∀ (p : ℝ[X]), p ≠ 0 → ∀ (a b : ℝ), a < b → p.eval a ≠ 0 →',
    'theorem ctl_Ioo_without_ha : ¬ ∀ (p : ℝ[X]), p ≠ 0 → ∀ (a b : ℝ), a < b → p.eval b ≠ 0 →',
    'theorem ctl_Ioo_without_lt : ¬ ∀ (p : ℝ[X]), p ≠ 0 → ∀ (a b : ℝ), p.eval a ≠ 0 → p.eval b ≠ 0 →',
    'theorem ctl_Ioo_multiplicity : ¬ ∀ (p : ℝ[X]), p ≠ 0 → ∀ (a b : ℝ), a < b → p.eval a ≠ 0 → p.eval b ≠ 0 →',
    'theorem ctl_bot_without_sign : ¬ ∀ (p : ℝ[X]), p ≠ 0 →',
    'theorem ctl_isolate_zero : ¬ ∀ x : ℝ, (toR 0).eval x = 0 → ∃ c ∈ isolate 0, x ∈ c.set :=',
    'theorem ctl_unscaled_mod :',
    'theorem probe_Ioc_root :',
    'theorem probe_isolate_sqrt2 :',
    '#guard isolateIcc ((CPolynomial.X - CPolynomial.C 1) * (CPolynomial.X - CPolynomial.C (1 / 2))) 0 2 =\n  [.pt (1 / 2), .pt 1]',
    '#guard isolate (CPolynomial.X ^ 2 - CPolynomial.C 2) = [.ivl (-3) 0, .ivl 0 3]',
    '#guard isolate (CPolynomial.X * (CPolynomial.X - CPolynomial.C 1)) = [.pt 0, .pt 1]',
    '#guard isolateIcc (CPolynomial.X - CPolynomial.C 1) 1 0 = []',
    '#guard (isolate (CPolynomial.X ^ 2 - CPolynomial.C 2)) ≠ []',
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
        ("the permanent false control renamed", 'theorem ctl_Ioc_multiple_root :', 'theorem ctl_Ioc_multiple_root\' :'),
        ("the lead's midpoint #guard dropped",
         '#guard isolateIcc ((CPolynomial.X - CPolynomial.C 1) * (CPolynomial.X - CPolynomial.C (1 / 2))) 0 2 =\n  [.pt (1 / 2), .pt 1]',
         '-- dropped'),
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
    f = d / "Adr71Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr71_statements-", dir=SCRATCH))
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
        print("Adr71Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr71Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 2 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
