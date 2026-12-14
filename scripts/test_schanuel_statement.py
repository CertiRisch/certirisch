"""Negative control for Test/SchanuelStatement.lean (run: python3 scripts/test_schanuel_statement.py).

`Test/SchanuelStatement.lean` pins the body of `Risch.Transcendence.SchanuelConj` by `rfl` and
restates OpenAI's challenge statement (`openai/math` 0a7d702, `ComparatorChallenges/Schanuel.lean`)
verbatim as a consequence of it, with its converse.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. Proposed with
the definition, for the lead's sign-off (2026-12-13), on the pattern of
`scripts/test_adr14_statements.py`. Copies are compiled from the repo root in a fresh per-run
directory ~/scratch/test_schanuel_statement-XXXXXXXX/ (rule 8), removed when the run passes and
kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "SchanuelStatement.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ('pin: independence over ℝ', 'example : SchanuelConj = ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →',
     'example : SchanuelConj = ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℝ z →', 'a different hypothesis'),
    ('pin: strict bound', '    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := rfl',
     '    n < Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := rfl', 'a stronger conclusion'),
    ('pin: z dropped from the field', '    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := rfl',
     '    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range (Complex.exp ∘ z))) := rfl', 'a different field'),
    ('pin: 2·trdeg', '    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := rfl',
     '    n ≤ 2 * Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := rfl', 'a weaker conclusion'),
    ('theirs: exp dropped', '    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))) :=\n  hS n z h',
     '    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range z)) :=\n  hS n z h', 'not their statement'),
    ('theirs: n+1', '    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))) :=\n  hS n z h',
     '    n + 1 ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))) :=\n  hS n z h', 'not their statement'),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', 'theorem schanuel (hS', 'theorem  schanuel (hS')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "SchanuelStatement.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_schanuel_statement-", dir=SCRATCH))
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
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        rc, out = compile_copy(work, name, src.replace(old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("SchanuelStatement negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"SchanuelStatement negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
