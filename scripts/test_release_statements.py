"""Negative control for Test/ReleaseStatements.lean (run: python3 scripts/test_release_statements.py).

`Test/ReleaseStatements.lean` restates four headlines verbatim: `completeOn_M4` (ADR 0062 §2.17, T2),
`integrateE_completeOn_N1_of_R2` (ADR 0064 §16.24), `rischW_invalidTower_iff` (ADR 0006's H2 read for
`rischW`) and `integrateRational_sound` (ADR 0003, task 9). Each is proved by the repository theorem of
the same name, with `type_of%` `rfl` and `#same_binders` comparisons. Added at the lead's request
(2026-12-13, pre-publication finding F4), on the pattern of `scripts/test_adr14_statements.py`.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass.

The perturbations include weaker statements (a conclusion conjunct or disjunct dropped, a hypothesis
of `hR2` dropped), a changed scope and run, a changed conclusion, and changed binder kinds (caught by
`#same_binders` only). Docstrings are not compared. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_release_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "ReleaseStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ('M4 on the partial gate', 'theorem completeOn_M4 : CompleteOn2 S4 integrateM4 :=',
     'theorem completeOn_M4 : CompleteOn2 S40 integrateM40 :=', 'a different scope and run (P5-S3)'),
    ('M4 scope S40, run M4', 'theorem completeOn_M4 : CompleteOn2 S4 integrateM4 :=',
     'theorem completeOn_M4 : CompleteOn2 S40 integrateM4 :=', 'a smaller scope (weaker)'),
    ('N1 conclusion on W2 only', 'ExpCompleteOn (fun e₀ => S2bInW₂ rep e₀ ∨ S2bInN1 rep e₀)',
     'ExpCompleteOn (fun e₀ => S2bInW₂ rep e₀)', 'a weaker conclusion (the N1 disjunct dropped)'),
    ('N1 hR2 without S2bInN1', '(hR2 : ∀ e₀ : ExprK (FQ k), S2bInN1 rep e₀ → ∀ c',
     '(hR2 : ∀ e₀ : ExprK (FQ k), ∀ c', 'a stronger hypothesis (hR2 on every input), so weaker'),
    ('N1 hR2 without descent = none', '      buildFQ rep k e₀ = .ok c → c.descent = none →\n',
     '      buildFQ rep k e₀ = .ok c →\n', 'a stronger hypothesis, so weaker'),
    ('N1 hR2 on all entries', '(c.ledger.filter fun ent => !(RadCert.mk gens ders).dep.contains ent.idx) = true) :\n    ExpCompleteOn',
     'c.ledger = true) :\n    ExpCompleteOn', 'R2 on every entry, dependent ones included (stronger, so weaker)'),
    ('N1 with k explicit', '    {k : ℕ}\n    (hR2', '    (k : ℕ)\n    (hR2',
     'a binder kind (only #same_binders catches it)'),
    ('H2 without the negation', '↔ ¬ IsRegularTower T :=', '↔ IsRegularTower T :=', 'a different statement'),
    ('H2 one direction', '(∃ w, rischW T f = .invalidTower w) ↔ ¬ IsRegularTower T :=',
     '(∃ w, rischW T f = .invalidTower w) → ¬ IsRegularTower T :=', 'a weaker statement (one direction)'),
    ('H2 with n explicit', 'theorem rischW_invalidTower_iff {n : ℕ}', 'theorem rischW_invalidTower_iff (n : ℕ)',
     'a binder kind (only #same_binders catches it)'),
    ('rational without log args nonzero', 'Differential.logDeriv (algebraMap (Polynomial ℚ) (RatFunc ℚ) aG.2.toPoly)).sum ∧\n          ∀ aG ∈ c.logs, aG.2 ≠ 0',
     'Differential.logDeriv (algebraMap (Polynomial ℚ) (RatFunc ℚ) aG.2.toPoly)).sum',
     'a weaker conclusion (conjunct dropped)'),
    ('rational without no-root', '0 < p.toPoly.natDegree ∧ (∀ a : ℚ, p.toPoly.eval a ≠ 0) ∧',
     '0 < p.toPoly.natDegree ∧', 'a weaker conclusion (conjunct dropped)'),
    ('rational degree 2', '0 < p.toPoly.natDegree ∧', '1 < p.toPoly.natDegree ∧', 'a different (false) conclusion'),
    ('rational internalError False', '| .internalError => True :=', '| .internalError => False :=',
     'a different statement'),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', 'theorem rischW_invalidTower_iff {n', 'theorem  rischW_invalidTower_iff {n')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "ReleaseStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_release_statements-", dir=SCRATCH))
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
        print("ReleaseStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"ReleaseStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
