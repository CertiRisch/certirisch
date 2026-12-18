"""Negative control for Test/Adr8Statements.lean (run: python3 scripts/test_adr8_statements.py).

`Test/Adr8Statements.lean` restates ADR 0008's signed-off statements (Appendix A, v3) verbatim,
each proved by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. Added at the
lead's request (2026-11-10, ADR 0014 R3), on the pattern of `scripts/test_g0k_statements.py`.

The perturbations include weaker statements (a conclusion conjunct dropped, an extra hypothesis),
stronger ones (a hypothesis dropped), a changed conclusion, and a changed binder kind (caught by
`#same_binders` only). Docstrings are not compared. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr8_statements-XXXXXXXX/ (rule 8), removed when the run passes and
kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)
from statement_perturb import perturb, sorry_for  # noqa: E402  (T5: only the pins judge a perturbed statement)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr8Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [('E_zero changed', 'theorem E_zero : S.E 0 = 1 := by', 'theorem E_zero : S.E 0 = 0 := by', 'a false statement'), ('defined_iff with ∃', 'e.Defined S X ↔ ∀ s ∈ e.subterms, s.LocalOK S X := by', 'e.Defined S X ↔ ∃ s ∈ e.subterms, s.LocalOK S X := by', 'a different statement'), ('exists_base with X implicit', 'theorem exists_base [CharZero L] (X : L) (hX : X′ = 1) :', 'theorem exists_base [CharZero L] {X : L} (hX : X′ = 1) :', 'a binder kind (only #same_binders catches it)'), ('E2E without hdef', '    (hdef : e.Defined S X) : (integrateExpr e).Holds S X := by', '    : (integrateExpr e).Holds S X := by', 'a stronger, unproved statement'), ('e2eModel without Defined', '      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧\n      e.Defined S X := by\n  exact _root_.Risch.Build.e2eModel', '      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ := by\n  exact _root_.Risch.Build.e2eModel', 'a weaker conclusion'), ('ran_no_flip on integral twice', '(hn : risch o₂.T o₂.top = .notElementary) : False := by', '(hn : ∃ a b, risch o₂.T o₂.top = .integral a b) : False := by', 'a false statement')]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', 'theorem E_zero : S.E 0 = 1 := by', 'theorem  E_zero : S.E 0 = 1 := by')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr8Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr8_statements-", dir=SCRATCH))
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
        rc, out = compile_copy(work, name, perturb(src, old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr8Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr8Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
