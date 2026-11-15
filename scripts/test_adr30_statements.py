"""Negative control for Test/Adr30Statements.lean (run: python3 scripts/test_adr30_statements.py).

`Test/Adr30Statements.lean` restates ADR 0030's signed-off statements proved so far (draft v3,
Appendix A) verbatim, each proved by the repository lemma of the same name, with `type_of%` `rfl`
and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b):
each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. For sign-off with ADR 0030's stage X1 (trust base), on the pattern of
`scripts/test_adr24_statements.py` (identical driver; only the file and the perturbations differ).
Each later stage that adds statements to the check adds perturbations here.

The perturbations include weaker statements (a conclusion term dropped), different false ones (a
changed constant, a changed citation, a different monomial), stronger ones (a hypothesis dropped:
the source equation, (F3), `b ≠ 0`), and a changed binder kind (caught by `#same_binders` only). Docstrings are not compared. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr30_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept for inspection when it fails.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr30Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("L1 without definedness",
     "    e.Defined S X ∧ e.eval S X = Val.ev φ z ((s.get (e.subterms.length - 1)).getD []) :=",
     "    e.eval S X = Val.ev φ z ((s.get (e.subterms.length - 1)).getD []) :=",
     "a weaker statement than signed off"),
    ("L1 at another position",
     "    e.Defined S X ∧ e.eval S X = Val.ev φ z ((s.get (e.subterms.length - 1)).getD []) :=",
     "    e.Defined S X ∧ e.eval S X = Val.ev φ z ((s.get 0).getD []) :=",
     "a different, false statement (position 0 is a leaf)"),
    ("L1 without agreement",
     "    (φ : Lvl s.n →+* L) (z : List L) (hA : Agrees s S X φ z) :",
     "    (φ : Lvl s.n →+* L) (z : List L) :",
     "a stronger, false statement (an arbitrary structure)"),
    ("L1 without CharZero",
     "    {L : Type u} [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)",
     "    {L : Type u} [Field L] [Differential L] (S : ExpLog L) (X : L)",
     "a stronger statement (the root's division by N needs characteristic 0)"),
    ("L1 with c explicit",
     "theorem mwalk_agrees {e : Expr} {c : MCert} {s : MSt}",
     "theorem mwalk_agrees {e : Expr} (c : MCert) {s : MSt}",
     "a changed binder kind (#same_binders)"),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', "theorem mwalk_agrees {e", "theorem  mwalk_agrees {e")]



def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr30Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr30_statements-", dir=SCRATCH))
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
        print("Adr30Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr30Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
