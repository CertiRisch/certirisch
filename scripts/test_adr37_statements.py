"""Negative control for Test/Adr37Statements.lean (run: python3 scripts/test_adr37_statements.py).

`Test/Adr37Statements.lean` restates ADR 0037's signed-off stage-A2 statements (D-G's `constants`, D-R′, A2-H) verbatim, each proved by the repository lemma of the same name, with `type_of%`
`rfl` and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr23_statements.py` (the lead,
2026-11-13: "Statements exactly as signed off, mirrored in a Test/*Statements.lean file so any drift
fails to compile"); the perturbation list grows with the statements. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr37_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept for inspection when it fails.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr37Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("constants: conclusion a = 0",
     "    a ∈ Set.range (algebraMap 𝕜 (M z₀)) := by",
     "    a = 0 := by",
     "a stronger, false statement (every constant is 0)"),
    ("constants: z₀ implicit",
     "theorem constants {𝕜 : Type} [RCLike 𝕜] (z₀ : 𝕜) (a : M z₀)",
     "theorem constants {𝕜 : Type} [RCLike 𝕜] {z₀ : 𝕜} (a : M z₀)",
     "a binder kind (only #same_binders catches it)"),
    ("D-R′ without the real conditions",
     "    (hr : ∀ c ∈ e.conditions ++ G.conditions, c.RealHoldsAt r) :\n    HasDerivAt",
     "    :\n    HasDerivAt",
     "a stronger, false statement (log x at r = −2)"),
    ("D-R′ with the identity only in characteristic-free fields",
     "    (hK : ∀ (L : Type) [Field L] [CharZero L] [Differential L]",
     "    (hK : ∀ (L : Type) [Field L] [Differential L]",
     "a weaker statement than signed off"),
    ("A2-H at radius 2/2^p",
     "    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p →\n      HasDerivAt",
     "    ∀ r : ℝ, |r - x₀| ≤ 2 / 2 ^ p →\n      HasDerivAt",
     "a stronger statement than signed off (the review's R3)"),
    ("A2-H with a strict radius",
     "    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p →\n      HasDerivAt",
     "    ∀ r : ℝ, |r - x₀| < 1 / 2 ^ p →\n      HasDerivAt",
     "a weaker statement than signed off (endpoints dropped)"),
    ("A2-H: derivative of G is G",
     "      HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by\n  apply _root_.Risch.Analytic.integrateC_hasDerivAt",
     "      HasDerivAt (fun t => realValAt t G) (realValAt r G) r := by\n  apply _root_.Risch.Analytic.integrateC_hasDerivAt",
     "a different, false statement (P6)"),
    ("A2-H with x₀ implicit",
     "theorem integrateC_hasDerivAt (e G : Expr) (x₀ : ℚ)",
     "theorem integrateC_hasDerivAt (e G : Expr) {x₀ : ℚ}",
     "a binder kind (only #same_binders catches it)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem constants {𝕜', 'theorem  constants {𝕜')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr37Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr37_statements-", dir=SCRATCH))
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
        print("Adr37Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr37Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
