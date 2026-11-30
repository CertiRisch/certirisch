"""Negative control for Test/G0KSignedOff.lean (run: python3 scripts/test_g0k_statements.py).

`Test/G0KSignedOff.lean` restates ADR 0012's signed-off statements (R1, K0, K1, K1′, K2, K3) with
the draft's section variables made explicit, each closed by the repository theorem, and pins the
bodies of E7 (`checkParamK`, `checkSrcK`, `gOfK`) and E9 (`Holds` on `integral`) by `rfl`. This
script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail**
to compile, and the unmodified copy (and a whitespace-only change) must pass. Signed off with the
file (lead, 2026-11-10; as for ADRs 0006/0007).

The perturbations include weaker statements (a dropped hypothesis's conclusion, an extra
conjunct removed), which only the exact restatement catches, and changed definition bodies.

Not caught, by design: binder kinds and docstrings. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_g0k_statements-XXXXXXXX/ (rule 8), removed when the run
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
SRC = ROOT / "Test" / "G0KSignedOff.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("R1 at n + 1", "levelDataK ℚ n = Risch.levelData n", "levelDataK ℚ (n + 1) = Risch.levelData n",
     "a different statement"),
    ("K0 without the algebraic hypothesis", "    {a : L} (ha : IsAlgebraic ℚ a), a′ = 0",
     "    {a : L} (ha : a ≠ 0), a′ = 0", "a false statement"),
    ("K1 without Algebra.IsAlgebraic",
     "[Algebra C L] [Algebra.IsAlgebraic ℚ K] (prod : G0KInput K → Option (G0KWitness K))\n    (inp : G0KInput K) (R : OrigRealizationK inp C L), (rischG0K prod inp).Holds R",
     "[Algebra C L] (prod : G0KInput K → Option (G0KWitness K))\n    (inp : G0KInput K) (R : OrigRealizationK inp C L), (rischG0K prod inp).Holds R",
     "stronger than proved (K0 needs it)"),
    ("K1′ about the stored f", "    HasElementaryIntegral L (R.srcVal inp.src.f) :=",
     "    HasElementaryIntegral L (R.ρ inp.f) :=", "a different statement"),
    ("K2 without σ",
     "R.ρ (LvlK.const c) = algebraMap C L (σ c) :=\n  @Risch.G0K.exists_origRealizationK",
     "R.ρ (LvlK.const c) = R.ev (LvlK.const c) :=\n  @Risch.G0K.exists_origRealizationK",
     "weaker: the embedding no longer pinned"),
    ("K3 certificateRejected iff the check passes",
     "∃ w, prod inp = some w ∧ checkParamK inp w = false) ∧\n    (rischG0K prod inp = .refused .sourceMismatch",
     "∃ w, prod inp = some w ∧ checkParamK inp w = true) ∧\n    (rischG0K prod inp = .refused .sourceMismatch",
     "a false statement"),
    ("Holds without steps = []", "      (inp.src.steps = [] ∧ inp.src.f.hasGen = false ∧",
     "      (inp.src.f.hasGen = false ∧", "a weaker meaning (re-review L-1's scope clause)"),
    ("Holds without hasGen = false", "      (inp.src.steps = [] ∧ inp.src.f.hasGen = false ∧",
     "      (inp.src.steps = [] ∧", "a weaker meaning (Q7's catch)"),
    ("checkSrcK without isEmpty", "checkSrcK inp w = (inp.src.steps.isEmpty && decide",
     "checkSrcK inp w = (true && decide", "a different body"),
    ("gOfK without X′", "gOfK inp w = inp.f * (TowerK.base : TowerK K 0).D w.X := rfl",
     "gOfK inp w = inp.f := rfl", "a different body (mutant Q6)"),
    ("checkParamK without the degree",
     "decide (evalCoordK inp.coord w.X w.Y = LvlK.x 0) && decide (degXK w.X = inp.n)) := rfl",
     "decide (evalCoordK inp.coord w.X w.Y = LvlK.x 0)) := rfl", "a different body (mutant Q3)"),
]
# must still pass
HONEST = [
    ("unchanged", None, None),
    ("whitespace only", "/-- K0. `deriv_eq_zero_of_isAlgebraic`. -/\nexample :", "/-- K0. `deriv_eq_zero_of_isAlgebraic`. -/\nexample  :"),
]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "G0KSignedOff.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_g0k_statements-", dir=SCRATCH))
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
        print("G0KSignedOff negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"G0KSignedOff negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
