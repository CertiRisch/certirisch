"""Negative control for Test/Adr26Statements.lean (run: python3 scripts/test_adr26_statements.py).

`Test/Adr26Statements.lean` restates ADR 0026's signed-off statements (I-a–I-h″, KC1–KC8) verbatim, each proved by the repository lemma of the same name, with `type_of%`
`rfl` and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr23_statements.py` (the lead,
2026-11-13: "Statements exactly as signed off, mirrored in a Test/*Statements.lean file so any drift
fails to compile"); the perturbation list grows with the statements. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr26_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr26Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("I-b without its membership hypothesis",
     "theorem invI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) : Mem x⁻¹ (invI prec I)",
     "theorem invI_mem {x : ℝ} {I : DI} (prec : ℕ) : Mem x⁻¹ (invI prec I)",
     "a stronger, false statement (x outside I)"),
    ("I-c with prec implicit",
     "theorem expI_mem {x : ℝ} {I : DI} (prec : ℕ) (hx : Mem x I) :",
     "theorem expI_mem {x : ℝ} {I : DI} {prec : ℕ} (hx : Mem x I) :",
     "a binder kind (only #same_binders catches it)"),
    ("I-d for exp instead of log",
     "    Mem (Real.log x) (logI prec I) := by",
     "    Mem (Real.exp x) (logI prec I) := by",
     "a different, false statement"),
    ("I-g with a hypothesis on e",
     "theorem evalIAt_mem (prec : ℕ) {r : ℝ} {X : DI} (hr : Mem r X) (e : Expr) :",
     "theorem evalIAt_mem (prec : ℕ) {r : ℝ} {X : DI} (hr : Mem r X) (e : Expr) (he : e ≠ .x) :",
     "a weaker statement (T1: evalIAt_mem has no hypothesis)"),
    ("I-g″ with a strict radius",
     "(hr : |r - x₀| ≤ 1 / 2 ^ prec)",
     "(hr : |r - x₀| < 1 / 2 ^ prec)",
     "a weaker statement than signed off"),
    ("I-h without the reading in X",
     "theorem checkRealAt_sound {prec : ℕ} {X : DI} {r : ℝ} (hr : Mem r X) {c : Expr.Cond}",
     "theorem checkRealAt_sound {prec : ℕ} {X : DI} {r : ℝ} {c : Expr.Cond}",
     "a stronger, false statement (r outside X)"),
    ("KC1 with regularity",
     "    (hw : walk e.subterms vs = .ok s) (S : ExpLog L) (X : L) (hX : X′ = 1)\n    (hdef : e.Defined S X) :\n    ∃ (A",
     "    (hw : walk e.subterms vs = .ok s) (S : ExpLog L) (X : L) (hX : X′ = 1)\n    (hdef : e.Defined S X) (hreg : IsRegularTower s.T) :\n    ∃ (A",
     "a weaker statement (T2: KC1 assumes no regularity)"),
    ("KC1 without D-closure",
     "      (∀ a (ha : a ∈ A), ∃ hD : s.T.D a ∈ A, ψ ⟨s.T.D a, hD⟩ = (ψ ⟨a, ha⟩)′) ∧\n",
     "",
     "a weaker statement than signed off"),
    ("KC2 without definedness",
     "    (h : structOK c = true) (hd : (condArg c).Defined S X) : c.Holds S X",
     "    (h : structOK c = true) : c.Holds S X",
     "a stronger, false statement (log 3 ≠ 0 where log 3 is undefined)"),
    ("KC3 without CharZero",
     "theorem integrateC_sound [CharZero L] (e G : Expr)",
     "theorem integrateC_sound (e G : Expr)",
     "a stronger statement than signed off"),
    ("KC3 without e defined",
     "    (he : e.Defined S X) : (integrateC e G x₀).Holds S X",
     "    : (integrateC e G x₀).Holds S X",
     "a stronger, false statement"),
    ("KC8 at radius 1",
     "    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p → ∀ cd ∈ e.conditions ++ G.conditions, cd.RealHoldsAt r",
     "    ∀ r : ℝ, |r - x₀| ≤ 1 → ∀ cd ∈ e.conditions ++ G.conditions, cd.RealHoldsAt r",
     "a stronger, false statement (V8)"),
    ("KC6 for e only",
     "    ∃ S : ExpLog (Lvl s.n), e.Defined S (Lvl.x s.n) ∧ G.Defined S (Lvl.x s.n)",
     "    ∃ S : ExpLog (Lvl s.n), e.Defined S (Lvl.x s.n)",
     "a weaker statement than signed off"),
    ("KC4 with hint explicit-implicit swap",
     "theorem integrateC_real (e G : Expr) (x₀ : ℚ) {c : RepCert}",
     "theorem integrateC_real (e G : Expr) {x₀ : ℚ} {c : RepCert}",
     "a binder kind (only #same_binders catches it)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem ratI_mem (q', 'theorem  ratI_mem (q')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr26Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr26_statements-", dir=SCRATCH))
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
        print("Adr26Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr26Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
