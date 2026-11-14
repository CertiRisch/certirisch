"""Negative control for Test/Adr27Statements.lean (run: python3 scripts/test_adr27_statements.py).

`Test/Adr27Statements.lean` restates ADR 0027's signed-off statements proved so far verbatim
(it grows with each stage), each proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. On the
pattern of `scripts/test_adr23_statements.py` (lead, 2026-11-11: "update the statement check");
the perturbation list grows with the statements.

The perturbations include weaker statements (a conclusion conjunct dropped), stronger ones (a
hypothesis dropped), and a changed binder kind (caught by `#same_binders` only). Docstrings are
not compared. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr27_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr27Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("T1 without p ≠ 2",
     "theorem log_congr (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {P Q L : PSQ}",
     "theorem log_congr {μ : ℕ} (hμ : 1 ≤ μ) {P Q L : PSQ}",
     "a stronger statement, false at p = 2 (the spike's TC4: 129 violations)"),
    ("T1 without μ ≥ 1",
     "theorem log_congr (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {P Q L : PSQ}",
     "theorem log_congr (hp2 : p ≠ 2) {μ : ℕ} {P Q L : PSQ}",
     "a stronger statement (μ = 0: P − Q need not be divisible by p)"),
    ("T1 with p^{μ+2}",
     "    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (L + (P - Q)) := by",
     "    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 2))) (L + (P - Q)) := by",
     "a stronger, false conclusion (the congruence is sharp mod p^{μ+1})"),
    ("T2 without A ≡ 1",
     "    (hA : Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (A - 1))\n",
     "",
     "a stronger, false statement (gp/t2conj.gp: 1,189 of 1,450 violations with A = 1 + z + …)"),
    ("T2 with B instead of 2B",
     "    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (L + 2 * B) := by",
     "    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (L + B) := by",
     "a different, false conclusion (gp/t2conj.gp: 148 of 1,450 violations)"),
    ("T1 with μ explicit",
     "theorem log_congr (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {P Q L : PSQ}",
     "theorem log_congr (hp2 : p ≠ 2) (μ : ℕ) (hμ : 1 ≤ μ) {P Q L : PSQ}",
     "a changed binder kind (caught by #same_binders only)"),
    ("T5 without g ≥ 1",
     "theorem rank_hermite {k : Type*} [Field k] {r g t : ℕ} (hg : 1 ≤ g) (c : Fin r → k)",
     "theorem rank_hermite {k : Type*} [Field k] {r g t : ℕ} (c : Fin r → k)",
     "a stronger, false statement (the ADR 0027 review's H-1: g = 0 gives natDegree < 0)"),
    ("T6 without the rank hypothesis",
     "\n    (hrank : ∀ x : (Σ i, cols i) → ℚ_[p], (∀ col, ‖x col‖ ≤ 1) → (∃ col, ‖x col‖ = 1) →\n      ∃ j, ‖∑ col, κ col.1 * c col.1 j col.2 * x col‖ = 1) :\n    ∀ i, Δ i = 0 := by",
     " :\n    ∀ i, Δ i = 0 := by",
     "a stronger, false statement (forgery 1: m = 3 > g = 2 columns, Λ = 0 with Δ ≠ 0)"),
    ("T3 without W monic",
     "theorem psum_gen {W : Polynomial ℤ_[p]} (hW : W.Monic) :",
     "theorem psum_gen {W : Polynomial ℤ_[p]} :",
     "a stronger, false statement (W = 2X: S_1 = resP W (X·2) is not the power sum 0)"),
    ("T4 without W distinguished",
     "theorem res_psum {W : Polynomial ℤ_[p]} (hW : Risch.Jac.Padic.Dist W) {F : PSQ}",
     "theorem res_psum {W : Polynomial ℤ_[p]} {F : PSQ}",
     "a stronger statement (a root outside the disc: the residue sum need not converge)"),
    ("T23 without the embedding",
     "kcheck P e X w = true ∧\n        ∃ σ : QF d →+* PadicAlgCl e.p, EmbAgrees σ e (ratMP X) := by",
     "kcheck P e X w = true := by",
     "a weaker statement: type_of% and the proof no longer match the repository's"),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', 'theorem log_congr (hp2', 'theorem  log_congr (hp2')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr27Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr27_statements-", dir=SCRATCH))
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
        print("Adr27Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr27Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
