"""Negative control for Test/Adr36Statements.lean (run: python3 scripts/test_adr36_statements.py).

`Test/Adr36Statements.lean` restates ADR 0036's signed-off headline statements (S23–S26, as amended
during M4: S23, S25, S26 for `p11bLevel`; S24 over every `LevelImpl`) and S28 with its per-level
form, verbatim, each proved by the repository lemma of the same name, with `type_of%` `rfl` and
`#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. On the pattern of `scripts/test_adr37_statements.py`. Copies are compiled from
the repo root in a fresh per-run directory ~/scratch/test_adr36_statements-XXXXXXXX/ (rule 8),
removed when the run passes and kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr36Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("S26 over every P11bLevel",
     "theorem specAnswer_ne_unknown {n : ℕ} (T : Tower n) (f : Lvl n) :\n    ∀ qs, specAnswer p11bLevel.{u}.toLevelImpl T f ≠ .unknown qs := by",
     "theorem specAnswer_ne_unknown (L : P11bLevel.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :\n    ∀ qs, specAnswer L.toLevelImpl T f ≠ .unknown qs := by",
     "the generic form, not provable from the fields (§14.12)"),
    ("S23: every risch verdict is integral",
     "    verdictR (risch T f) = verdictA (specAnswer p11bLevel.{u}.toLevelImpl T f) := by",
     "    verdictR (risch T f) = some true := by",
     "a different, false statement"),
    ("S23 with f implicit",
     "theorem risch_verdict_eq_spec {n : ℕ} (T : Tower n) (f : Lvl n) :",
     "theorem risch_verdict_eq_spec {n : ℕ} (T : Tower n) {f : Lvl n} :",
     "a binder kind (only #same_binders catches it)"),
    ("S24 with Pess replaced by True",
     "      (Comp.{u} T).Pess := by\n  apply _root_.Risch.S1.specAnswer_sound",
     "      (fun _ => True) := by\n  apply _root_.Risch.S1.specAnswer_sound",
     "a stronger, false statement (unknown would claim non-elementarity outright)"),
    ("S24 without the realization's constants",
     "      (¬ HasElementaryIntegralAnyConstants L' (R.ρ f)) (fun _ => ¬ IsRegularTower T)\n      (Comp.{u} T).Pess := by\n  apply _root_.Risch.S1.specAnswer_sound",
     "      (¬ HasElementaryIntegralAnyConstants L' (R.ρ f)) (fun _ => IsRegularTower T)\n      (Comp.{u} T).Pess := by\n  apply _root_.Risch.S1.specAnswer_sound",
     "invalidTower read as regularity: a false statement"),
    ("S25 without decisiveness",
     "      ∀ τ : Strategy (Comp.{u} T), Correct τ → DecisiveOn τ (spec p11bLevel.{u}.toLevelImpl T f) →",
     "      ∀ τ : Strategy (Comp.{u} T), Correct τ →",
     "a different statement than signed off"),
    ("S28 without regularity",
     "theorem comp_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :",
     "theorem comp_okComplete {n : ℕ} (T : Tower n) :",
     "a stronger statement than signed off"),
    ("levelClass_okComplete with T implicit",
     "theorem levelClass_okComplete {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :",
     "theorem levelClass_okComplete {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) :",
     "a binder kind (only #same_binders catches it)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem comp_okComplete {n', 'theorem  comp_okComplete {n')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr36Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr36_statements-", dir=SCRATCH))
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
        print("Adr36Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr36Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
