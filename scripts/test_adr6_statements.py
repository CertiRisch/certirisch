"""Negative control for Test/Adr6Statements.lean (run: python3 scripts/test_adr6_statements.py).

`Test/Adr6Statements.lean` copies ADR 0006's signed-off statements verbatim and proves each by the
repository lemma of the same name, plus an `example` that the two types are equal by `rfl`. This
script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail**
to compile, and the unmodified copy (and a whitespace-only change) must pass.

The perturbations are adversarial: several keep the copy's proof term well-typed, so that only the
`type_of% … = type_of% … := rfl` comparison can catch them (an extra hypothesis makes the copy
weaker, not wrong; swapped binders give the same proposition up to binder order).

Not caught, by design: changing a binder's kind (`{n}` to `(n)`), which `rfl` ignores; and
docstrings. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr6_statements-XXXXXXXX/ (rule 8; per run, so that concurrent runs in other
sessions cannot delete each other's copies, gating review L-6). It is removed when the run passes
and kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr6Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("S1 extra hypothesis",
     "(N : ℤ) (hN : N ≠ 0)\n    (v u : Lvl n) (h : (N : Lvl n) * T.D v = T.D u / u) :",
     "(N : ℤ) (hN : N ≠ 0)\n    (v u : Lvl n) (h : (N : Lvl n) * T.D v = T.D u / u) (hX : (1 : ℕ) = 1) :",
     "weaker statement; only the rfl type comparison catches it"),
    ("S1 binders swapped",
     "(v u : Lvl n) (h : (N : Lvl n) * T.D v = T.D u / u) :\n    ∃ (r : Fin n → ℚ) (q : ℚ), v + combQ r T.theta",
     "(u v : Lvl n) (h : (N : Lvl n) * T.D v = T.D u / u) :\n    ∃ (r : Fin n → ℚ) (q : ℚ), v + combQ r T.theta",
     "same proposition up to binder order; only rfl catches it"),
    ("S1 hN changed", "(N : ℤ) (hN : N ≠ 0)\n    (v u : Lvl n)", "(N : ℤ) (hN : N ≠ 1)\n    (v u : Lvl n)",
     "a different hypothesis"),
    ("S6 sides swapped", "checkTower T = .regular ↔ IsRegularTower T :=",
     "IsRegularTower T ↔ checkTower T = .regular :=", "a different (equivalent) proposition"),
    ("H7 equality flipped", "rischV T f = risch' T f :=", "risch' T f = rischV T f :=",
     "symmetric, not definitionally equal"),
    ("exp step: e/(N+1)", "(N : Lvl n) * T.D (v₀ - (((e : ℚ) / N : ℚ) : Lvl n) * b) = T.D w / w :=",
     "(N : Lvl n) * T.D (v₀ - (((e : ℚ) / (N + 1) : ℚ) : Lvl n) * b) = T.D w / w :=",
     "a different descended equation"),
    ("log step: M = num·N", "((((c.den : ℤ) * N : ℤ)) : Lvl n) * T.D v₀",
     "((((c.num : ℤ) * N : ℤ)) : Lvl n) * T.D v₀", "a different M"),
    ("combQ_snoc_theta: c+1", "Lvl.up (combQ r T.theta) + (c : Lvl (n + 1)) * (T.snoc s).theta (Fin.last n) :=",
     "Lvl.up (combQ r T.theta) + ((c + 1 : ℚ) : Lvl (n + 1)) * (T.snoc s).theta (Fin.last n) :=",
     "a false statement"),
    ("H1 extra hypothesis (universe-polymorphic)",
     "theorem rischV_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :",
     "theorem rischV_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) (hX : True) :",
     "weaker statement; only rfl catches it"),
    ("I-1: hreg put back into the local iff",
     "(T : Tower n) (hT : T.IsLogBelowExp)\n    (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])",
     "(T : Tower n) (hT : T.IsLogBelowExp)\n    (hreg : IsRegularTower T) (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])",
     "the pre-I-1 text, weaker; only rfl catches it (the proof term is also ill-typed)"),
    ("C1 hypothesis .failed", "(hc : checkTower T = .regular) (f : Lvl n)\n    (C : Type u)",
     "(hc : checkTower T = .failed) (f : Lvl n)\n    (C : Type u)", "a different hypothesis"),
]
# must still pass
HONEST = [
    ("unchanged", None, None),
    ("whitespace only", "theorem structure_radical {n : ℕ}", "theorem  structure_radical  {n : ℕ}"),
]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr6Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr6_statements-", dir=SCRATCH))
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
        print("Adr6Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr6Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
