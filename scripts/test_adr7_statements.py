"""Negative control for Test/Adr7Statements.lean (run: python3 scripts/test_adr7_statements.py).

`Test/Adr7Statements.lean` copies ADR 0007's signed-off statements (stage P1: S1–S7's ported part
and R2; stage P2: H-B1–H-B13 and the helpers on `rischN`) verbatim and proves each by the repository lemma of the same name, plus a
`type_of% … = type_of% … := rfl` comparison and `#same_binders` (binder count, kinds and names).
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the honest copies must pass. Among the honest copies is the binder-kind
change with every `#same_binders` line removed: it passes, which shows `rfl` alone is blind to
binder kinds (ADR 0007 re-review L-2), and the same change with the lines kept fails.

Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr7_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr7Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
KIND_A = "theorem b1Target_none {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)"
KIND_B = "theorem b1Target_none {j : ℕ} {T : Tower j} (hreg : IsRegularTower T)"
PERTURB = [
    ("S3 extra hypothesis",
     "    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    match b1Core",
     "    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) (hX : (1 : ℕ) = 1) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    match b1Core",
     "weaker statement; only rfl catches it"),
    ("S4 weakened to OracleCorrect",
     "theorem b1Fam_correct : OracleCorrectAll b1Fam :=\n  (_root_.Risch.B1.b1Fam_correct )",
     "theorem b1Fam_correct : OracleCorrect b1Fam :=\n  (_root_.Risch.B1.b1Fam_correct.toOracleCorrect)",
     "weaker statement; only rfl catches it"),
    ("S1 η and α swapped",
     "(hreg : IsRegularTower T) (η α : Lvl j) (cη : TowerIntegralCert T η)\n    (hη : integrateWith",
     "(hreg : IsRegularTower T) (α η : Lvl j) (cη : TowerIntegralCert T η)\n    (hη : integrateWith",
     "binders swapped"),
    ("R2 without hηr (draft v1's text, review H-1)",
     "    (η α : Lvl j) (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)\n    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)\n    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)\n    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)\n    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    ¬ IsExpLogDerivElt η α :=\n  (_root_.Risch.B1.noRoot_no hR T hreg η α hηr",
     "    (η α : Lvl j)\n    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)\n    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)\n    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)\n    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    ¬ IsExpLogDerivElt η α :=\n  (_root_.Risch.B1.noRoot_no hR T hreg η α sorry",
     "the refuted v1 text; a different statement"),
    ("S7 second conjunct dropped",
     "    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) ∧\n    (expFam T η α ≠ .undecided ∨ b1Fam T η α ≠ .undecided → combFam T η α ≠ .undecided) :=\n  (_root_.Risch.B1.combFam_decides T η α)",
     "    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) :=\n  (_root_.Risch.B1.combFam_decides T η α).1",
     "weaker statement; only rfl catches it"),
    ("S6 for b1Fam in place of combFam",
     "theorem combFam_correct : OracleCorrectAll combFam :=",
     "theorem combFam_correct : OracleCorrectAll b1Fam :=",
     "a different statement"),
    ("binder kind: b1Target_none's T implicit", KIND_A, KIND_B,
     "only #same_binders catches it (rfl ignores binder kinds)"),
    # stage P2 (the headlines on `rischN`)
    ("forgery: D7 pointed at the shipped algorithm rischV",
     "def rischN {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f := rischW T f",
     "def rischN {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f := rischV T f",
     "every headline copy then names a different algorithm"),
    ("H-B1 extra hypothesis",
     "theorem rischN_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :\n    (rischN T f).Holds ρ :=",
     "theorem rischN_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) (hX : (1 : ℕ) = 1) :\n    (rischN T f).Holds ρ :=",
     "weaker statement; only rfl catches it"),
    ("H-B9 as v1 (the b1At conjunct only)",
     "        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided ∧\n      b1At q.j (T.prefix q.j (by have := q.hj; omega))\n        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided :=\n  (_root_.Risch.B1.rischW_cited_undecided T f qs hne h)",
     "        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided :=\n  fun q hq => (_root_.Risch.B1.rischW_cited_undecided T f qs hne h q hq).1",
     "weaker statement; only rfl catches it"),
    ("binder kind: the bridge's T explicit",
     "theorem rischN_unknown_runUW {n : ℕ} {T : Tower n} {f",
     "theorem rischN_unknown_runUW {n : ℕ} (T : Tower n) {f",
     "only #same_binders catches it"),
]
# must still pass
HONEST = [
    ("unchanged", None, None),
    ("whitespace only", "theorem notElem_exit (orc", "theorem  notElem_exit  (orc"),
    ("binder kind change with every #same_binders removed (rfl alone is blind)", "BINDER_BLIND", None),
]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr7Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr7_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        if old == "BINDER_BLIND":
            text = "\n".join(l for l in src.replace(KIND_A, KIND_B).split("\n")
                              if not l.startswith("#same_binders "))
            old = KIND_A
        else:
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
        print("Adr7Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr7Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
