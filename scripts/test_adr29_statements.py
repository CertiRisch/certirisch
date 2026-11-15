"""Negative control for Test/Adr29Statements.lean (run: python3 scripts/test_adr29_statements.py).

`Test/Adr29Statements.lean` restates ADR 0029's signed-off statements proved so far verbatim (it
grows with each stage), each proved by the repository lemma of the same name, with `type_of%`
`rfl` and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr23_statements.py` (the lead,
2026-11-13: "Statements exactly as signed off, mirrored in a Test/*Statements.lean file so any drift
fails to compile"); the perturbation list grows with the statements. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr29_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept for inspection when it fails.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr29Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("D-S0 without the y equation",
     "    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹) ↔",
     "    (φ (xF C) = (xF C.atInf)⁻¹) ↔",
     "a stronger, false statement (y ↦ −y/t^E also fixes x)"),
    ("D-S0 as one direction",
     "      φ = phiInf C := by",
     "      φ = phiInf C ∨ True := by",
     "a weaker statement than signed off"),
    ("D-S1 without the multiplicities check",
     "(hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true) :\n    ∃ D : Divisor C, ⇑D = wdivFun C s m := by",
     "(hs : checkSupp C B mc Bi mci s = true) :\n    ∃ D : Divisor C, ⇑D = wdivFun C s m := by",
     "a different statement than signed off"),
    ("D-S1 with s implicit",
     "theorem wdiv_exists (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)",
     "theorem wdiv_exists (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) {s : WSupp}",
     "a binder kind (only #same_binders catches it)"),
    ("D-S2 from the local maximality check",
     "theorem val_bridge (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (fw : FibreW)",
     "theorem val_bridge (B : OrderBasis) (mc : MaxCert) (hB : checkMaxAt C B mc = true) (fw : FibreW)",
     "a stronger statement (maximal at one prime only; ADR 0025 M-27)"),
    ("D-S2 without uniqueness of v",
     "      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v'.asIdeal ↔ v' = v) ∧\n",
     "",
     "a weaker statement than signed off"),
    ("D-S2 with the sign of k flipped",
     "      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔\n        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by",
     "      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔\n        (((k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by",
     "a different, false statement"),
    ("D-S3 without the fibre being t",
     "    (fw : FibreW) (hπ : fw.π = pX) (h : checkFibre C.atInf Bi fw = true)",
     "    (fw : FibreW) (h : checkFibre C.atInf Bi fw = true)",
     "a stronger, false statement (a fibre over another point)"),
    ("D-S3 without phiInf",
     "        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop := by",
     "        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (algebraMap (FF C) (FF C) z)).orderTop := by",
     "a different statement (no type-correct transport)"),
    ("D-S4 as an inclusion",
     "      LSpace C D = Submodule.span ℚ (Set.range (basisL C B s lc)) ∧\n      LinearIndependent ℚ (basisL C B s lc) := by",
     "      LSpace C D ⊇ Submodule.span ℚ (Set.range (basisL C B s lc)) ∧\n      LinearIndependent ℚ (basisL C B s lc) := by",
     "a weaker statement (soundness only, no completeness)"),
    ("D-S4 without independence",
     "      LSpace C D = Submodule.span ℚ (Set.range (basisL C B s lc)) ∧\n      LinearIndependent ℚ (basisL C B s lc) := by",
     "      LSpace C D = Submodule.span ℚ (Set.range (basisL C B s lc)) := by",
     "a weaker statement (no dimension count)"),
    ("D-S4 without the divisor's meaning",
     "    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧\n      LSpace C D =",
     "    ∃ D : Divisor C,\n      LSpace C D =",
     "a weaker, vacuous statement (any D with that span)"),
    ("D-S4 with lc implicit",
     "    (m : Mults) (lc : LCert) (h : checkL C B mc Bi mci s m lc = true) :\n    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧\n      LSpace",
     "    (m : Mults) {lc : LCert} (h : checkL C B mc Bi mci s m lc = true) :\n    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧\n      LSpace",
     "a binder kind (only #same_binders catches it)"),
    ("D-S5 without the negativity hypothesis",
     " (hd : ∀ j < C.n, lc.d.getD j 0 < 0) :",
     " :",
     "a stronger, false statement (d = 0 gives the constants)"),
    ("D-S5 with d ≤ 0",
     "(hd : ∀ j < C.n, lc.d.getD j 0 < 0)",
     "(hd : ∀ j < C.n, lc.d.getD j 0 ≤ 0)",
     "a stronger, false statement (d = 0 gives the constants)"),
    ("D-S5 with d read by index (v1)",
     "(hd : ∀ j < C.n, lc.d.getD j 0 < 0)",
     "(hd : ∀ j ∈ lc.d, j < 0)",
     "the v1 hypothesis, replaced at v2 (review M-2: a short d list)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem phiInf_unique (φ', 'theorem  phiInf_unique (φ')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr29Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr29_statements-", dir=SCRATCH))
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
        print("Adr29Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr29Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
