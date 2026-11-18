"""Negative control for Test/Adr39Statements.lean (run: python3 scripts/test_adr39_statements.py).

`Test/Adr39Statements.lean` restates ADR 0039's signed-off statements merged at M0 (S1′–S5, S8,
S8b, S8c, S12, `toRatLawful_iff`) and at M1 (`lvlToConst_lawful`, `logStageK_ofQ`,
`logStageK_dyn_ok`, `logStageK0_dyn_ok`, S9a, `exists_realizationK`) verbatim, each proved by the repository theorem of the same name,
with `type_of%` `rfl` and `#same_binders` comparisons; it pins D1's and D4's class fields by their
types, and D2–D4's definitions by copies of the signed-off bodies equal to the repository's (by
`rfl`, and `cvar` by induction). This script shows the check has teeth (CLAUDE.md rules 9, 9b):
each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. On the pattern of `scripts/test_adr38_statements.py`; the perturbations include
true statements that differ from the signed-off text (S8 at another value, a binder kind), and a
change to each pinned definition body. Copies are compiled from the repo root in a fresh per-run
directory ~/scratch/test_adr39_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
for inspection when it fails.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr39Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("S2 with c i + 1",
     "= ∑ i, c i • fracFrame F (F.get i) := by",
     "= ∑ i, (c i + 1) • fracFrame F (F.get i) := by",
     "a different, false statement"),
    ("S3 concluding the frame is zero",
     "(h : fracFrame F (∑ i, (c i : Frac K) * F.get i) = 0) : ∑ i, (c i : Frac K) * F.get i = 0 := by",
     "(h : fracFrame F (∑ i, (c i : Frac K) * F.get i) = 0) : fracFrame F (∑ i, (c i : Frac K) * F.get i) = 0 := by",
     "a different (trivial) statement than signed off"),
    ("S5 with the lawful instance explicit",
     "    [hK : ToRatLawful K] : ToRatLawful (Frac K) := by",
     "    (hK : ToRatLawful K) : ToRatLawful (Frac K) := by",
     "a binder kind (only #same_binders catches it)"),
    ("S8 at the value 2",
     "theorem evalQT_zero_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 0 := by",
     "theorem evalQT_zero_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 2 := by",
     "a true statement that differs from the signed-off text"),
    ("S12 one direction only",
     "(a : Risch.NumField.NF P) (q : ℚ) : nfToRat a = some q ↔ a = (q : Risch.NumField.NF P) := by",
     "(a : Risch.NumField.NF P) (q : ℚ) : nfToRat a = some q → a = (q : Risch.NumField.NF P) := by",
     "a weaker statement than signed off (soundness without completeness)"),
    ("D1 frame_inj concluding a single member is zero",
     "    ConstSpan.frame F (∑ i, (c i : K) * F.get i) = 0 → ∑ i, (c i : K) * F.get i = 0 := rfl",
     "    ConstSpan.frame F (∑ i, (c i : K) * F.get i) = 0 → F.length = 0 := rfl",
     "a different class field"),
    ("D4 ratCast dropped to True",
     "    [inst_2 : ToRat K] [self : ToRatLawful K] (q : ℚ), ToRat.toRat? (q : K) = some q := rfl",
     "    [inst_2 : ToRat K] [self : ToRatLawful K] (q : ℚ), True := rfl",
     "the completeness law removed (review M-2's mutant CP7)"),
    ("D2 clearP without the denominator test",
     "  if b.1.den = 1 then b.1.num else 0",
     "  b.1.num",
     "a different definition body"),
    ("D2 lowFam to degree degB - 1",
     "  (F.map fun f => (List.range (C_degB F + 1)).map fun j => (C_clearP F f).coeff j).flatten",
     "  (F.map fun f => (List.range (C_degB F)).map fun j => (C_clearP F f).coeff j).flatten",
     "a different definition body"),
    ("D2 fracFrame with the indices swapped",
     "((C_clearP F a).coeff (i.val / w)) ⟨i.val % w, Nat.mod_lt _ h⟩",
     "((C_clearP F a).coeff (i.val % w)) ⟨i.val % w, Nat.mod_lt _ h⟩",
     "a different definition body"),
    ("D3 QT one level higher",
     "def C_QT (k : ℕ) : Type := LvlK ℚ k",
     "def C_QT (k : ℕ) : Type := LvlK ℚ (k + 1)",
     "a different definition body"),
    ("D3 cvar's new indeterminate the old one",
     "  | k + 1, i => Fin.lastCases (LvlK.t k) (fun j => LvlK.up (C_cvar k j)) i",
     "  | k + 1, i => Fin.lastCases (LvlK.up (C_cvar k 0)) (fun j => LvlK.up (C_cvar k j)) i",
     "a different definition body (only the induction catches it)"),
    ("D4 nfToRat testing coordinate 1",
     "    if ∀ i : Fin P.d, i.val ≠ 0 → Risch.NumField.NF.coord a i = 0 then",
     "    if ∀ i : Fin P.d, i.val ≠ 1 → Risch.NumField.NF.coord a i = 0 then",
     "a different definition body"),
    # M1 (ADR 0039 Part 2, Appendix C v3.2; the lead, 2026-11-18: pinned in M1's merge)
    ("M1 lvlToConst_lawful one level up",
     "theorem lvlToConst_lawful [CharZero K₀] (n : ℕ) : ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n) := by",
     "theorem lvlToConst_lawful [CharZero K₀] (n : ℕ) : ToConstLawful K₀ (LvlK K₀ (n + 1)) (LvlK.cst (n + 1)) := by",
     "a true statement that differs from the signed-off text"),
    ("M1 logStageK_ofQ with eta0 implicit",
     "    [FastResultant K] (η₀ : K) (f : Frac K) :",
     "    [FastResultant K] {η₀ : K} (f : Frac K) :",
     "a binder kind (only #same_binders catches it)"),
    ("M1 logStageK_dyn_ok without the nonzero-logs conjunct (XP11)",
     "        .ok v₀ logs roots ∧ checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p ∧\n        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by",
     "        .ok v₀ logs roots ∧ checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p := by",
     "a weaker statement than signed off (re-review L-1)"),
    ("M1 logStageK_dyn_ok with hT implicit",
     "    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :",
     "    {hT : (T.snoc (.log u hu)).IsLogTower} (hreg : IsRegularTowerK (T.snoc (.log u hu))) :",
     "a binder kind (only #same_binders catches it)"),
    ("M1 logStageK0_dyn_ok allowing no",
     "    ∃ v₀ logs roots p, logStageK (RingHom.id K₀) (FactorProducer.dyn0 K₀) 1 f = .ok v₀ logs roots ∧",
     "    logStageK (RingHom.id K₀) (FactorProducer.dyn0 K₀) 1 f = .no ∨\n    ∃ v₀ logs roots p, logStageK (RingHom.id K₀) (FactorProducer.dyn0 K₀) 1 f = .ok v₀ logs roots ∧",
     "a weaker statement than signed off (the base never answers no)"),
    ("M1 S9a over any C (IsAlgClosed dropped)",
     "theorem integralK_holds {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]",
     "theorem integralK_holds {C L : Type u} [Field C] [CharZero C] [Field L]",
     "a different statement than signed off"),
    ("M1 exists_realizationK without the constant map",
     "    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),\n      ρ.κ = κ := by",
     "    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),\n      True := by",
     "a weaker statement than signed off (v2 M-4: the realization's constant map is the given κ)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem evalQT_one_none :', 'theorem  evalQT_one_none :')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr39Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr39_statements-", dir=SCRATCH))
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
        print("Adr39Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr39Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
