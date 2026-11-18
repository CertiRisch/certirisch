"""Negative control for Test/Adr38Statements.lean (run: python3 scripts/test_adr38_statements.py).

`Test/Adr38Statements.lean` restates ADR 0038's signed-off statements verbatim (G5-S1–S7, S10,
P3a–P3e, P4; G5-D8's cases by `rfl`), each proved by the repository theorem of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md
rules 9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr35_statements.py`; the
perturbations include a stronger statement that is still true (P4 without `hDA`, which `lemmaS5`'s
proof does not use: the check pins the signed-off text, not provability). Copies are compiled from
the repo root in a fresh per-run directory ~/scratch/test_adr38_statements-XXXXXXXX/ (rule 8),
removed when the run passes and kept for inspection when it fails.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr38Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("G5-S1 without 1 ≤ N",
     "(N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ (Y : Divisor inp.C)",
     "(N : ℕ) :\n    ¬ ∃ (Y : Divisor inp.C)",
     "a stronger, false statement (N = 0: 0 = div 1)"),
    ("G5-S1 with amendment C reverted",
     "      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)",
     "      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS inp.s c.ext)",
     "the pre-amendment text (X read on inp.s's extension, not the replaced support)"),
    ("G5-S1 with c implicit",
     "theorem kprime5 (c : KCert5)",
     "theorem kprime5 {c : KCert5}",
     "a binder kind (only #same_binders catches it)"),
    ("G5-S3 over the extended support",
     "PessTorsion inp.C inp.s inp.D := by",
     "PessTorsion inp.C (extS inp.s c.ext) inp.D := by",
     "a different statement than signed off"),
    ("G5-S4 with m + 1",
     "⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by",
     "⇑E = (fun P => (c.m + 1 : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by",
     "a different, false statement"),
    ("G5-S5 with or",
     "¬ (checkK5 inp c = true ∧ checkTor5 inp t = true)",
     "¬ (checkK5 inp c = true ∨ checkTor5 inp t = true)",
     "a stronger, false statement"),
    ("G5-S7 without the noCertificate clause",
     "    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) ∧\n"
     "    (rischG5 prod inp b = .refused (.noCertificate b) ↔\n"
     "      inScope5 inp.C = true ∧ ∀ p ≤ b.maxP, stepG5 prod inp p = none) := by",
     "    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) := by",
     "a weaker statement than signed off"),
    ("G5-S10 up to genus + 1",
     "∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →",
     "∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree + 1 →",
     "a stronger statement than signed off"),
    ("P3b with order k + 1",
     "    Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ)) ↔",
     "    Place.val C (.inl v) z ≤ WithZero.exp (-(k + 1 : ℤ)) ↔",
     "a different, false statement"),
    ("P3c with the exponent k",
     "        (k * (w.μ.natDegree / fw.π.natDegree)) * q := by",
     "        k * q := by",
     "a different statement than signed off"),
    ("P3d with the residue degrees dropped",
     "piHat fm.1.π ^ (wk.2 * ((wk.1.μ.natDegree / fm.1.π.natDegree : ℕ) : ℤ))",
     "piHat fm.1.π ^ wk.2",
     "a different, false statement"),
    ("P3e with e + 1",
     "      WithZero.exp (-(w.e : ℤ)) := by",
     "      WithZero.exp (-(w.e + 1 : ℤ)) := by",
     "a false statement"),
    ("P4 without hDA",
     "(hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E) (hDA : notDA c.E c.A = true)",
     "(hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E)",
     "a stronger statement than signed off (true: lemmaS5 does not use hDA; the text is pinned)"),
    ("P4 without the j ≥ 1 congruence",
     "        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) ∧\n"
     "      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZero c.p ((b j).coeff i) = true) := by",
     "        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) := by",
     "a weaker statement than signed off"),
    ("C0-S2 for unchecked replacements",
     "(hs : checkSupp C B mc Bi mci s = true) (hr : checkSupp C B mc Bi mci (repS s r) = true) :\n    wdivFun C (repS s r) m = wdivFun C s m := by",
     "(hs : checkSupp C B mc Bi mci s = true) :\n    wdivFun C (repS s r) m = wdivFun C s m := by",
     "a stronger, false statement (an unchecked replacement may name other places)"),
    ("C0-S3 with one more coefficient",
     "precAtLeast (repS s r) N₀ = true := by",
     "precAtLeast (repS s r) (N₀ + 1) = true := by",
     "a stronger statement than signed off (true; the text is pinned)"),
    ("C4-S1 without the mc.one hypothesis",
     "(hs : checkSupp C B mc Bi mci s = true) (hone : mc.one.length ≤ C.n) (mD mE : Mults)",
     "(hs : checkSupp C B mc Bi mci s = true) (mD mE : Mults)",
     "a false statement (OneLen.lean: a padded mc.one passes checkMax)"),
    ("C4-S2 with m + 1",
     "∃ t : TCert5, t.m = m ∧ checkTor5 inp t = true := by",
     "∃ t : TCert5, t.m = m + 1 ∧ checkTor5 inp t = true := by",
     "a different statement than signed off"),
    ("C0-S1 with the replacement and the old witness swapped",
     "PlaceIs C (ps.get k) P ↔ PlaceIs C (fw.places.get (Fin.cast hlen k)) P := by",
     "PlaceIs C (fw.places.get (Fin.cast hlen k)) P ↔ PlaceIs C (ps.get k) P := by",
     "an equivalent statement in different text (the check pins the text)"),
    ("G5-D8 with nonTorsion meaning True",
     "(G5Result.nonTorsion c).Holds inp = PessTorsion inp.C inp.s inp.D := rfl",
     "(G5Result.nonTorsion c).Holds inp = True := rfl",
     "a vacuous meaning (review M-2)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem rischG5_sound (prod', 'theorem  rischG5_sound (prod')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr38Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr38_statements-", dir=SCRATCH))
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
        print("Adr38Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr38Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
