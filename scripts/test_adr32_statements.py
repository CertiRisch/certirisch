"""Negative control for Test/Adr32Statements.lean (run: python3 scripts/test_adr32_statements.py).

`Test/Adr32Statements.lean` restates ADR 0032's signed-off statements proved so far verbatim (it
grows with each stage), each proved by the repository lemma of the same name, with `type_of%`
`rfl` and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr23_statements.py` (the lead,
2026-11-13: "Statements exactly as signed off, mirrored in a Test/*Statements.lean file so any drift
fails to compile"); the perturbation list grows with the statements. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr32_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept for inspection when it fails.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr32Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("GI-S2 without the derivative-matrix check",
     "    (h : checkDeriv inp.C c.B c.dw = true) (i : ℕ) (hi : i < inp.C.n) :",
     "    (i : ℕ) (hi : i < inp.C.n) :",
     "a stronger, false statement (any M)"),
    ("GI-S2 without the curve check",
     "theorem GReal.deriv_bL (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)\n    (h : checkDeriv",
     "theorem GReal.deriv_bL (R : GReal inp Ck L) (c : GCert)\n    (h : checkDeriv",
     "a stronger statement than signed off"),
    ("GI-S2 with the index bound dropped",
     "(i : ℕ) (hi : i < inp.C.n) :\n    R.vx c.dw.E",
     "(i : ℕ) :\n    R.vx c.dw.E",
     "a stronger, false statement (rows beyond n)"),
    ("GI-S2 with E dropped",
     "    R.vx c.dw.E * (R.bL c.B i)′ = ∑",
     "    (R.bL c.B i)′ = ∑",
     "a different, false statement"),
    ("GI-S2 with c implicit",
     "theorem GReal.deriv_bL (R : GReal inp Ck L) (c : GCert)",
     "theorem GReal.deriv_bL (R : GReal inp Ck L) {c : GCert}",
     "a binder kind (only #same_binders catches it)"),
    ("GI-S3 without the source check",
     "    (hs : checkSrcG inp c = true) (h : checkHerm inp.C c.B c.dw c.g c.hw = true) :\n    R.gVal",
     "    (h : checkHerm inp.C c.B c.dw c.g c.hw = true) :\n    R.gVal",
     "a stronger, false statement (the basis coordinates of another integrand)"),
    ("GI-S3 without the Hermite check",
     "    (hs : checkSrcG inp c = true) (h : checkHerm inp.C c.B c.dw c.g c.hw = true) :\n    R.gVal",
     "    (hs : checkSrcG inp c = true) :\n    R.gVal",
     "a stronger, false statement (any remainder)"),
    ("GI-S3 with the remainder dropped",
     "    R.gVal = (R.eVal c.B c.hw.h)′ + R.eVal c.B c.hw.r := by",
     "    R.gVal = (R.eVal c.B c.hw.h)′ := by",
     "a different, false statement"),
    ("GI-S3 with the constants in another universe",
     "theorem GReal.herm_sound (R : GReal inp Ck L)",
     "theorem GReal.herm_sound {Ck' : Type} (R : GReal inp Ck L)",
     "a different statement (an extra binder)"),
    ("GI-D5's degree pin with the wrong degree",
     "Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n := R.deg",
     "Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n + 1 := R.deg",
     "a different condition than the field GReal.deg (amendment A1)"),
    ("GI-D5's degree pin over Ck(y)",
     "Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n := R.deg",
     "Module.finrank (IntermediateField.adjoin Ck {R.y}) L = inp.C.n := R.deg",
     "a different condition than the field GReal.deg (amendment A1)"),
    ("GI-S1 without the curve check",
     "theorem checkCurveG_absIrr (c : GCert) (h : checkCurveG inp c = true) :",
     "theorem checkCurveG_absIrr (c : GCert) :",
     "a stronger, false statement (y² = 2x²: no rational place)"),
    ("GI-S1 over Q(x) only",
     "    Irreducible (inp.C.toPoly.map ((algebraMap (Polynomial (AlgebraicClosure ℚ))",
     "    Irreducible (inp.C.toPolyK) ∨ Irreducible (inp.C.toPoly.map ((algebraMap (Polynomial (AlgebraicClosure ℚ))",
     "a weaker statement than signed off"),
    ("GI-S4 without the nilpotency check",
     "    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)\n    (hi : checkResInf inp.C c = true)\n    (he : HasElementaryIntegralAnyConstants",
     "    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)\n    (hi : checkResInf inp.C c = true)\n    (he : HasElementaryIntegralAnyConstants",
     "a stronger, false statement (y^3 = x^4 + 2, g = 1/x: log x, no antiderivative in L)"),
    ("GI-S4 without the residue check at infinity",
     "    (hi : checkResInf inp.C c = true)\n    (he : HasElementaryIntegralAnyConstants",
     "    (he : HasElementaryIntegralAnyConstants",
     "a stronger, false statement (y^2 = x^6 + 2, g = x^2/y: residues +-1/3 at infinity)"),
    ('GI-S5 without the L(D) certificate check',
     '    (mD : Mults) (hD : dInf inp.C c = some mD) (hl : checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc = true)',
     '    (mD : Mults) (hD : dInf inp.C c = some mD)',
     'a stronger statement (no certified basis of L(D))'),
    ('GI-S6 without the Hermite check',
     '    (hd : checkDeriv inp.C c.B c.dw = true) (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)',
     '    (hd : checkDeriv inp.C c.B c.dw = true)',
     'a stronger, false statement (review H-1: r.d = 0, gis6_counter)'),
    ('GI-S7 with an extra hypothesis',
     'theorem rischGC_sound (prod : GInput → GCert) (inp : GInput) (R : GReal inp Ck L) :',
     'theorem rischGC_sound (prod : GInput → GCert) (inp : GInput) (R : GReal inp Ck L) (hR : R.x = R.y) :',
     'a weaker statement than signed off'),
    ('GI-S8 without the notCurve disjunct',
     '      (r = .notCurve ∧ checkCurveG inp c = false) ∨\n',
     '',
     'a false statement (a notCurve refusal satisfies no remaining disjunct)'),
    ('GI-S10 with integral twice',
     '(h₂ : rischGC p₂ inp = .notElementary c₂)',
     '(h₂ : rischGC p₂ inp = .integral c₂)',
     'a false statement (two producers may both answer integral)'),
    ("GI-S9 without the curve check",
     "theorem exists_gReal (c : GCert) (hc : checkCurveG inp c = true) :",
     "theorem exists_gReal (c : GCert) :",
     "a stronger, false statement (a reducible f has no realization)"),
    ("GI-S9 without CharZero L",
     "      (_ : CharZero L), Nonempty (GReal inp (AlgebraicClosure ℚ) L) := by",
     "      Nonempty (GReal inp (AlgebraicClosure ℚ) L) := by",
     "a different statement than signed off"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem GReal.deriv_bL (R', 'theorem  GReal.deriv_bL (R')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr32Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr32_statements-", dir=SCRATCH))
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
        print("Adr32Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr32Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
