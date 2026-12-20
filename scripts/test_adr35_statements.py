"""Negative control for Test/Adr35Statements.lean (run: python3 scripts/test_adr35_statements.py).

`Test/Adr35Statements.lean` restates ADR 0035's signed-off statements proved so far verbatim (it
grows with each stage), each proved by the repository lemma of the same name, with `type_of%`
`rfl` and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr32_statements.py`; the perturbations include GI5-S7c's
(ii″e) and its citations by GI5-S7 and GI5-S7b (the lead's brief for v4). Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr35_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)
from statement_perturb import perturb, sorry_for  # noqa: E402  (T5: only the pins judge a perturbed statement)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr35Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("GI5-S1a without r.d ≠ 0",
     "{mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) {r : BElt} (hd : r.d ≠ 0) {π : PQ}",
     "{mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) {r : BElt} {π : PQ}",
     "a stronger statement than signed off"),
    ("GI5-S1b with the residue negated",
     "    p.res (R.eVal B r) = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ := by\n  exact _root_.Risch.GCInt.GReal.res_inf_read",
     "    p.res (R.eVal B r) = -(CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ := by\n  exact _root_.Risch.GCInt.GReal.res_inf_read",
     "a different, false statement"),
    ("GI5-S2 without the inverse check",
     "    (hd : checkDeriv inp.C c.B c.dw = true) {pc : PCert}\n    (hp : checkInv inp.C c pc = true) :",
     "    (hd : checkDeriv inp.C c.B c.dw = true) {pc : PCert} :",
     "a stronger, false statement (u = 0)"),
    ("GI5-S5 with the remainder exit on charLog = false",
     "        charLog inp.C c (ratRes c.s v) c5.logs = true) ∧",
     "        charLog inp.C c (ratRes c.s v) c5.logs = false) ∧",
     "a false statement (the run's routing)"),
    ("GI5-S6 without the existence conjunct",
     "          p.res R.gVal = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ) ∧\n      ∃ p : DPlace Ck L, p.res R.gVal ∉ Set.range (algebraMap ℚ Ck) := by",
     "          p.res R.gVal = (CPolynomial.toPoly v).eval₂ (algebraMap ℚ Ck) θ) := by",
     "a weaker statement than signed off"),
    ("GI5-S7c with c implicit",
     "theorem GReal.listedEmb (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)",
     "theorem GReal.listedEmb (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {c : GCert}",
     "a binder kind (only #same_binders catches it)"),
    ("GI5-S7c without the curve check",
     "    (hc : checkCurveG inp c = true) : R.ListedEmb c.s := by",
     "    : R.ListedEmb c.s := by",
     "a stronger, false statement (an unchecked support)"),
    ("GI5-S7c over the finite fibres only",
     "    (hc : checkCurveG inp c = true) : R.ListedEmb c.s := by\n  exact _root_.Risch.GCInt.GReal.listedEmb (R := R) (c := c) (hc := hc)",
     "    (hc : checkCurveG inp c = true) : R.ListedEmb c.s ∧ True := by\n  exact _root_.Risch.GCInt.GReal.listedEmb (R := R) (c := c) (hc := hc)",
     "a different statement than signed off"),
    ("GI5-S7 without (ii″e)",
     "        p.res R.gVal = 0) ∧\n      R.ListedEmb s ∧\n      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →\n        p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)) := by",
     "        p.res R.gVal = 0) ∧\n      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p →\n        p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)) := by",
     "a weaker statement than signed off (v3's clause dropped)"),
    ("GI5-S7 with D(A) unscaled",
     "        ((D.at A : ℤ) : Ck) = (N : Ck) * p.res R.gVal) ∧",
     "        ((D.at A : ℤ) : Ck) = p.res R.gVal) ∧",
     "a false statement (D = N·ρ)"),
    ("GI5-S7b without (ii″e)",
     "        p.res R.gVal = 0) ∧\n      R.ListedEmb s := by",
     "        p.res R.gVal = 0) := by",
     "a weaker statement than signed off (v4's clause dropped)"),
    ("GI5-S7b with the log part's orders dropped",
     "        p.res R.gVal = (ts.map fun t => (t.a : Ck) * ((p.φ (R.uVal c.B s t.pc)).order : Ck)).sum) ∧",
     "        p.res R.gVal = (ts.map fun t => (t.a : Ck)).sum) ∧",
     "a different, false statement"),
    ("GI5-S8 with integral twice",
     "    (h₂ : rischGC5 p₂ inp = .notElementary c₂ t₂) : False := by",
     "    (h₂ : rischGC5 p₂ inp = .integral c₂ t₂) : False := by",
     "a false statement (two producers may both answer integral)"),
    ("GI5-S9b without the shared witnesses at ∞",
     "    (hb : (p₁ inp).base.s.inf.places = (p₂ inp).base.s.inf.places) (c₁ c₂ : GCert)",
     "    (c₁ c₂ : GCert)",
     "a stronger statement than signed off (F-1)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem GReal.listedEmb (R', 'theorem  GReal.listedEmb (R')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr35Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr35_statements-", dir=SCRATCH))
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
        rc, out = compile_copy(work, name, perturb(src, old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr35Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr35Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
