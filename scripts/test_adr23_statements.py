"""Negative control for Test/Adr23Statements.lean (run: python3 scripts/test_adr23_statements.py).

`Test/Adr23Statements.lean` restates ADR 0023's signed-off statements proved so far verbatim
(it grows with each stage), each proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. On the
pattern of `scripts/test_adr23_statements.py` (lead, 2026-11-11: "update the statement check");
the perturbation list grows with the statements.

The perturbations include weaker statements (a conclusion conjunct dropped), stronger ones (a
hypothesis dropped), and a changed binder kind (caught by `#same_binders` only). Docstrings are
not compared. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr23_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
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
SRC = ROOT / "Test" / "Adr23Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("V7 without p ≠ 2",
     "theorem kernel_padic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {g d M",
     "theorem kernel_padic {p : ℕ} [Fact p.Prime] {g d M",
     "a stronger, false statement (p = 2: the kernel test's n2 control)"),
    ("V7 without τ ≠ 0",
     " (hτ0 : τ ≠ 0)",
     "",
     "a stronger, false statement (E = B: V21's witness)"),
    ("V7 without d ≤ g",
     " (hdg : d ≤ g)",
     "",
     "a stronger statement than signed off"),
    ("V7 without Ȳᵢ(0) ≠ 0",
     "    (hYu : ∀ i, PadicInt.toZMod (PowerSeries.constantCoeff (Y i)) ≠ 0)\n",
     "",
     "a stronger statement (Weierstrass centres)"),
    ("V7 with hM implicit",
     " (hM : 1 ≤ M)",
     " {hM : 1 ≤ M}",
     "a binder kind (only #same_binders catches it)"),
    ("V21 without τ = 0",
     " ∧ τ = 0 ∧",
     " ∧",
     "a weaker statement than signed off"),
    ("V1 without its second conclusion",
     "    (cadd g P D₁ D₂).Valid P ∧ (cadd g P D₁ D₂).u.natDegree ≤ g := by",
     "    (cadd g P D₁ D₂).Valid P := by",
     "a weaker statement than signed off"),
    ("V1 without h₂",
     "    (h₁ : D₁.Valid P) (h₂ : D₂.Valid P) :\n    (cadd",
     "    (h₁ : D₁.Valid P) :\n    (cadd",
     "a stronger statement than signed off"),
    ("V2 without deg u > g",
     "    (hdeg : genus inp.P < D.u.natDegree) :\n",
     "    :\n",
     "a stronger statement than signed off"),
    ("V2 with hD implicit",
     " (hD : D.Valid (polyQF d inp.P))",
     " {hD : D.Valid (polyQF d inp.P)}",
     "a binder kind (only #same_binders catches it)"),
    ("V3 without h₂",
     "(h₁ : D₁.Valid (polyQF d inp.P))\n    (h₂ : D₂.Valid (polyQF d inp.P)) :",
     "(h₁ : D₁.Valid (polyQF d inp.P)) :",
     "a stronger statement than signed off"),
    ("V3 with the composition's sign flipped",
     "(mpDiv σ D₁ + mpDiv σ D₂ - mpDiv σ (compose (polyQF d inp.P) D₁ D₂))",
     "(mpDiv σ D₁ + mpDiv σ D₂ + mpDiv σ (compose (polyQF d inp.P) D₁ D₂))",
     "a different statement"),
    ("V4 with k for m",
     "((c.jp.m : ℤ) • mpDiv σ (resDiv inp.P c.res) -",
     "((c.jp.k : ℤ) • mpDiv σ (resDiv inp.P c.res) -",
     "a different statement"),
    ("V4 without B",
     "(mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c))) := by",
     "(mpDiv σ (baseE inp c))) := by",
     "a different statement"),
    ("V5 with M ≥ 0",
     "    ∃ (M : ℕ) (w : L), 1 ≤ M ∧ HasDivG (checkCurve_of_checkRes hc) R w",
     "    ∃ (M : ℕ) (w : L), 0 ≤ M ∧ HasDivG (checkCurve_of_checkRes hc) R w",
     "a weaker, vacuous statement (M = 0, w = 1)"),
    ("V5 without the elementary integral",
     "    (he : HasElementaryIntegralAnyConstants L R.srcVal) :\n    ∃ (M : ℕ)",
     "    :\n    ∃ (M : ℕ)",
     "a stronger, false statement (non-torsion D, no M)"),
    ("V6 without hodd",
     "theorem principal_descent {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)\n    (hodd : Odd (pdeg inp.P))\n",
     "theorem principal_descent {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)\n",
     "the signed-off text before the amendment (even degree: not proved)"),
    ("V6 without A ≠ 0 ∨ B₁ ≠ 0",
     "    ∃ A B₁ : Poly (QF d), (A ≠ 0 ∨ B₁ ≠ 0) ∧\n",
     "    ∃ A B₁ : Poly (QF d),\n",
     "a weaker statement than signed off"),
    ("V6 with hodd implicit",
     "    (hodd : Odd (pdeg inp.P))\n    {d : ℚ}",
     "    {hodd : Odd (pdeg inp.P)}\n    {d : ℚ}",
     "a binder kind (only #same_binders catches it)"),
    ("V8 without N ≥ 1",
     "    (hN : 1 ≤ N)\n    (hprin : ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w\n      ((N : ℤ) • (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c)))) : False := by",
     "    (hprin : ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w\n      ((N : ℤ) • (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c)))) : False := by",
     "a stronger, false statement (N = 0: w = 1)"),
    ("V8 with E for B",
     "      ((N : ℤ) • (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c)))) : False := by\n  exact _root_.Risch.Jac.divisor_facts",
     "      ((N : ℤ) • (mpDiv σ (baseE inp c) - mpDiv σ (baseE inp c)))) : False := by\n  exact _root_.Risch.Jac.divisor_facts",
     "a false statement (0 is principal)"),
    ("V9 without N ≥ 1",
     "    (hN : 1 ≤ N) :\n    ¬ ∃ w : L,",
     "    :\n    ¬ ∃ w : L,",
     "a stronger, false statement (N = 0: w = 1)"),
    ("V12 without hnr",
     "    (hnr : ∀ a b c t, r ≠ .refused a b c t) :\n",
     "    :\n",
     "a stronger, false statement (a refusal is not kept as base)"),
    ("V19 without b' = b",
     "      b' = b ∧ rischTor prodA prodL prodK prodT inp = r ∧",
     "      rischTor prodA prodL prodK prodT inp = r ∧",
     "a weaker statement than signed off"),
    ("V14 with k < maxK",
     "          ∀ t < (shiftMenu res.d inp.P).length, ∀ k ≤ b.maxK,",
     "          ∀ t < (shiftMenu res.d inp.P).length, ∀ k < b.maxK,",
     "a different, weaker statement (the last k unsearched)"),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', 'theorem kernel_padic {p', 'theorem  kernel_padic {p')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr23Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr23_statements-", dir=SCRATCH))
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
        print("Adr23Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr23Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
