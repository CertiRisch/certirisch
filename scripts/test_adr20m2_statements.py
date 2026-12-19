"""Negative control for Test/Adr20M2Statements.lean (run: python3 scripts/test_adr20m2_statements.py).

`Test/Adr20M2Statements.lean` restates ADR 0020's milestone-2 (route S) statements U14–U20 verbatim
(signed off 2026-11-21 as draft v2b, Appendix C), each proved by the repository lemma of the same
name, with `type_of%` `rfl` and `#same_binders` comparisons, and pins T8–T12 and the statement
helpers to their signed-off bodies by `rfl`. This script shows the check has teeth (CLAUDE.md rules
9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr20_statements.py`.

The perturbations include weaker statements (a conclusion conjunct dropped, ∧ to ∨), stronger ones
(a hypothesis dropped or weakened), changed binder kinds (caught by `#same_binders` only), and a
changed body for each pinned definition. Docstrings are not compared. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr20m2_statements-XXXXXXXX/ (rule 8),
removed when the run passes and kept for inspection when it fails.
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
SRC = ROOT / "Test" / "Adr20M2Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("U14 without the IsAlgebraic conjunct",
     "        IsAlgebraic (Bh R) (Scaled.of (R.ev X) : Scaled L (sH R)) ∧\n",
     "",
     "a weaker conclusion"),
    ("U14 without hh",
     "theorem halve_realization {inp : HypInput} (hh : checkHalve inp = true)\n    (R",
     "theorem halve_realization {inp : HypInput}\n    (R",
     "a stronger, false statement (an input that is not even)"),
    ("U15 from checkHalve only",
     "theorem checkHalf_not_elementary {inp : HypInput} {c : TorHCert} (h : checkHalf inp c = true)",
     "theorem checkHalf_not_elementary {inp : HypInput} {c : TorHCert} (h : checkHalve inp = true)",
     "a stronger, false statement (no certificate checked)"),
    ("U16 without Algebra.IsAlgebraic",
     "theorem rischTorH_sound [Algebra.IsAlgebraic ℚ K] (prodA",
     "theorem rischTorH_sound (prodA",
     "a stronger statement than signed off"),
    ("U17 without hnr",
     "    (hr : rischTor prodA prodL prodK prodT inp = r) (hnr : ∀ a b c d, r ≠ .refused a b c d) :",
     "    (hr : rischTor prodA prodL prodK prodT inp = r) :",
     "a stronger, false statement (refusals are not kept)"),
    ("U18 with ∨ for ∧",
     "      prodH inp = none) ∧\n",
     "      prodH inp = none) ∨\n",
     "a weaker conclusion"),
    ("U19 with hK implicit",
     "    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by",
     "    {hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true} : False := by",
     "a binder kind (only #same_binders catches it)"),
    ("U20 with h implicit",
     "theorem exists_realization_torH [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorHCert}\n    (h : checkHalf inp c = true)",
     "theorem exists_realization_torH [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorHCert}\n    {h : checkHalf inp c = true}",
     "a binder kind (only #same_binders catches it)"),
    ("T10 checkHalve pinned: A = 0 dropped",
     "    checkSrcH inp && decide (inp.A = 0) &&\n    decide (subst",
     "    checkSrcH inp &&\n    decide (subst",
     "a changed definition body (rfl pin)"),
    ("T9 halve pinned: Q in place of u*Q",
     "    (⟨X * halfRat inp.P, xyTimesY B', 0, B'⟩ : HypInput) := rfl",
     "    (⟨halfRat inp.P, xyTimesY B', 0, B'⟩ : HypInput) := rfl",
     "a changed definition body (rfl pin)"),
    ("T8 xyTimesY pinned: no y",
     "example : xyTimesY = fun (g : Lvl 0) => XYExpr.mul (Risch.Route.lvlXY g) .y := rfl",
     "example : xyTimesY = fun (g : Lvl 0) => XYExpr.mul (Risch.Route.lvlXY g) (.rat 1) := rfl",
     "a changed definition body (rfl pin)"),
    ("T8 halfRat pinned: index i, not 2i",
     "    polyOf (fun i => pcoeff g (2 * i)) (pdeg g / 2) /",
     "    polyOf (fun i => pcoeff g i) (pdeg g / 2) /",
     "a changed definition body (rfl pin)"),
    ("T10 checkHalf pinned: no checkTor",
     "    checkCurve inp c.curve && checkHalve inp && checkTor (halve inp) c.tor := rfl",
     "    checkCurve inp c.curve && checkHalve inp := rfl",
     "a changed definition body (rfl pin)"),
    ("T11 rischTorH pinned: no certificate answers checkFails",
     "        | none => .refused why whyLog whyK whyT .noCertificate\n        | some c =>\n          if h",
     "        | none => .refused why whyLog whyK whyT .checkFails\n        | some c =>\n          if h",
     "a changed definition body (rfl pin)"),
    ("T12 meaning pinned: hasGen conjunct dropped",
     "      (inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal) := rfl",
     "      (¬ HasElementaryIntegralAnyConstants L R.srcVal) := rfl",
     "a changed meaning (rfl pin)"),
    ("helper Bh pinned: x*y dropped",
     "      (Set.range (fun g => Scaled.of (R.ev (sqHom g))) ∪ {Scaled.of (R.ev X * R.y)}) := rfl",
     "      (Set.range (fun g => Scaled.of (R.ev (sqHom g)))) := rfl",
     "a changed statement helper (rfl pin)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem halve_realization {inp', 'theorem  halve_realization {inp')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr20M2Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr20m2_statements-", dir=SCRATCH))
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
        print("Adr20M2Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr20M2Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
