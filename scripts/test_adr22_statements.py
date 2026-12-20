"""Negative control for Test/Adr22Statements.lean (run: python3 scripts/test_adr22_statements.py).

`Test/Adr22Statements.lean` restates ADR 0022's signed-off statements (S1–S6, S5′) verbatim
(it grows with each stage), each proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. Signed off with
ADR 0022's stage S1 (2026-11-12), on the pattern of `scripts/test_adr23_statements.py`; the
perturbation list grows with the statements.

The perturbations include weaker statements (a conclusion conjunct dropped), stronger ones (a
hypothesis dropped), and a changed binder kind (caught by `#same_binders` only). Docstrings are
not compared. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr22_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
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
SRC = ROOT / "Test" / "Adr22Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("S1 without hp",
     "    (hp : toTrig e = some p) : (routeTrig pr pr2 e).verdict",
     "    : (routeTrig pr pr2 e).verdict",
     "a stronger, false statement (an unrelated p)"),
    ("S1 about a different problem's e_t",
     "= (routeExpr2 pr pr2 p.et).verdict",
     "= (routeExpr2 pr pr2 (.rat 0)).verdict",
     "a different statement (the provenance lost)"),
    ("S2 without hσ",
     "theorem toTrig_sound (σ : QI →+* L)\n    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L)",
     "theorem toTrig_sound (σ : QI →+* L)\n    (S : ExpLog L)",
     "a stronger statement (σ need not land in the constants)"),
    ("S2 without hX",
     "(X : L) (hX : X′ = 1) (e : ExprK QI)",
     "(X : L) (e : ExprK QI)",
     "a stronger, false statement (the zero derivation)"),
    ("S2 without t′ ≠ 0",
     " ∧ t′ ≠ 0 ∧\n    p.et.Defined S t",
     " ∧\n    p.et.Defined S t",
     "a weaker statement than signed off"),
    ("S2 without the factor t′",
     "e.eval σ S X = t′ * p.et.eval S t",
     "e.eval σ S X = p.et.eval S t",
     "a different, false statement"),
    ("S2 with hp implicit",
     "(p : TrigProblem) (hp : toTrig e = some p) :\n    σ",
     "(p : TrigProblem) {hp : toTrig e = some p} :\n    σ",
     "a binder kind (only #same_binders catches it)"),
    ("S4 with the opposite verdict",
     "(h : (routeTrig pr pr2 e).verdict = some false) :\n    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) := by",
     "(h : (routeTrig pr pr2 e).verdict = some true) :\n    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) := by",
     "a different, false statement"),
    ("S5 read by v3's whole-field Routed2.Holds",
     "    trueReads C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))",
     "    Routed2.Holds C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))",
     "a different statement (the re-review's N-H1: false on G0-routed inputs)"),
    ("S5′ with the same constants",
     "    HasElementaryIntegralAnyConstants L (e.eval σ S X) := by",
     "    HasElementaryIntegral L (e.eval σ S X) := by",
     "a stronger statement than signed off"),
    ("S3 with its conclusion dropped",
     "(hdef : e.Defined σ S X) : (routeTrig pr pr2 e).Holds C σ S X := by",
     "(hdef : e.Defined σ S X) : True := by",
     "a weaker statement than signed off"),
    ("S6 without definedness in hmod",
     "      e.Defined σ S X) :",
     "      True) :",
     "a stronger statement (models where e is undefined)"),
    ("S6 with e implicit",
     "theorem routeTrig_no_flip (pr pr' : Producers) (pr2 pr2' : Producers2) (e : ExprK QI)",
     "theorem routeTrig_no_flip (pr pr' : Producers) (pr2 pr2' : Producers2) {e : ExprK QI}",
     "a binder kind (only #same_binders catches it)"),
    ("S1 with pr implicit",
     "theorem routeTrig_eq (pr : Producers)",
     "theorem routeTrig_eq {pr : Producers}",
     "a binder kind (only #same_binders catches it)"),
    # amendment T2-gcd (signed off 2026-12-19): the bodies' rfl pins, S-T2a, S-T2b and its twin
    ("T2-gcd chooseQ without the sign",
     "    | some m => some (if m < 0 then -g else g)",
     "    | some m => some g",
     "a different body (q's sign no longer the least-|r| element's: mutant 'no sign')"),
    ("T2-gcd chooseQ answering on g = 0",
     "  if g = 0 then none else\n    match _root_.Risch.Trig.leastAbs rs with",
     "  if False then none else\n    match _root_.Risch.Trig.leastAbs rs with",
     "a different body (some 0 on [0] and on the empty fold)"),
    ("T2-gcd leastAbs with the later element winning ties",
     "    | some p => if |q| < |p| then some q else some p) none\n\ndef chooseQBody",
     "    | some p => if |q| ≤ |p| then some q else some p) none\n\ndef chooseQBody",
     "a different body (the tie rule: -2 vs 2)"),
    ("T2-gcd ratGcd over one denominator",
     "  ((Int.gcd (a.num * b.den) (b.num * a.den) : ℕ) : ℚ) / ((a.den * b.den : ℕ) : ℚ)\n\ndef leastAbsBody",
     "  ((Int.gcd (a.num * b.den) (b.num * a.den) : ℕ) : ℚ) / ((a.den : ℕ) : ℚ)\n\ndef leastAbsBody",
     "a different body (a wrong gcd for non-integers)"),
    ("S-T2a with the old q ∈ rs",
     "    q ≠ 0 ∧ q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs} ∧ ∀ r ∈ rs, (r / q).den = 1 :=",
     "    q ≠ 0 ∧ q ∈ rs ∧ ∀ r ∈ rs, (r / q).den = 1 :=",
     "the superseded, now false statement ([2, 3] gives 1)"),
    ("S-T2a without q ≠ 0",
     "    q ≠ 0 ∧ q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs} ∧ ∀ r ∈ rs, (r / q).den = 1 :=",
     "    q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs} ∧ ∀ r ∈ rs, (r / q).den = 1 :=",
     "a weaker statement than signed off"),
    ("S-T2b without h",
     "    {rs : List ℚ} (h : ∀ r ∈ rs, σ (ι * (r : QI)) * X ∈ S.A)\n",
     "    {rs : List ℚ}\n",
     "a stronger, false statement (no node's exponent in S.A)"),
    ("S-T2b twin over the closure of a different set",
     "    {q : ℚ} (hq : q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs}) :\n    (q : L) * X ∈ S.A :=",
     "    {q : ℚ} (hq : q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs ∨ r = 1}) :\n    (q : L) * X ∈ S.A :=",
     "a stronger, false statement (1·X need not be in S.A)"),
    ("S-T2b with q explicit",
     "    {q : ℚ} (hq : q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs}) :\n    σ (ι * (q : QI)) * X ∈ S.A :=",
     "    (q : ℚ) (hq : q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs}) :\n    σ (ι * (q : QI)) * X ∈ S.A :=",
     "a binder kind (only #same_binders catches it)"),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', "theorem routeTrig_eq (pr", "theorem  routeTrig_eq (pr")]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr22Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr22_statements-", dir=SCRATCH))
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
        print("Adr22Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr22Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
