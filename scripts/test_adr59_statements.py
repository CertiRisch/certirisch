"""Negative control for Test/Adr59Statements.lean (run: python3 scripts/test_adr59_statements.py).

`Test/Adr59Statements.lean` pins ADR 0059 v2 (signed off 2026-12-02): the theorems (the signed draft's text) by
`type_of%` `rfl` and `#same_binders`, the definitions by `rfl` (`pin_def` for `searchFrom`), and the structures
by `#same_inductive`. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below
must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_s2b_statements.py`. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr59_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr59Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    # the theorems
    ("R-S14 without RepLawful",
     "theorem rootFinderFQ_complete (rep : Risch.TB.FQRep) (hrep : RepLawful rep) :",
     "theorem rootFinderFQ_complete (rep : Risch.TB.FQRep) :",
     "a stronger (false) statement"),
    ("R-S6 for nonzero g only",
     "    (h : r ∈ rootsFQ rep g) : (CPolynomial.toPoly g).eval r = 0 :=",
     "    (hg : g ≠ 0) (h : r ∈ rootsFQ rep g) : (CPolynomial.toPoly g).eval r = 0 :=",
     "a weaker statement (binders differ)"),
    ("R-S13′ assuming squarefreeness (M-1's point)",
     "    (hρ : (CPolynomial.toPoly S).eval ρ = 0) : ρ ∈ liftAt (clearQ ps) a :=",
     "    (hsq : Squarefree (CPolynomial.toPoly S)) (hρ : (CPolynomial.toPoly S).eval ρ = 0) :"
     " ρ ∈ liftAt (clearQ ps) a :=",
     "a weaker statement"),
    ("R-S8 with the lc-only bound",
     "      P.totalDegree ≤ (lcZ ps).totalDegree + (lowZ ps).totalDegree :=",
     "      P.totalDegree ≤ (lcZ ps).totalDegree :=",
     "another (false) statement"),
    ("R-S19 claiming the fast path declines",
     "(hsq : Squarefree (CPolynomial.toPoly g)) : (fastPoint (clearQ ps)).isSome :=",
     "(hsq : Squarefree (CPolynomial.toPoly g)) : (fastPoint (clearQ ps)).isNone :=",
     "another statement"),
    ("R-S16 concluding no logs",
     "        checkOkK ι η₀ f v₀ logs roots = some p ∧ ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 :=",
     "        checkOkK ι η₀ f v₀ logs roots = some p ∧ logs = [] :=",
     "another (false) statement"),
    ("R-S10 with Monic back (L-3)",
     "    (P Q : _root_.MvPolynomial (Fin (k + 1)) ℚ) (hPQ : P.coeff 0 = Q.coeff 0)",
     "    (hM : M.Monic) (P Q : _root_.MvPolynomial (Fin (k + 1)) ℚ) (hPQ : P.coeff 0 = Q.coeff 0)",
     "a weaker statement (binders differ)"),
    ("R-S17 with equal lists",
     "    (F.roots g).Perm (G.roots g) :=",
     "    F.roots g = G.roots g :=",
     "another (false) statement"),
    # the definitions
    ("luckyB without the squarefree check",
     "    CPolynomial.gcdMonic Sa (CPolynomial.derivative Sa) == 1",
     "    true",
     "a different body (rfl fails)"),
    ("fastBound without the resultant term (M-3)",
     "    (2 * (St.length - 1) - 1) * (St.map CMvPolynomial.totalDegree).foldr max 0",
     "    0 * (St.map CMvPolynomial.totalDegree).foldr max 0",
     "a different body"),
    ("rootsFQ without verification",
     "  (cands.filter fun r => decide (g.eval r = 0)).dedup",
     "  (cands.filter fun _ => true).dedup",
     "a different body"),
    ("dynR keeping 0",
     "  { FactorProducer.dyn K₀ K with roots := fun R => (F.roots R).filter (· ≠ 0) }",
     "  { FactorProducer.dyn K₀ K with roots := fun R => F.roots R }",
     "a different body"),
    ("searchFrom returning the next index",
     "  | fuel + 1, j => if p j then some j else searchFrom p fuel (j + 1)",
     "  | fuel + 1, j => if p j then some (j + 1) else searchFrom p fuel (j + 1)",
     "a different body (pin_def fails)"),
    ("RepLawful for k = 0 only",
     "def RepLawful_C (rep : Risch.TB.FQRep) : Prop := ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x",
     "def RepLawful_C (rep : Risch.TB.FQRep) : Prop := ∀ (x : FQ 0), FQ.mk (rep x) = x",
     "a different body"),
    # the structures
    ("RootFinder without nodup",
     "  nodup : ∀ g, (roots g).Nodup\n",
     "",
     "a different structure (#same_inductive fails)"),
    ("DynLikeR without nonzero roots",
     "  roots_ne : ∀ p r, r ∈ fp.roots p → r ≠ 0\n",
     "",
     "a different structure"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem rootFinderFQ_complete (rep", "theorem  rootFinderFQ_complete (rep")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr59Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr59_statements-", dir=SCRATCH))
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
        olds, news = (old, new) if isinstance(old, list) else ([old], [new])
        bad = [o for o in olds if src.count(o) != 1]
        if bad:
            fails.append(f"{name}: a pattern does not occur exactly once (the file changed?): {bad[0][:60]!r}")
            continue
        text = src
        for o, n in zip(olds, news):
            text = text.replace(o, n)
        rc, out = compile_copy(work, name, text)
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr59Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr59Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
