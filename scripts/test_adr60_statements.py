"""Negative control for Test/Adr60Statements.lean (run: python3 scripts/test_adr60_statements.py).

`Test/Adr60Statements.lean` pins ADR 0060's signed texts (Appendix A parts 1-4 and the amendments' blocks, §11ah,
§11at, §11bb): the theorems by `#same_type` and `#same_binders`, the definitions by `pin_def`, the structure by
`#same_inductive`. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. Among the perturbations are the
pre-amendment texts the check must now reject (`checkNF` for `checkNF3`, `precP` for `precP3`, `memCol` before
§11an, `ordFuel3` before §11v), and BodyV3's routing. On the pattern of `scripts/test_adr59_statements.py`. Copies
are compiled from the repo root in a fresh per-run directory ~/scratch/test_adr60_statements-XXXXXXXX/ (rule 8),
removed when the run passes and kept when it fails.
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
SRC = ROOT / "Test" / "Adr60Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    # the theorems
    ("M3-S1 on S2 instead of S3",
     "theorem _root_.Adr60Statements.Risch.AlgC.M3.completeOn_M3 : CompleteOn2 S3 integrateM3",
     "theorem _root_.Adr60Statements.Risch.AlgC.M3.completeOn_M3 : CompleteOn2 S2 integrateM3",
     "another statement (#same_type fails)"),
    ("M3-S2 without superM1",
     "theorem _root_.Adr60Statements.Risch.AlgC.M3.integrateM3_eq_M2 (inp : AlgInput) (h : superM1 inp.C = true) :",
     "theorem _root_.Adr60Statements.Risch.AlgC.M3.integrateM3_eq_M2 (inp : AlgInput) :",
     "a stronger (false) statement"),
    ("M3-S2 with an implicit input",
     "theorem _root_.Adr60Statements.Risch.AlgC.M3.integrateM3_eq_M2 (inp : AlgInput) (h : superM1 inp.C = true) :",
     "theorem _root_.Adr60Statements.Risch.AlgC.M3.integrateM3_eq_M2 {inp : AlgInput} (h : superM1 inp.C = true) :",
     "a binder kind differs (#same_binders fails)"),
    ("exists_primeOKRBS3 without hlen (§11t)",
     "(hA : Risch.AlgC.M3.basePt3 C = some (x₀, y₀)) (hlen : Risch.AlgC.M3.lenInf3 C.n s fK = true) (B : ℕ) :\n"
     "    ∃ p, B < p ∧ Risch.AlgC.M3.primeOKRBS3",
     "(hA : Risch.AlgC.M3.basePt3 C = some (x₀, y₀)) (B : ℕ) :\n"
     "    ∃ p, B < p ∧ Risch.AlgC.M3.primeOKRBS3",
     "the pre-amendment (false) statement"),
    ("prinOf_spec3 with precP (before §11r)",
     "    (hp : Risch.AlgC.M3.precP3 C s mD = true) :",
     "    (hp : precP C s mD = true) :",
     "the pre-amendment statement"),
    # the definitions
    ("BodyV3 routing the rational path on upZero3",
     "    else if upRational3 (red J) then ratBranch3 J (red J) h",
     "    else if upZero3 (red J) then ratBranch3 J (red J) h",
     "a different body (pin_def fails)"),
    ("upZero3 without R∞",
     "def upZero3_A60 (inp : AlgInput) : Bool := isMonoZ (resPoly (upper (red inp))) && isMonoZ (rInf (upper (red inp)))",
     "def upZero3_A60 (inp : AlgInput) : Bool := isMonoZ (resPoly (upper (red inp)))",
     "a different body"),
    ("K1 admitting genus 0",
     "  | some T => sqfreeQ T && decide (1 ≤ kumGenus C.n T.natDegree)",
     "  | some T => sqfreeQ T && decide (0 ≤ kumGenus C.n T.natDegree)",
     "a different body"),
    ("ordFuel3 before §11v",
     "def ordFuel3_A60 (p n d : ℕ) : ℕ := (p * n + 1) ^ (kumGenus n d + n) * (kumGenus n d + n + 1) ^ n",
     "def ordFuel3_A60 (p n d : ℕ) : ℕ := (n * (p ^ kumGenus n d + 1) + n) ^ kumGenus n d",
     "the pre-amendment body"),
    ("memCol before §11an",
     "  let SA := infCoords C (powB C.n) N 1 (d.set j i)",
     "  let SA := infCoords C (powB C.n) N 1 (List.replicate C.n i)",
     "the pre-amendment body"),
    ("primeOKRBS3 with checkNF (before §11r)",
     "  primeOKRB3 P n f gw x₀ y₀ p && checkNF3 (Risch.GC.K.nfAt P p) n s fK",
     "  primeOKRB3 P n f gw x₀ y₀ p && checkNF (Risch.GC.K.nfAt P p) s fK",
     "the pre-amendment body"),
    # the structure
    ("InfDatum without its index e",
     "  b : ℕ\n  e : ℕ\n  R : K[X]",
     "  b : ℕ\n  R : K[X]",
     "a different structure (#same_inductive fails)"),
    # field names (PROPOSED with #same_inductive's name check; ADR 0062 P2's pin finding: a renamed field passed)
    ("InfDatum with two same-typed fields' names swapped",
     "  a : ℕ\n  b : ℕ\n  e : ℕ\n  R : K[X]",
     "  a : ℕ\n  e : ℕ\n  b : ℕ\n  R : K[X]",
     "the same types in the same order, other names (#same_inductive's name check fails)"),
    ("InfDatum with a field renamed",
     "  e : ℕ\n  R : K[X]\n  br :",
     "  e' : ℕ\n  R : K[X]\n  br :",
     "a renamed field (#same_inductive's name check fails)"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem _root_.Adr60Statements.Risch.AlgC.M3.completeOn_M3 : CompleteOn2", "theorem  _root_.Adr60Statements.Risch.AlgC.M3.completeOn_M3 : CompleteOn2")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr60Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr60_statements-", dir=SCRATCH))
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
        text = sorry_for(text, src, olds)
        rc, out = compile_copy(work, name, text)
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr60Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr60Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
