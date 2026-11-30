"""Negative control for Test/Adr57Statements.lean (run: python3 scripts/test_adr57_statements.py).

`Test/Adr57Statements.lean` pins the generic texts that ADR 0057's amendments B and C changed:
`IsExpansion` (body), `atInf_equiv`, `phiInf` (body) and `phiInf_unique`. It also pins S9's K-linearity
conjunct (the amendments review, L-1). Each statement copy is proved by the repository lemma, with
`type_of%` `rfl` and `#same_binders` comparisons; each body pin is `Iff.rfl` or `rfl`. This script
shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to
compile, and the unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr11A_statements.py`. Copies are compiled from the repo root in a fresh per-run
directory ~/scratch/test_adr57_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr57Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

KLIN = "      ∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a"

# (name, old, new, why it must fail)
PERTURB = [
    ('IsExpansion pin without amendment B\'s conjunct (the unamended body)',
     "        (ε (yF C)).coeff (w.ys.length : ℤ) = ι (AdjoinRoot.mk _ (CPolynomial.toPoly w.z0)) ∧\n"
     "        ∀ a : K, ε (algebraMap K (FF C) a) =\n"
     "          HahnSeries.C (ι (algebraMap K (AdjoinRoot (CPolynomial.toPoly w.μ)) a))) := Iff.rfl",
     "        (ε (yF C)).coeff (w.ys.length : ℤ) = ι (AdjoinRoot.mk _ (CPolynomial.toPoly w.z0))) := Iff.rfl",
     'a different body (only the body pin catches it)'),
    ('IsExpansion pin: the constants sent through ι without algebraMap into K(θ) (a constant 0)',
     "          HahnSeries.C (ι (algebraMap K (AdjoinRoot (CPolynomial.toPoly w.μ)) a))) := Iff.rfl",
     "          HahnSeries.C (ι 0)) := Iff.rfl",
     'a different body'),
    ('phiInf pin: another choice of isomorphism (Classical.choice, not choose from S5)',
     "    Risch.GC.K.phiInf C = Classical.choose (Risch.GC.K.atInf_equiv (C := C)) := rfl",
     "    Risch.GC.K.phiInf C =\n"
     "      Classical.choice ⟨Classical.choose (Risch.GC.K.atInf_equiv (C := C))⟩ := rfl",
     'a different body (not definitionally the S5 choice)'),
    ('S5 without amendment C\'s conjunct',
     "      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧\n" + KLIN + " := by\n"
     "  exact _root_.Risch.GC.K.atInf_equiv C",
     "      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ := by\n"
     "  exact _root_.Risch.GC.K.atInf_equiv C",
     'a weaker statement (type_of% differs)'),
    ('S5 with C implicit',
     "theorem atInf_equiv {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K)",
     "theorem atInf_equiv {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K}",
     'a binder kind (only #same_binders catches it)'),
    ('D-S0 without the K-linearity condition (the unamended statement: false over Q(i))',
     "    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧\n"
     "      ∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a) ↔",
     "    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹) ↔",
     'a stronger, false statement (Test/K0AmendB.lean)'),
    ('D-S0 with φ implicit',
     "    [Fact (Irreducible C.toPolyK)] (φ : FF C ≃+* FF C.atInf) :",
     "    [Fact (Irreducible C.toPolyK)] {φ : FF C ≃+* FF C.atInf} :",
     'a binder kind (only #same_binders catches it)'),
    ('S9 without φ\'s K-linearity (review L-1)',
     "      φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧\n"
     "      (∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a) ∧\n"
     "      Function.Injective P ∧",
     "      φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧\n"
     "      Function.Injective P ∧",
     'a weaker statement (type_of% differs)'),
    ('S9 with S implicit',
     "    [Inhabited W] (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]\n"
     "    [Fact (Irreducible C.atInf.toPolyK)] (B : OrderBasis K)",
     "    [Inhabited W] {S : IrrCertSystem K W} (C : Curve K) [Fact (Irreducible C.toPolyK)]\n"
     "    [Fact (Irreducible C.atInf.toPolyK)] (B : OrderBasis K)",
     'a binder kind (Appendix A keeps S explicit; only #same_binders catches it)'),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem phiInf_unique {K', 'theorem  phiInf_unique {K')]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr57Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr57_statements-", dir=SCRATCH))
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
        print("Adr57Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr57Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
