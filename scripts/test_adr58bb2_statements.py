"""Negative control for Test/Adr58BB2Statements.lean (run: python3 scripts/test_adr58bb2_statements.py).

`Test/Adr58BB2Statements.lean` pins stage B2's signed texts of ADR 0058 part B v3's Appendix A (signed off
2026-11-30; `psiOf`'s body as amended at B2): the theorems by `type_of%` `rfl` and `#same_binders`, the
definitions by `rfl`. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr58as3_statements.py`. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr58bb2_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr58BB2Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("checkPsi: the H-1 clause (linear maps 0) dropped",
     "  (!(Rs.any fun R => decide (2 ≤ R.natDegree)) ||\n    (List.range Rs.length).all fun i => decide (2 ≤ (Rs.getD i 0).natDegree) || (cs.getD i []).all (· == 0)) &&\n",
     "",
     "a different body (rfl fails)"),
    ("checkPsi: the degree check dropped",
     "    (cs.getD i []).all fun c => decide (c.natDegree < (Rs.getD i 0).natDegree)) &&",
     "    true) &&",
     "a different body"),
    ("psiOf: the solution's linear unknowns not zeroed",
     "  | .inl x => some (psiOfVec Rs ((List.range nc).toArray.map fun c => if zs.contains c then 0 else x.getD c 0))",
     "  | .inl x => some (psiOfVec Rs ((List.range nc).toArray.map fun c => x.getD c 0))",
     "a different body"),
    ("psiOf: the columns not zeroed",
     "    if zs.contains c then 0 else row.getD c 0",
     "    row.getD c 0",
     "a different body"),
    ("reconE: pi_rho skipped",
     "psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ (avgOver ρ v)\nexample",
     "psiAt (cs.getD i []) (Rs.getD i 0).natDegree ρ v\nexample",
     "a different body"),
    ("psiAt: c_k read at 0",
     "  ∑ k ∈ Finset.range d, cval ρ (c.getD k 0) * (coordAt d ρ w k : Ck)",
     "  ∑ k ∈ Finset.range d, cval 0 (c.getD k 0) * (coordAt d ρ w k : Ck)",
     "a different body"),
    ("linCols: degree-2 factors",
     "fun i => ds.getD i 0 == 1).map",
     "fun i => ds.getD i 0 == 2).map",
     "a different body"),
    ("M2-S12 without the linear-zero conjunct",
     "(∀ i < Rs.length, (Rs.getD i 0).natDegree = 1 → ∀ c ∈ cs.getD i [], c = 0) ∧ ∀ v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)), reconE Rs cs v = v :=\n  _root_.Risch.AlgC.M2.exists_recon",
     "∀ v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)), reconE Rs cs v = v :=\n  _root_.Risch.AlgC.M2.exists_recon",
     "a weaker conclusion (type_of% differs)"),
    ("M2-S12b without hnd",
     ["theorem psiOf_spec (F : FactorDeliverable) (Rs : List PQ) (hnd : Rs.Nodup) (hRs",
      "  _root_.Risch.AlgC.M2.psiOf_spec F Rs hnd hRs"],
     ["theorem psiOf_spec (F : FactorDeliverable) (Rs : List PQ) (hRs",
      "  _root_.Risch.AlgC.M2.psiOf_spec F Rs (by sorry) hRs"],
     "a stronger statement (type_of% and binders differ)"),
    ("M2-S12a: E = id claimed off V",
     ["(v : Ck) (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck))) : reconE Rs cs v = v :=\n  _root_.Risch.AlgC.M2.checkPsi_sound F Rs hRs cs hc v hv"],
     ["(v : Ck) : reconE Rs cs v = v :=\n  _root_.Risch.AlgC.M2.checkPsi_sound F Rs hRs cs hc v (by sorry)"],
     "a stronger statement"),
    ("M2-S11: separation over the roots of zero polynomials too",
     ["theorem avgOver_separates (Rs : List PQ) (hRs : ∀ R ∈ Rs, CPolynomial.toPoly R ≠ 0) (v : Ck)",
      "  _root_.Risch.AlgC.M2.avgOver_separates Rs hRs v hv h0"],
     ["theorem avgOver_separates (Rs : List PQ) (v : Ck)",
      "  _root_.Risch.AlgC.M2.avgOver_separates Rs (by sorry) v hv h0"],
     "a stronger statement"),
    ("M2-S8b: the map on the wrong side",
     ": avgOver (σ ρ) (σ v) = σ (avgOver ρ v) :=",
     ": avgOver (σ ρ) v = σ (avgOver ρ v) :=",
     "a different statement"),
    ("M2-S7c: the root-containment conjunct dropped",
     " ∧ 1 ≤ Ri.natDegree ∧ ∀ {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (ρ : Ck), cval ρ Ri = 0 → cval ρ (resPoly (upper (red inp))) = 0 :=",
     " ∧ 1 ≤ Ri.natDegree :=",
     "a weaker conclusion"),
    ("psGen: the p_0 term included at m <= d (the spike's first bug)",
     "    for k in [1:(min (m - 1) d) + 1] do",
     "    for k in [1:(min m d) + 1] do",
     "a different body"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem psiOf_spec (F", "theorem  psiOf_spec (F")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr58BB2Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr58bb2_statements-", dir=SCRATCH))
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
        print("Adr58BB2Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr58BB2Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
