"""Negative control for Test/Adr58AS3Statements.lean (run: python3 scripts/test_adr58as3_statements.py).

`Test/Adr58AS3Statements.lean` pins ADR 0058 part A's 42 signed texts (Appendix A with amendments A1 `hK`,
A2 `SuppFacts`, A3 `superM1` in B3) and S3's provenance bodies (`integrateA`, `divBC` and the definitions they
read). Each theorem copy is proved by the repository lemma, with `type_of%` `rfl` and `#same_binders`; each
definition copy is `rfl`-equal to the repository's. This script shows the check has teeth (CLAUDE.md rules
9, 9b): each perturbed copy below must **fail** to compile (the three unamended texts, the two confirmation
fixes undone, a weaker headline, a changed signed body, and changed provenance bodies), and the unmodified
copy (and a whitespace-only change) must pass. On the pattern of `scripts/test_adr58as2_statements.py`.
Copies are compiled from the repo root in a fresh per-run directory ~/scratch/test_adr58as3_statements-XXXXXXXX/
(rule 8), removed when the run passes and kept when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr58AS3Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("A1 undone: torsion_iff_red_bK without hK",
     ["theorem torsion_iff_red_bK (hK : Algebra.IsAlgebraic ℚ K) (S", "_root_.Risch.AlgC.M2.torsion_iff_red_bK hK S C"],
     ["theorem torsion_iff_red_bK (S", "_root_.Risch.AlgC.M2.torsion_iff_red_bK (by sorry) S C"],
     "a stronger statement (type_of% differs)"),
    ("A2 undone: torsion_iff_red_bK's hs as checkSuppK",
     "(hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)",
     "(hs : Risch.GC.K.checkSuppK S C B mc Bi mci s = true)",
     "a different hypothesis (the proof term and type_of% differ)"),
    ("A2 undone: B2's first conjunct as checkSuppK",
     "Risch.GC.K.SuppFacts S (C.baseChange (Risch.NumField.NF P)) B mc Bi mci sK ∧",
     "Risch.GC.K.checkSuppK S (C.baseChange (Risch.NumField.NF P)) B mc Bi mci sK = true ∧",
     "a stronger conclusion (type_of% differs)"),
    ("A3 undone: B3 without superM1",
     ["(C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (f : PQ) (hf : superF C = some f) {p : ℕ}",
      "_root_.Risch.AlgC.M2.redEq_baseChange P C h f hf"],
     ["(C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (f : PQ) (hf : superF C = some f) {p : ℕ}",
      "_root_.Risch.AlgC.M2.redEq_baseChange P C (by sorry) f hf"],
     "a stronger, false statement (Test/Adr58AS3B3Counter.lean; type_of% differs)"),
    ("M-A1 undone: taylorDetR_normal without hgcd",
     ["(f : PQ) (hgcd : Nat.gcd n f.natDegree = 1) (x y : L)", "_root_.Risch.AlgC.M2.taylorDetR_normal n f hgcd x"],
     ["(f : PQ) (x y : L)", "_root_.Risch.AlgC.M2.taylorDetR_normal n f (by sorry) x"],
     "a stronger statement (type_of% differs)"),
    ("M-A2 undone: exists_place_over without hK",
     ["(hK : Algebra.IsAlgebraic ℚ K) (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)] (ι",
      "_root_.Risch.AlgC.M2.exists_place_over K hK C"],
     ["(C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)] (ι",
      "_root_.Risch.AlgC.M2.exists_place_over K (by sorry) C"],
     "a stronger statement (type_of% differs)"),
    ("the headline on S1b (milestone 1's scope)",
     "theorem completeOn_A  : CompleteOn S1 integrateA",
     "theorem completeOn_A  : CompleteOn S1b integrateA",
     "a weaker headline (type_of% differs)"),
    ("zOrder's negative branch without its sign",
     "else -((k / 2 : ℕ) : ℤ)",
     "else ((k / 2 : ℕ) : ℤ)",
     "a different signed body"),
    ("integrateA refusing where basePt finds no point (milestone 1's branch)",
     "  | none => resBranchRA inp J h",
     "  | none => .refused .outOfScope",
     "a different provenance body"),
    ("divBC without the index e",
     "(h.choose_spec.choose : ℤ) * D h.choose",
     "D h.choose",
     "a different provenance body"),
    ("primeOfA's search starting at B",
     "B + 1 + i",
     "B + i",
     "a different signed body"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem redEq_baseChange (P", "theorem  redEq_baseChange (P")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr58AS3Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr58as3_statements-", dir=SCRATCH))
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
        print("Adr58AS3Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr58AS3Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
