"""Negative control for Test/Adr58BB1Statements.lean (run: python3 scripts/test_adr58bb1_statements.py).

`Test/Adr58BB1Statements.lean` pins stage B1's signed texts of ADR 0058 part B v3's Appendix A (signed off
2026-11-30): the theorems by `type_of%` `rfl` and `#same_binders`, the definitions by `rfl`, the structures
by their constructors' and fields' types, and the pattern-matching definitions by one equation per
constructor. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr58as3_statements.py`. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr58bb1_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr58BB1Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("S2 weakened: den ≠ 0 dropped",
     "  superM1 inp.C = true ∧ inp.den ≠ 0\nexample : @c_S2",
     "  superM1 inp.C = true\nexample : @c_S2",
     "a different scope (rfl fails)"),
    ("M2-S15 weakened: the v₀ denominator conjunct dropped",
     "Irreducible (CPolynomial.toPoly b.1)) ∧ R.kx 0 (ratV2 J).den ≠ 0 ∧ (∀ b ∈ (ratPart2 J).2, ∀ ρ",
     "Irreducible (CPolynomial.toPoly b.1)) ∧ (∀ b ∈ (ratPart2 J).2, ∀ ρ",
     "a weaker conclusion (type_of% differs)"),
    ("M2-S15b without hS",
     ["theorem ratLd2_val {J : AlgInput} (hS : superM1 J.C = true) (hd",
      "  _root_.Risch.AlgC.M2.ratLd2_val hS hd R"],
     ["theorem ratLd2_val {J : AlgInput} (hd",
      "  _root_.Risch.AlgC.M2.ratLd2_val (by sorry) hd R"],
     "a stronger statement (type_of% and binders differ)"),
    ("M2-S0 without hμ",
     ["(hμ : ∀ a, r = .integral a → a.μ = pX) :", "  _root_.Risch.AlgC.M2.toR2_holds R r hμ"],
     [":", "  _root_.Risch.AlgC.M2.toR2_holds R r (by sorry)"],
     "a stronger statement"),
    ("ratPart2: the factors not made monic",
     "          (CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1, [(pX, zPolyAElt rs.S)]))",
     "          (fe.1, [(pX, zPolyAElt rs.S)]))",
     "a different body (rfl fails)"),
    ("solveRest2: the extra blocks dropped on the ratCert branch",
     "  | some _ => addBlocks (toR2 (solveRest inp J [])) extra",
     "  | some _ => addBlocks (toR2 (solveRest inp J [])) []",
     "a different body"),
    ("blockVal: the coefficient read at 0",
     "    (b.2.map fun cu => algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum",
     "    (b.2.map fun cu => algebraMap Ck L (cval 0 cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum",
     "a different body"),
    ("ansSqrt2: the coefficient 1/2",
     "[(pC (1 / 4) * pX, ⟨[[-pX, 1]], [1]⟩)]",
     "[(pC (1 / 2) * pX, ⟨[[-pX, 1]], [1]⟩)]",
     "a different hand-built answer"),
    ("A-D5′ without the v-denominator clause",
     "      R.kx 0 a.v.den ≠ 0 ∧\n",
     "",
     "a different meaning (Iff.rfl fails)"),
    ("A-D6′: total for every input",
     "    (∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why) →",
     "    (∀ inp, S inp → ∀ why, run inp ≠ .refused why) →",
     "a different field type"),
    ("toR2 on integral: the logs dropped",
     "    .integral ⟨a.v, [(a.μ, a.logs)]⟩ := rfl",
     "    .integral ⟨a.v, [(a.μ, [])]⟩ := rfl",
     "a different equation"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem ratLd2_val {J", "theorem  ratLd2_val {J")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr58BB1Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr58bb1_statements-", dir=SCRATCH))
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
        print("Adr58BB1Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr58BB1Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
