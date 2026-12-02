"""Negative control for Test/Adr58BB5Statements.lean (run: python3 scripts/test_adr58bb5_statements.py).

`Test/Adr58BB5Statements.lean` pins stage B5's signed texts of ADR 0058 part B v3's Appendix A (signed off
2026-11-30): M2-S22a, M2-S20, M2-D26 (body), M2-S20b, M2-D12 (header), M2-S7K as amended in §11k, M2-S7Ke,
S7Kc, S7Kd, S7Kb, and the headline M2-S1; for sign-off with the B4/B5 package, the text of
`zetaBeta_of_primeOKA` and §11l's fixed `rbBranch2` body. The theorems are checked by `type_of%` `rfl`
and `#same_binders`, the bodies by `rfl`. This script shows the check has teeth (CLAUDE.md rules 9, 9b):
each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change)
must pass. On the pattern of `scripts/test_adr58bb4_statements.py`. Copies are compiled from the repo root
in a fresh per-run directory ~/scratch/test_adr58bb5_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr58BB5Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("§11k: M2-S7K unamended (hK' algebraic, not FiniteDimensional)",
     "(hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K']",
     "(hK : Algebra.IsAlgebraic ℚ K) (hK' : Algebra.IsAlgebraic ℚ K')",
     "the unamended text (the repo lemma needs the instance; binders differ)"),
    ("M2-S7Kd without hK' (a stronger statement)",
     ["[DecidableEq K'] [CharZero K'] (hK' : Algebra.IsAlgebraic ℚ K') (ι : K →+* K') (C : Curve K)",
      "exists_place_overK hK' ι C C' hC ιF hx hy hc Q'"],
     ["[DecidableEq K'] [CharZero K'] (ι : K →+* K') (C : Curve K)",
      "exists_place_overK (by sorry) ι C C' hC ιF hx hy hc Q'"],
     "a stronger statement"),
    ("M2-S7Kc without the index (divBCK D Q' = D Q)",
     "divBCK ι C C' D Q' = (e : ℤ) * D Q :=",
     "divBCK ι C C' D Q' = D Q :=",
     "a different conclusion"),
    ("M2-S7Kc with e = 0 allowed (degenerate index; he dropped)",
     ["(e : ℕ) (he : 1 ≤ e)", "D Q' Q e he hQ"],
     ["(e : ℕ)", "D Q' Q e (by sorry) hQ"],
     "a stronger statement"),
    ("M2-D26 integrality read strictly (< 1)",
     "fun a => decide (‖σ a‖ ≤ 1)",
     "fun a => decide (‖σ a‖ < 1)",
     "a different body (rfl fails)"),
    ("M2-S20 without the splitting hypothesis (ζ, β)",
     "        (∃ ζ β : ℚ_[p], IsPrimitiveRoot ζ n ∧ β ^ n = (a : ℚ_[p])) →\n",
     "",
     "a stronger statement"),
    ("M2-S20b without primeOKA (hp)",
     ["(p : ℕ) [hpr : Fact p.Prime] (hp : primeOKA C.n f gw x₀ p = true)", "x₀ hx p hp αK hα σ'"],
     ["(p : ℕ) [hpr : Fact p.Prime]", "x₀ hx p (by sorry) αK hα σ'"],
     "a stronger statement"),
    ("M2-S7Kb without superM1 (false: A3's y² = x²(x + 2))",
     ["(h : superM1 C = true) [Fact (Irreducible (C.baseChange (NF P)).toPolyK)]",
      "P P' ι C h f hf σ σ' hσ D N hred"],
     ["[Fact (Irreducible (C.baseChange (NF P)).toPolyK)]",
      "P P' ι C (by sorry) f hf σ σ' hσ D N hred"],
     "a stronger statement"),
    ("M2-S22a with B ≤ p",
     "∃ p, B < p ∧ primeOKRBA P C.n f gw x₀ p = true :=",
     "∃ p, B ≤ p ∧ primeOKRBA P C.n f gw x₀ p = true :=",
     "a different conclusion"),
    ("M2-S1 on S1 instead of S2",
     "theorem completeOn_M2 : CompleteOn2 S2 integrateM2 :=",
     "theorem completeOn_M2 : CompleteOn2 S1 integrateM2 :=",
     "a different statement"),
    ("zetaBeta_of_primeOKA with a primitive (n+1)-th root",
     "IsPrimitiveRoot ζ n ∧ β ^ n = ((f.eval",
     "IsPrimitiveRoot ζ (n + 1) ∧ β ^ n = ((f.eval",
     "a different conclusion"),
    ("§11l: rbBranch2's old body (psiOf on inp's factors)",
     "      match psiOf F2 (resFactors J) with",
     "      match psiOf F2 (resFactors inp) with",
     "the unfixed body (rfl fails)"),
    ("§11l: rbBranch2's old body (logBlocks on inp)",
     "          let lb := logBlocks J cs",
     "          let lb := logBlocks inp cs",
     "the unfixed body (rfl fails)"),
    ("rbBranch2 refusing instead of notElementary at notPrin",
     "else if outs.any RBOut.isNotPrin then .notElementary",
     "else if outs.any RBOut.isNotPrin then .refused .outOfScope",
     "a different body (rfl fails)"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem divBCK_spec {K K'", "theorem  divBCK_spec {K K'")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr58BB5Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr58bb5_statements-", dir=SCRATCH))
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
        print("Adr58BB5Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr58BB5Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
