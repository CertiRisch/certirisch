"""Negative control for Test/Adr58BB3Statements.lean (run: python3 scripts/test_adr58bb3_statements.py).

`Test/Adr58BB3Statements.lean` pins stage B3's signed texts of ADR 0058 part B v3's Appendix A (signed off
2026-11-30; M2-S21' from §11h): the theorems by `type_of%` `rfl` and `#same_binders`, the definitions with a
signed body by `rfl`, and the four whose body comes for sign-off with the stage (`resDivNF`, `ordRedK`,
`prinOfK`, `supportNK`) by their headers. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must
pass. On the pattern of `scripts/test_adr58bb2_statements.py`. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr58bb3_statements-XXXXXXXX/ (rule 8), removed when the run passes
and kept when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr58BB3Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("M2-S21' replaced by the signed M2-S21 (false: Test/Adr58BB3S21Counter.lean)",
     "∃ (e : ℕ) (z : Ck), 1 ≤ e ∧ p.res (R.gVal - g0Val R) = (e : Ck) * z ∧\n"
     "      (z = 0 ∨ cval z (resPoly (upper (red inp))) = 0) :=",
     "p.res (R.gVal - g0Val R) = 0 ∨ cval (p.res (R.gVal - g0Val R)) (resPoly (upper (red inp))) = 0 :=",
     "a different statement (type_of% differs)"),
    ("M2-S25K without hdeg",
     ["(hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (Ck L : Type)",
      "Bi mci s hs m hm hdeg Ck L R τ D hD u hu hord hunseen"],
     ["(hm : Risch.GC.K.checkMults s m = true) (Ck L : Type)",
      "Bi mci s hs m hm (by sorry) Ck L R τ D hD u hu hord hunseen"],
     "a weaker hypothesis set (type_of% and binders differ)"),
    ("M2-S16: torsion of order exactly 1 claimed",
     ": ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (resField inp i))) (N • D) 0 a :=",
     ": ∃ N : ℕ, N = 1 ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (resField inp i))) (N • D) 0 a :=",
     "a stronger conclusion"),
    ("M2-S11Kb at every precision (hN dropped)",
     ["(N' : ℕ) (hN : 2 ≤ N') (m : Mults) : (∃ (B : Risch.GC.OrderBasis",
      "wdivFunK_fibreOfNK F inp hS hlen i hi h2 S N' hN m"],
     ["(N' : ℕ) (m : Mults) : (∃ (B : Risch.GC.OrderBasis",
      "wdivFunK_fibreOfNK F inp hS hlen i hi h2 S N' (by sorry) m"],
     "a stronger statement"),
    ("M2-S19K: the index e dropped from the residue relation",
     "(if hk : k < (resField inp i).d then a.coord ⟨k, hk⟩ else 0) =\n            (e : ℚ) *",
     "(if hk : k < (resField inp i).d then a.coord ⟨k, hk⟩ else 0) =\n            (1 : ℚ) *",
     "a different statement"),
    ("M2-S22b: B < p dropped",
     "B < p ∧ p.Prime ∧",
     "p.Prime ∧",
     "a weaker conclusion"),
    ("supportNK's header without the precision",
     "(N' : ℕ) : Risch.GC.K.WSuppK (NF P) W :=\n  Risch.AlgC.M2.supportNK F P C s N'",
     ": Risch.GC.K.WSuppK (NF P) W :=\n  Risch.AlgC.M2.supportNK F P C s 2",
     "a different header"),
    ("prinOfK's header without [Inhabited W] (the build had it so before B3's pin)",
     "{W : Type} [Inhabited W] (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=",
     "{W : Type} (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=",
     "a different header (binders differ)"),
    ("ordRedK's header without the fuel",
     "(m : Mults) (fuel : ℕ) : Option ℕ :=\n  Risch.AlgC.M2.ordRedK R C s m fuel",
     "(m : Mults) : Option ℕ :=\n  Risch.AlgC.M2.ordRedK R C s m 0",
     "a different header"),
    ("precNK raised by one",
     "  precN n m\nexample : @c_precNK",
     "  precN n m + 1\nexample : @c_precNK",
     "a different body (rfl fails)"),
    ("HintK without the ys clause",
     " ∧\n    Risch.GC.K.polyIntK R w.α = true ∧ Risch.GC.K.polyIntK R (lget w.ys 0) = true",
     " ∧\n    Risch.GC.K.polyIntK R w.α = true",
     "a different body"),
    ("precPK: the strict bound relaxed",
     "wd.2 < (wd.1.ys.length : ℤ)",
     "wd.2 ≤ (wd.1.ys.length : ℤ)",
     "a different body"),
    ("clearExpK: the e - 1 offset dropped",
     "(((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0\nexample : @c_clearExpK",
     "(((wd.1.e : ℤ) - wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0\nexample : @c_clearExpK",
     "a different body"),
    ("DOverK: index 0 allowed (degenerate witness)",
     "  1 ≤ e ∧ ∀ (a : FF (inp.C.baseChange K)) (j : ℤ), a ≠ 0 →",
     "  ∀ (a : FF (inp.C.baseChange K)) (j : ℤ), a ≠ 0 →",
     "a different body"),
    ("primeOfRB: the search may return B itself",
     "((List.range fuel).map fun i => B + 1 + i).find? ok",
     "((List.range fuel).map fun i => B + i).find? ok",
     "a different body"),
    ("embRK: y sent to x",
     "    R.y (by\n",
     "    R.x (by\n",
     "a different body"),
    ("boundNF: P's modulus no longer bounded (z's integrality lost)",
     "  ratBound ((List.range P.d).map (fun k => P.lowerCoeffNat k) ++\n",
     "  ratBound ([] ++\n",
     "a different body"),
    ("SepRedK: separability dropped",
     "  (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (piProdK s))).Separable ∧\n",
     "",
     "a different body"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem torsion_of_elementary (F", "theorem  torsion_of_elementary (F")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr58BB3Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr58bb3_statements-", dir=SCRATCH))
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
        print("Adr58BB3Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr58BB3Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
