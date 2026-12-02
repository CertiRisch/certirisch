"""Negative control for Test/Adr58BB4Statements.lean (run: python3 scripts/test_adr58bb4_statements.py).

`Test/Adr58BB4Statements.lean` pins stage B4's signed texts of ADR 0058 part B v3's Appendix A (signed off
2026-11-30), with M2-S17 as amended in §11i and §11i's addition (hm, hN; both signed off 2026-12-01) and §11j's
texts (signed off 2026-12-01): the
theorems by `type_of%` `rfl` and `#same_binders`, `integrateM2`'s signed body by `rfl`, and the three whose
body comes for sign-off with the stage (`logBlocks`, `remBlocks`, `resBranch2`) by their headers. This script
shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile, and
the unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr58bb3_statements.py`. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr58bb4_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr58BB4Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("M2-S17 without §11i's addition (hm, hN): false at a zero mᵢ (Test/Adr58BB4S17Counter.lean)",
     ["(us : List (List AElt)) (hm : ∀ i, ms.getD i 1 ≠ 0) (hN : ∀ i, Ns.getD i 1 ≠ 0) (hu :",
      "ms Ns gs us hm hN hu R p"],
     ["(us : List (List AElt)) (hu :",
      "ms Ns gs us (fun i => by sorry) (fun i => by sorry) hu R p"],
     "the unamended text (type_of% and binders differ)"),
    ("M2-S17 without §11i's scale (v3's hu)",
     "∀ p : DPlace Ck L, ((gs.getD i []).getD k 1 : ℚ) * ((p.φ",
     "∀ p : DPlace Ck L, (1 : ℚ) * ((p.φ",
     "a different hypothesis"),
    ("M2-S17 with hm read at the default 0",
     "(hm : ∀ i, ms.getD i 1 ≠ 0)",
     "(hm : ∀ i, ms.getD i 0 ≠ 0)",
     "a different hypothesis"),
    ("logBlocks' header without the scales (v3's)",
     ["(ms Ns : List ℕ) (gs : List (List ℕ)) (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=\n"
      "  Risch.AlgC.M2.logBlocks inp cs ms Ns gs us",],
     ["(ms Ns : List ℕ) (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=\n"
      "  Risch.AlgC.M2.logBlocks inp cs ms Ns [] us"],
     "a different header"),
    ("M2-S18 without hb (u(ρ) = 0 allowed)",
     ["(R : AlgReal J Ck L) (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) :",
      "gVal_remBlocks hS hd hlen bs R hb"],
     ["(R : AlgReal J Ck L) :",
      "gVal_remBlocks hS hd hlen bs R (by sorry)"],
     "a stronger statement"),
    ("M2-S18 without the rational part's subtraction",
     "R.gVal - (bs.map (blockVal R)).sum - (g0Val R - (R.eval 0 (ratV2 J))′) :=",
     "R.gVal - (bs.map (blockVal R)).sum :=",
     "a different conclusion"),
    ("M2-S13 on S2 instead of S1 (false: iB, part A refuses it)",
     "theorem integrateM2_eq (inp : AlgInput) (h : S1 inp) :",
     "theorem integrateM2_eq (inp : AlgInput) (h : S2 inp) :",
     "a different hypothesis"),
    ("integrateM2 with part A's resRational refusal",
     "    else if isMonoZ (resPoly (upper (red inp))) then solveRest2 inp (red inp) []",
     "    else if resRational inp = false then .refused .outOfScope\n"
     "    else if isMonoZ (resPoly (upper (red inp))) then solveRest2 inp (red inp) []",
     "a different body (rfl fails)"),
    ("integrateM2 with milestone 1's solveRest",
     "    else if isMonoZ (resPoly (upper (red inp))) then solveRest2 inp (red inp) []",
     "    else if isMonoZ (resPoly (upper (red inp))) then toR2 (solveRest inp (red inp) [])",
     "a different body (rfl fails)"),
    ("remBlocks' header returning an input",
     "(blocks : List (PQ × List (PQ × AElt))) : BElt :=",
     "(blocks : List (PQ × List (PQ × AElt))) : AlgInput :=",
     "a different header"),
    ("resBranch2's header without superM1",
     ["def c_resBranch2 (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult2 inp :=\n"
      "  Risch.AlgC.M2.resBranch2 inp J h"],
     ["def c_resBranch2 (inp : AlgInput) (J : AlgInput) : AlgResult2 inp :=\n"
      "  Risch.AlgC.M2.resBranch2 inp J (by sorry)"],
     "a different header"),
    # §11j (signed off 2026-12-01)
    ("§11j: M2-S23 with the old hypothesis boundNF < R.p (the unamended text)",
     ["(hck : checkNF R s f = true) : HintK R s ∧ SepRedK R σ s f :=",
      "s hs R σ hR hp5 hck"],
     ["(hp : boundNF P s f < R.p) : HintK R s ∧ SepRedK R σ s f :=",
      "s hs R σ hR hp5 (by sorry)"],
     "a different hypothesis"),
    ("§11j: checkNF reading any instead of all",
     "  (polysNF s f).all (polyIntK R)",
     "  (polysNF s f).any (polyIntK R)",
     "a different body (rfl fails)"),
    ("§11j: the prime test without checkNF",
     "  primeOKRB P n f gw x₀ y₀ p && checkNF (nfAt P p) s fK",
     "  primeOKRB P n f gw x₀ y₀ p",
     "a different body (rfl fails)"),
    ("§11j: primeRBS starting from 1 (base point)",
     "    primeRunRB (primeOKRBS P s fK C.n f (gwOf f) x₀ y₀) 0 (by",
     "    primeRunRB (primeOKRBS P s fK C.n f (gwOf f) x₀ y₀) 1 (by",
     "a different body (rfl fails)"),
    ("§11j: M2-S23a without the degree-1 test (hdeg)",
     ["(p : ℕ) (hdeg : isDegOnePrime P 1 p = true) (hp : boundNF P s f < p) : checkNF (nfAt P p) s f = true :=",
      "_root_.Risch.AlgC.M2.checkNF_of_boundNF P s f p hdeg hp"],
     ["(p : ℕ) (hp : boundNF P s f < p) : checkNF (nfAt P p) s f = true :=",
      "_root_.Risch.AlgC.M2.checkNF_of_boundNF P s f p (by sorry) hp"],
     "a stronger statement"),
    ("§11j: M2-S22e without checkNF in its conclusion",
     "    checkNF (nfAt P p) s fK = true ∧\n",
     "",
     "a different conclusion"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem integrateM2_eq (inp", "theorem  integrateM2_eq (inp")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr58BB4Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr58bb4_statements-", dir=SCRATCH))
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
        print("Adr58BB4Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr58BB4Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
