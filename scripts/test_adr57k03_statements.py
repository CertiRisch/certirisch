"""Negative control for Test/Adr57K03Statements.lean (run: python3 scripts/test_adr57k03_statements.py).

`Test/Adr57K03Statements.lean` pins Appendix D's texts (ADR 0057 amendment D, K0-3) that the build
ported in steps 1–4: the service's structures (constructor types) and bodies, K0-G2, G4, G7, G9,
K0-H4 `lift_eq_of_res_eqK`, K0-H7 `lift_ev2K`, K0-H11/H12/H16/H17, and the bodies of `InRK`,
`evKσ`, `OverPlσ`, `ptsKσ`, `liftDivK`. Each statement copy is proved by the repository lemma, with
`type_of%` `rfl` and `#same_binders` comparisons; each body pin is `rfl` or `Iff.rfl`. This script
shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to
compile, and the unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr57_statements.py`. Copies are compiled from the repo root in a fresh per-run
directory ~/scratch/test_adr57k03_statements-XXXXXXXX/ (rule 8), removed when the run passes and
kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr57K03Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

HK = ("    (hK : ∀ a : K, σ (algebraMap K (Risch.GC.K.Kμ w.μ) a) = "
      "σ' (algebraMap K (Risch.GC.K.Kμ w.μ) a))\n")

# (name, old, new, why it must fail)
PERTURB = [
    # build4/pin4neg.lean's three
    ("K0-H17 over ⊥ (integral over the prime field's bottom, not σp(K))",
     "    IsIntegral σp.fieldRange ξ ∧ IsIntegral σp.fieldRange η := by",
     "    IsIntegral (⊥ : Subfield T) ξ ∧ IsIntegral σp.fieldRange η := by",
     "a stronger statement (type_of% differs; the repository lemma does not prove it)"),
    ("K0-H12 with ξ and η swapped on the right",
     "      Risch.G5.K.OverPlσ σp C f v (some (ξ, η)) := by",
     "      Risch.G5.K.OverPlσ σp C f v (some (η, ξ)) := by",
     "a different statement"),
    ("liftDivK's body with 2 * m",
     "Risch.G5.K.liftDivK σp C f D = D.sum fun v m => m • Risch.G5.K.ptsKσ σp C f v := rfl",
     "Risch.G5.K.liftDivK σp C f D = D.sum fun v m => (2 * m) • Risch.G5.K.ptsKσ σp C f v := rfl",
     "a different body"),
    # pin1neg.lean's two
    ("K0-G7 with q ≤ p (the found prime's own step none)",
     "        checkK5K S D inp c = true ∧ ∀ q < p, stepG5K S D prod inp q = none) ∧",
     "        checkK5K S D inp c = true ∧ ∀ q ≤ p, stepG5K S D prod inp q = none) ∧",
     "a false statement"),
    ("K0-G9 with yA ≠ 1 for yA ≠ 0",
     "(hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)\n    (gw : GoodWK K)",
     "(hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 1)\n    (gw : GoodWK K)",
     "a different statement"),
    # class A: the K-agreement hypothesis is the amendment
    ("K0-H4 without its K-agreement hypothesis hK (the unamended text: false over Q(i))",
     [HK, "  exact _root_.Risch.G5.K.lift_eq_of_res_eqK hε f hf gw hgw hmax pc hys σ σ' hK hα hy"],
     ["", "  exact _root_.Risch.G5.K.lift_eq_of_res_eqK hε f hf gw hgw hmax pc hys σ σ' (by sorry) hα hy"],
     "a stronger statement (type_of% differs)"),
    ("K0-H11 without hτ (τ not over σp)",
     ["    (hτ : τ.comp (algebraMap K A) = σp) {n : ℕ} (b : Fin n → Polynomial K) (x y : A) :",
      "  exact _root_.Risch.G5.K.evK_algHomK σp τ hτ b x y"],
     ["    {n : ℕ} (b : Fin n → Polynomial K) (x y : A) :",
      "  exact _root_.Risch.G5.K.evK_algHomK σp τ (by sorry) b x y"],
     "a stronger statement (type_of% differs)"),
    # binder kinds: only #same_binders catches them
    ("K0-G4 with c implicit",
     "theorem checkTor5_soundK (c : TCert5K K W) (h : checkTor5K S inp c = true) :",
     "theorem checkTor5_soundK {c : TCert5K K W} (h : checkTor5K S inp c = true) :",
     "a binder kind (only #same_binders catches it)"),
    ("K0-H4 with C explicit",
     "theorem lift_eq_of_res_eqK {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}",
     "theorem lift_eq_of_res_eqK (C : Curve K) [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}",
     "a binder kind (only #same_binders catches it)"),
    # step 5: K0-G1, G3, G5, G6, E2
    ("K0-E2 without hK (K algebraic over Q)",
     ["theorem exists_reducedK (hK : Algebra.IsAlgebraic ℚ K) (C : Curve K) [Fact (Irreducible C.toPolyK)]",
      "  exact _root_.Risch.G5.K.exists_reducedK hK C f hf s t hgw hgcd A Dv"],
     ["theorem exists_reducedK (C : Curve K) [Fact (Irreducible C.toPolyK)]",
      "  exact _root_.Risch.G5.K.exists_reducedK (by sorry) C f hf s t hgw hgcd A Dv"],
     "a stronger statement (type_of% differs)"),
    ("K0-G1 without its negation",
     "    ¬ ∃ (Y : Risch.GC.K.Divisor inp.C) (a : FF inp.C),",
     "    ∃ (Y : Risch.GC.K.Divisor inp.C) (a : FF inp.C),",
     "a different (false) statement"),
    ("K0-G1 with 0 ≤ N (N = 0 makes the zero divisor principal)",
     "theorem kprime5K (c : KCert5K K W) (h : discRank5K S D inp c = true) (N : ℕ) (hN : 1 ≤ N) :",
     "theorem kprime5K (c : KCert5K K W) (h : discRank5K S D inp c = true) (N : ℕ) (hN : 0 ≤ N) :",
     "a false statement"),
    ("K0-G3 from the disc and rank checks only (discRank5K for checkK5K)",
     "theorem checkK5_soundK (c : KCert5K K W) (h : checkK5K S D inp c = true) :",
     "theorem checkK5_soundK (c : KCert5K K W) (h : discRank5K S D inp c = true) :",
     "a different statement (type_of% differs)"),
    ("K0-G5 with ∨ for ∧",
     "    ¬ (checkK5K S D inp c = true ∧ checkTor5K S inp t = true) := by",
     "    ¬ (checkK5K S D inp c = true ∨ checkTor5K S inp t = true) := by",
     "a different (false) statement"),
    ("K0-G6 with prod implicit",
     "theorem rischG5_soundK (prod : Prod5K K W) (b : Risch.G5.Bounds5) :",
     "theorem rischG5_soundK {prod : Prod5K K W} (b : Risch.G5.Bounds5) :",
     "a binder kind (only #same_binders catches it)"),
    # D.1
    ("Realizes with its residue field dropped (only isInt_iff)",
     "      (∀ a (h : ‖σ a‖ ≤ 1), PadicInt.toZMod (⟨σ a, h⟩ : ℤ_[R.p]) = R.res a) →\n      R.Realizes σ := rfl",
     "      R.Realizes σ := rfl",
     "a different constructor type"),
    ("DegOnePrimeSystem without D-R4's least field",
     "      (∀ B n p, B < p → p < (find B n).p → (find p n).p = (find B n).p) →\n",
     "",
     "a different constructor type"),
    ("degOnePrimeQ's isInt reading the numerator",
     "fun a => a.den % Risch.GC.K.findPrime B n != 0,",
     "fun a => a.num.natAbs % Risch.GC.K.findPrime B n != 0,",
     "a different body"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem liftDiv_algK {T", "theorem  liftDiv_algK {T")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr57K03Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr57k03_statements-", dir=SCRATCH))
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
        print("Adr57K03Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr57K03Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
