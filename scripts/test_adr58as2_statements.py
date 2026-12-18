"""Negative control for Test/Adr58AS2Statements.lean (run: python3 scripts/test_adr58as2_statements.py).

`Test/Adr58AS2Statements.lean` pins the ADR 0057 Appendix D texts ADR 0058 part A's S2 ports (K0-H5, H6, H8,
H9, H9′, H13, H14, H15 as amended, F-D2 `degWK`'s body). Each statement copy is proved by the repository
lemma, with `type_of%` `rfl` and `#same_binders` comparisons; the body pin is `rfl`. This script shows the
check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile, and the
unmodified copy (and a whitespace-only change) must pass. The first perturbation is the unamended K0-H15
(amendment H15; refuted by Test/Adr58AS2H15Counter.lean). On the pattern of
`scripts/test_adr58as1_statements.py`. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr58as2_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails.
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
SRC = ROOT / "Test" / "Adr58AS2Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("K0-H15 unamended (main's hpn dropped; false: Test/Adr58AS2H15Counter.lean)",
     ["(hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (hpn : ‖((C.n : ℕ) : PadicAlgCl p)‖ = 1) (xA yA : K) (hx : ‖σ₀ xA‖ ≤ 1)",
      "_root_.Risch.G5.K.exists_resMap_piK σ₀ C hf gw hgw hfi hpn xA yA"],
     ["(hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (xA yA : K) (hx : ‖σ₀ xA‖ ≤ 1)",
      "_root_.Risch.G5.K.exists_resMap_piK σ₀ C hf gw hgw hfi (by sorry) xA yA"],
     "a stronger, false statement (type_of% differs)"),
    ("K0-H15 without the K-linearity conjunct",
     "      φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = AdjoinRoot.root (CPolynomial.toPoly π) ∧\n"
     "      ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Kμ π) a :=\n"
     "  _root_.Risch.G5.K.exists_resMap_piK",
     "      φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = AdjoinRoot.root (CPolynomial.toPoly π) :=\n"
     "  _root_.Risch.G5.K.exists_resMap_piK",
     "a weaker statement (type_of% differs)"),
    ("K0-H5 without the agreement on y",
     ["    (h₂ : g₁ (yOC C) = g₂ (yOC C)) : g₁ = g₂ :=", "_root_.Risch.G5.K.ringHom_ext_OCK C f hf gw hgw h₁ h₂"],
     ["    : g₁ = g₂ :=", "_root_.Risch.G5.K.ringHom_ext_OCK C f hf gw hgw h₁ (by sorry)"],
     "a stronger, false statement"),
    ("K0-H6 without the K-linearity of φ (hK)",
     ["    (hK : ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Risch.GC.K.Kμ μ) a)\n",
      " φ hφs hK "],
     ["", " φ hφs (by sorry) "],
     "a stronger statement (unamended, class A)"),
    ("K0-H13 without the K-linearity conjunct",
     "      ∃ φ : OC C →+* Kμ μ, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧\n"
     "        ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Kμ μ) a :=",
     "      ∃ φ : OC C →+* Kμ μ, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal :=",
     "a weaker statement (type_of% differs)"),
    ("K0-H14 as a ring equivalence (not a K-algebra one)",
     "      Nonempty (Kμ μ ≃ₐ[K] κ) :=\n  _root_.Risch.G5.K.exists_kmu_equivK κ",
     "      Nonempty (Kμ μ ≃+* κ) :=\n  ⟨_, _, _, ⟨(Classical.choice (_root_.Risch.G5.K.exists_kmu_equivK (K := K) κ).choose_spec.2.2).toRingEquiv⟩⟩",
     "a weaker statement (type_of% differs)"),
    ("K0-H8 with σ implicit",
     "theorem hom_eq_evKK {T : Type*} [Field T] (σ : K →+* T) (C : Curve K)",
     "theorem hom_eq_evKK {T : Type*} [Field T] {σ : K →+* T} (C : Curve K)",
     "a binder kind (type_of% differs or #same_binders)"),
    ("K0-H9 without hon",
     "    (hon : ψ (yOC C) ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ) :",
     "    :",
     "a stronger, false statement"),
    ("K0-H9′ without the closeness of y",
     "‖ξ - algebraMap ℚ_[p] _ (σ₀ xA)‖ < 1 ∧ ‖ψ (yOC C) - algebraMap ℚ_[p] _ (σ₀ yA)‖ < 1 ∧",
     "‖ξ - algebraMap ℚ_[p] _ (σ₀ xA)‖ < 1 ∧",
     "a weaker statement (type_of% differs)"),
    ("degWK without the places at infinity",
     "    degWK s Dm = degEK s Dm + ((s.inf.places.zip Dm.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := rfl",
     "    degWK s Dm = degEK s Dm := rfl",
     "a different body"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem ringHom_ext_OCK (C", "theorem  ringHom_ext_OCK (C")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr58AS2Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr58as2_statements-", dir=SCRATCH))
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
        print("Adr58AS2Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr58AS2Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
