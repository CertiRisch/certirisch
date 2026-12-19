"""Negative control for Test/Adr28Statements.lean (run: python3 scripts/test_adr28_statements.py).

`Test/Adr28Statements.lean` restates ADR 0028's signed-off statements proved so far (draft v3,
Appendix A) verbatim, each proved by the repository lemma of the same name, with `type_of%` `rfl`
and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b):
each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. For sign-off with ADR 0028's stage X1 (trust base), on the pattern of
`scripts/test_adr24_statements.py` (identical driver; only the file and the perturbations differ).
Each later stage that adds statements to the check adds perturbations here.

The perturbations include weaker statements (a conclusion term dropped), different false ones (a
changed constant, a changed citation, a different monomial), stronger ones (a hypothesis dropped:
the source equation, (F3), `b ≠ 0`), and a changed binder kind (caught by `#same_binders` only). Docstrings are not compared. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr28_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept for inspection when it fails.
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
SRC = ROOT / "Test" / "Adr28Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("X-S2 with w replaced by 0",
     "    chain (alphaOf P) (betaOf P) P.n P.F = .integral v c₀ w :=",
     "    chain (alphaOf P) (betaOf P) P.n P.F = .integral v c₀ 0 :=",
     "a different, false statement (the certificate lost)"),
    ("X-S2′ with the citation shifted",
     "    chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m :=",
     "    chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j (m + 1) :=",
     "a different, false statement (the citation is not the run's)"),
    ("X-S3 without w",
     "    Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F :=",
     "    Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) = F :=",
     "a different, false statement (the identity without w)"),
    ("rho_ident with c₀ + 1",
     "    (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) =\n      ρ (Dη",
     "    (ρ v)′ + ((c₀ : L) + 1) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) =\n      ρ (Dη",
     "a different, false statement"),
    ("X-S9 concluding = 0",
     "\n      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F :=",
     "\n      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = 0 :=",
     "a different, false statement"),
    ("X-S10 without the source equation hF'",
     "    (hF' : e.eval S X = ρ' P.F) :\n",
     "    :\n",
     "a stronger, false statement (H-1: any realization)"),
    ("G1 without N3 (no cancellation)",
     "    (hnc : ∀ p : K[X], p.Monic → Irreducible p → p ∣ S → NoCancelAt η p)\n    {f : MonomialExt K η} (hf : IsLaurent f) :",
     "    {f : MonomialExt K η} (hf : IsLaurent f) :",
     "a stronger, false statement (v may have poles at θ = 0's specials)"),
    ("G1 without logs of t",
     "        (∀ i, u i ≠ 0 ∧ ∃ N : ℕ, u i ∣ (X * S) ^ N) ∧",
     "        (∀ i, u i ≠ 0 ∧ ∃ N : ℕ, u i ∣ S ^ N) ∧",
     "a different, false statement (log t is needed, e.g. c₀ ≠ 0)"),
    ("G1 with v not required Laurent",
     "      ∃ v : MonomialExt K η, IsLaurent v ∧ ∃ (m : ℕ) (c : Fin m → C) (u : Fin m → K[X]),",
     "      ∃ v : MonomialExt K η, ∃ (m : ℕ) (c : Fin m → C) (u : Fin m → K[X]),",
     "a weaker statement than signed off"),
    ("B4 without hα",
     "    (hirr : Irreducible (1 - Polynomial.C b * X ^ n))\n    (hα : HasElementaryIntegralAnyConstants K α)\n",
     "    (hirr : Irreducible (1 - Polynomial.C b * X ^ n))\n",
     "a stronger, false statement (review M-1's counterexamples (a) and (b))"),
    ("B4 without w's integrability",
     "        HasElementaryIntegralAnyConstants K w ∧\n",
     "",
     "a weaker statement than signed off"),
    ("X-S5 without β ≠ 0",
     "    2 ≤ P.n ∧ betaOf P ≠ 0 ∧ P.b ≠ 0 ∧\n",
     "    2 ≤ P.n ∧ P.b ≠ 0 ∧\n",
     "a weaker statement than signed off"),
    ("X-S5 with n ≥ 3",
     "    2 ≤ P.n ∧ betaOf P ≠ 0 ∧ P.b ≠ 0 ∧\n",
     "    3 ≤ P.n ∧ betaOf P ≠ 0 ∧ P.b ≠ 0 ∧\n",
     "a different, false statement (n = 2 occurs)"),
    ("X-S1 without injectivity",
     "    ∃ ρ : Lvl 1 →+* L, Function.Injective ρ ∧ ρ (Lvl.x 1) = X ∧\n",
     "    ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧\n",
     "a weaker statement than signed off"),
    ("X-S1 without the source value",
     "      P.rad.eval S X = ρ (Lvl.up P.a) * S.E ((P.q : L) * X) + ρ (Lvl.up P.b) ∧\n      e.eval S X = ρ P.F :=",
     "      P.rad.eval S X = ρ (Lvl.up P.a) * S.E ((P.q : L) * X) + ρ (Lvl.up P.b) :=",
     "a weaker statement than signed off (review H-1's source equation)"),
    ("X-S1 with ρ(t)ⁿ for ρ(t)⁻ⁿ",
     "      (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧\n",
     "      (ρ (Lvl.t 0)) ^ P.n = P.rad.eval S X ∧\n",
     "a different, false statement (t = y⁻¹)"),
    ("X-S1 without e defined",
     "(hX : X′ = 1) (hdef : e.Defined S X) :\n    ∃ ρ : Lvl 1 →+* L,",
     "(hX : X′ = 1) :\n    ∃ ρ : Lvl 1 →+* L,",
     "a stronger, false statement (exp outside S.A)"),
    ("X-S1 with v3's hconst added back (amendment A1)",
     "    (S : ExpLog L) (X : L) (hX : X′ = 1) (hdef : e.Defined S X) :\n    ∃ ρ : Lvl 1 →+* L,",
     "    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)\n"
     "    (hdef : e.Defined S X) :\n    ∃ ρ : Lvl 1 →+* L,",
     "a weaker statement than the amended one (A1 dropped the unused hconst)"),
    ("X-S8 without the front end's acceptance",
     "(hP : toG0X e = some P) :\n    ∀ msg, runG0X e ≠ .refused msg :=",
     ":\n    ∀ msg, runG0X e ≠ .refused msg :=",
     "a stronger, false statement (runG0X refuses inputs outside G0X)"),
    ("X-S8 excluding notElementary instead",
     "    ∀ msg, runG0X e ≠ .refused msg :=",
     "    ∀ j m, runG0X e ≠ .notElementary P hP j m :=",
     "a different, false statement (notElementary occurs on the corpus)"),
    ("X-S4 without the front end's computation",
     "theorem chain_notElementary (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) {j : ℕ} {m : ℤ}",
     "theorem chain_notElementary (e : Expr) (P : G0XProblem) {j : ℕ} {m : ℤ}",
     "a stronger, false statement ((F3) and β ≠ 0 fail for arbitrary problems)"),
    ("X-S4 without the Laurent restriction on v",
     "    ¬ ∃ v : Lvl 1, IsLaurentB v = true ∧ ∃ (c₀ : ℚ) (w : Lvl 0),",
     "    ¬ ∃ v : Lvl 1, ∃ (c₀ : ℚ) (w : Lvl 0),",
     "a stronger statement than signed off (non-Laurent v: the ADR's first input type)"),
    ("X-S6 without the guard",
     "    (hg : notPowerGuard b n = true) (φ : Lvl 0 →+* RatFunc C)",
     "    (φ : Lvl 0 →+* RatFunc C)",
     "a stronger, false statement (b = 1: 1 − tⁿ factors)"),
    ("X-S6 with n ≥ 1",
     "theorem notPowerGuard_irreducible (b : Lvl 0) (n : ℕ) (hn : 2 ≤ n)",
     "theorem notPowerGuard_irreducible (b : Lvl 0) (n : ℕ) (hn : 1 ≤ n)",
     "a different statement than signed off (the binder's type changes)"),
    # ADR 0028 amendment F (draft): rows in the established pattern
    ("X-S9 with hconst added back (amendment F draft v1; review M-1)",
     "theorem integral_holds_reads {e : Expr}\n",
     "theorem integral_holds_reads (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {e : Expr}\n",
     "a weaker statement than signed off (X-S9 holds without hconst: certVal reads C only at constants)"),
    ("X-S10 with the pre-amendment conclusion",
     "    e.eval S X = G0XFull.val C ρ' ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩ :=",
     "    e.eval S X = (ρ' v)′ + (c₀ : L) * Differential.logDeriv (ρ' (Lvl.t 0)) + ρ' (Lvl.up w) :=",
     "a different statement than signed off (the remainder left as an integrand)"),
    ("X-S7 with the pre-amendment meaning",
     "    (hdef : e.Defined S X) : (runG0X e).Holds C S X :=",
     "    (hdef : e.Defined S X) : (runG0X e).HoldsPre S X :=",
     "a different statement than signed off (X9 before amendment F)"),
    ("X-S7 without hgen",
     "    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)\n    (hdef : e.Defined S X) : (runG0X e).Holds C S X :=",
     "    (hdef : e.Defined S X) : (runG0X e).Holds C S X :=",
     "a stronger, false statement (L may contain an antiderivative of e outside its generators)"),
    ("X-S7 without the source's constants hC",
     "    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)\n    (hgen",
     "    (S : ExpLog L) (X : L) (hX : X′ = 1)\n    (hgen",
     "a stronger statement than signed off (new constants in L)"),
    ("B2 without (F3)",
     "    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n) :\n    SpecialSupport (bernoulliEta α β n) (1 - C b * X ^ n) :=",
     "    (hb : b′ = -(n : K) * α * b - n * β) :\n    SpecialSupport (bernoulliEta α β n) (1 - C b * X ^ n) :=",
     "a stronger, false statement (other specials exist without (F3))"),
    ("B2′ with a different monomial",
     "    SpecialSupport (bernoulliEta α β n) 1 :=",
     "    SpecialSupport (bernoulliEta α β (n + 1)) 1 :=",
     "a different statement"),
    ("B3 without b ≠ 0",
     "theorem bernoulli_noCancel {α β b : K} {n : ℕ} (hn : 0 < n) (hb0 : b ≠ 0)\n",
     "theorem bernoulli_noCancel {α β b : K} {n : ℕ} (hn : 0 < n)\n",
     "a stronger, false statement (1 − b·tⁿ need not be squarefree)"),
    ("B5 without ConstantsAlgClosed K",
     "    (hK : ConstantsAlgClosed K)\n    (hconst : ∀ c : C, (algebraMap C K c)′ = 0) {a b : K} (c d : C)",
     "    (hconst : ∀ c : C, (algebraMap C K c)′ = 0) {a b : K} (c d : C)",
     "a different (stronger) statement than signed off (re-review L-1′)"),
    ("B5 with the combination's second term dropped",
     "    HasElementaryIntegralAnyConstants K (algebraMap C K c * a + algebraMap C K d * b) :=",
     "    HasElementaryIntegralAnyConstants K (algebraMap C K c * a + algebraMap C K d * a) :=",
     "a different statement"),
    ("X-S2 with v explicit",
     "{h : toG0X e = some P} {v : Lvl 1}\n    {c₀ : ℚ} {w : Lvl 0} (hr : runG0X e = .integral P h v c₀ w)",
     "{h : toG0X e = some P} (v : Lvl 1)\n    {c₀ : ℚ} {w : Lvl 0} (hr : runG0X e = .integral P h v c₀ w)",
     "a changed binder kind (#same_binders)"),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', "theorem chain_integral {α", "theorem  chain_integral {α")]



def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr28Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr28_statements-", dir=SCRATCH))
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
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        rc, out = compile_copy(work, name, perturb(src, old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr28Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr28Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
