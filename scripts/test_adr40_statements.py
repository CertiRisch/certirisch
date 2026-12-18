"""Negative control for Test/Adr40Statements.lean, and the RouteNorm03 link check (run: python3 scripts/test_adr40_statements.py).

`Test/Adr40Statements.lean` restates ADR 0040's signed-off statements (A3-T1, A3-T1′, A3-T2, A3-D,
A3-T2r, A3-B, A3-H, NV-T, R4 for entry 205, and `Ec_injOn`, `neg_not_mem_Pc`, `mk_eq_of_real`),
with body pins of D-C1 to D-C4 and NV-T's `eEll`, `ellF`, verbatim, each proved by the repository
lemma of the same name, with `type_of%` `rfl` and `#same_binders` comparisons. This script shows the
check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile, and the
unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr37_statements.py`. Copies are compiled from the repo root in a fresh per-run
directory ~/scratch/test_adr40_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
for inspection when it fails.

**The link check (ADR 0040 re-review L-3).** `Test/Adr40.lean` proves `eEll = eK205` by `rfl`
against a verbatim copy of `Test/RouteNorm03.lean`'s helpers and its entry-205 `eK` (test modules
cannot import each other). `link_check` asserts that each copied line is a full line of
`Test/RouteNorm03.lean` (the entry line with `def eK205` read as `def eK`, in the section whose
comment names `:205:`), as `grep -xF` would; so a change to entry 205 there fails this script.
Its negative controls: a perturbed copy line, and a source whose entry 205 changed, must fail it.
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
SRC = ROOT / "Test" / "Adr40Statements.lean"
TESTS = ROOT / "Test" / "Adr40.lean"
RN03 = ROOT / "Test" / "RouteNorm03.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("ImAdm pin: anchored on all of ℝ (v2's D-C1, mutant C10)",
     "    ImAdm r u ↔ AnalyticOnNhd ℝ u (Set.uIcc 0 r) ∧ ∃ β : ℚ, u 0 = β := Iff.rfl",
     "    ImAdm r u ↔ AnalyticOnNhd ℝ u Set.univ ∧ ∃ β : ℚ, u 0 = β := Iff.rfl",
     "a different body (a narrower domain)"),
    ("ImAdm pin: u 0 any real (mutant C3)",
     "    ImAdm r u ↔ AnalyticOnNhd ℝ u (Set.uIcc 0 r) ∧ ∃ β : ℚ, u 0 = β := Iff.rfl",
     "    ImAdm r u ↔ AnalyticOnNhd ℝ u (Set.uIcc 0 r) ∧ ∃ β : ℝ, u 0 = β := Iff.rfl",
     "a different body (iπ in the domain)"),
    ("Cset pin: no condition on the imaginary part (mutant C1)",
     "      (∀ᶠ t : ℝ in 𝓝 r, (f t).im = u t) ∧ a = mk (r : ℂ) f hf.meromorphicAt} := rfl",
     "      True ∧ a = mk (r : ℂ) f hf.meromorphicAt} := rfl",
     "a different body"),
    ("Ec pin: E is exp(2a) (mutant C4)",
     "      mk (r : ℂ) (Complex.exp ∘ h.choose) h.choose_spec.choose.cexp.meromorphicAt\n    else 0 := rfl",
     "      mk (r : ℂ) (Complex.exp ∘ (2 * h.choose)) (analyticAt_const.mul h.choose_spec.choose).cexp.meromorphicAt\n    else 0 := rfl",
     "a different body"),
    ("σC pin: i ↦ −I (mutant D4b)",
     "example : σC ι = Complex.I := by",
     "example : σC ι = -Complex.I := by",
     "a false value at the generator"),
    ("σI pin: i ↦ −I (mutant C9)",
     "example (r : ℝ) : σI r ι = algebraMap ℂ (M (r : ℂ)) Complex.I := by",
     "example (r : ℝ) : σI r ι = algebraMap ℂ (M (r : ℂ)) (-Complex.I) := by",
     "a false value at the generator"),
    ("cval pin: log read as 0 (mutant D4a)",
     "example (a : ExprK QI) : cval (.log a) = fun z => Complex.log (cval a z) := rfl",
     "example (a : ExprK QI) : cval (.log a) = fun z => 0 := rfl",
     "a different body"),
    ("eEll pin: exponent +1/2",
     "example : eEll = .exp (.mul (.cst ((-1/2 : ℚ) : QI))",
     "example : eEll = .exp (.mul (.cst ((1/2 : ℚ) : QI))",
     "a different integrand"),
    ("A3-D without positivity at r (mutant D4c)",
     "      (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re)\n    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a r ≠ 0) :\n    e.Defined",
     "      (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0))\n    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a r ≠ 0) :\n    e.Defined",
     "a stronger, false statement (entry 192)"),
    ("A3-D with r implicit",
     "theorem toTrig_defined (e : ExprK QI) (hp : toTrig e ≠ none) (r : ℝ)",
     "theorem toTrig_defined (e : ExprK QI) (hp : toTrig e ≠ none) {r : ℝ}",
     "a binder kind (only #same_binders catches it)"),
    ("A3-T2 over the whole germ field (mutant T1's shape)",
     "    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog (M z₀)) (hdef : e.Defined σ S (X z₀)) :\n    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧",
     "    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog (M z₀)) (hdef : e.Defined σ S (X z₀)) :\n    ¬ ∃ g : M z₀, ElemOver z₀ ⊤ g ∧",
     "a stronger, false statement (every germ has a primitive)"),
    ("A3-H without the real conditions",
     "    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :\n    (∃ F : ℂ → ℂ,",
     "    :\n    (∃ F : ℂ → ℂ,",
     "a stronger, false statement"),
    ("A3-B with F = the real reading everywhere, not near r",
     "      ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ) :=\n  _root_.Risch.Analytic.cbridge",
     "      ∀ t : ℝ, F t = (realValAt t e : ℂ) :=\n  _root_.Risch.Analytic.cbridge",
     "a stronger statement than proved"),
    ("NV-T without hv",
     "theorem ell_germ_not_elementary (pr : Producers) (pr2 : Producers2)\n    (hv : (routeTrig3 pr pr2 eEll).verdict = some false) (r : ℝ) :",
     "theorem ell_germ_not_elementary (pr : Producers) (pr2 : Producers2)\n    (r : ℝ) :",
     "a stronger statement than the library proves (decision L3)"),
    ("H-1 exclusion asking only F r ≠ 0 (mutant H1)",
     "    (hre : ∀ᶠ t : ℝ in 𝓝 r, (F t).im = 0) (hneg : (F r).re < 0) :",
     "    (hre : ∀ᶠ t : ℝ in 𝓝 r, (F t).im = 0) (hneg : (F r).re ≠ 0) :",
     "a stronger, false statement (a positive germ has a logarithm)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem cbridge (r', 'theorem  cbridge (r')]

LINK_PREFIXES = ("abbrev EK ", "def xK ", "def iK ", "def qK ", "def eK205 ")


def link_check(tests_text, rn03_text):
    """The copied lines of Test/Adr40.lean are full lines of RouteNorm03 (grep -xF), the entry in
    the section of `:205:`. Returns a list of failures (empty: passed)."""
    fails = []
    copied = [l for l in tests_text.split("\n") if l.startswith(LINK_PREFIXES)]
    if len(copied) != len(LINK_PREFIXES):
        fails.append(f"link: expected {len(LINK_PREFIXES)} copied lines, found {len(copied)}")
    src = rn03_text.split("\n")
    for line in copied:
        want = line.replace("def eK205 ", "def eK ", 1)
        idx = [i for i, l in enumerate(src) if l == want]
        if not idx:
            fails.append(f"link: not a line of Test/RouteNorm03.lean: {want[:80]}")
            continue
        if line.startswith("def eK205 "):
            ok = False
            for i in idx:
                j = i - 1
                while j >= 0 and not src[j].strip():
                    j -= 1
                if j >= 0 and ":205:" in src[j]:
                    ok = True
            if not ok:
                fails.append("link: the eK line is not in RouteNorm03's entry-205 section")
    if "theorem eEll_eq_eK205 : eEll = eK205 := rfl" not in tests_text:
        fails.append("link: Test/Adr40.lean lacks eEll_eq_eK205")
    return fails


def link_controls(tests_text, rn03_text):
    """Negative controls for link_check (each must fail it) and its honest run."""
    fails = []
    if link_check(tests_text, rn03_text):
        fails.append("link check fails on the repository: " + "; ".join(link_check(tests_text, rn03_text)))
    bad_copy = tests_text.replace("def eK205 : EK := (.exp (.mul (qK (-1/2))", "def eK205 : EK := (.exp (.mul (qK (1/2))", 1)
    if bad_copy == tests_text or not link_check(bad_copy, rn03_text):
        fails.append("link control (perturbed copy) was not rejected")
    ek = [l for l in tests_text.split("\n") if l.startswith("def eK205 ")]
    if ek:
        src_line = ek[0].replace("def eK205 ", "def eK ", 1)
        bad_src = rn03_text.replace(src_line, src_line.replace("(qK (-1/2))", "(qK (-3/2))"), 1)
        if bad_src == rn03_text or not link_check(tests_text, bad_src):
            fails.append("link control (entry 205 changed in RouteNorm03) was not rejected")
    return fails


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr40Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr40_statements-", dir=SCRATCH))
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
    fails += link_controls(TESTS.read_text(encoding="utf-8"), RN03.read_text(encoding="utf-8"))
    if fails:
        print("Adr40Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr40Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; RouteNorm03 link check passed, 2 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
