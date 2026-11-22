"""Negative control for Test/Adr41Statements.lean, and the corpus link check (run: python3 scripts/test_adr41_statements.py).

`Test/Adr41Statements.lean` restates ADR 0041's signed-off statements (D-F2's `ExpDomain.injOn`,
`Lg_E`, `Lg_mk`; A4-K `kbridge`; A4-N0 `negDom_inj`; A4-N1 `eNeg_defined_eval`; A4-N
`negRad_not_elementary`; A4-Nb `negRad_not_elementary_branch`; `expAn_eq_one_iff`,
`exists_domain_iff`, `ofClosure_cond_of_const`), with body pins of D-F1 to D-F3, D-K1 to D-K2 and
A4-N's data, verbatim, each proved by the repository lemma of the same name, with `type_of%` `rfl`
and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b):
each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. On the pattern of `scripts/test_adr40_statements.py`. Copies are compiled from
the repo root in a fresh per-run directory ~/scratch/test_adr41_statements-XXXXXXXX/ (rule 8),
removed when the run passes and kept for inspection when it fails.

**The link check.** `Test/Adr41.lean` proves `eNeg (1/2) = eK192`, `eNeg (3/2) = eK197`,
`eNeg (-1/2) = eK206` and `eNeg (-3/2) = eK211` by `rfl` against verbatim copies of the corpus
helpers and the four entries' `eK` lines (test modules cannot import each other). `link_check`
asserts that each copied helper line is a full line of both `Test/RouteNorm02.lean` and
`Test/RouteNorm03.lean`, and that each entry line (with `def eKNNN` read as `def eK`) is a full
line of its file (197: RouteNorm02; 192, 206, 211: RouteNorm03), in the section whose comment names
`:NNN:`, as `grep -xF` would; so a change to an entry there fails this script. Its negative
controls: a perturbed copy line, an entry changed in its source, and an entry line found only in
another entry's section must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr41Statements.lean"
TESTS = ROOT / "Test" / "Adr41.lean"
RN = {"02": ROOT / "Test" / "RouteNorm02.lean", "03": ROOT / "Test" / "RouteNorm03.lean"}
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("expAn pin: exp(2a) (mutant K1)",
     "      mk z₀ (Complex.exp ∘ h.choose) h.choose_spec.choose.cexp.meromorphicAt\n    else 0 := rfl",
     "      mk z₀ (Complex.exp ∘ (2 * h.choose)) (analyticAt_const.mul h.choose_spec.choose).cexp.meromorphicAt\n    else 0 := rfl",
     "a different body"),
    ("ExpDomain.inj pin: only at constants (review mutant X6)",
     "example (z₀ : ℂ) (D : ExpDomain z₀) : ∀ a ∈ D.A, expAn z₀ a = 1 → a = 0 := D.inj",
     "example (z₀ : ℂ) (D : ExpDomain z₀) : ∀ c : ℂ, algebraMap ℂ (M z₀) c ∈ D.A →\n    expAn z₀ (algebraMap ℂ (M z₀) c) = 1 → c = 0 := D.inj",
     "a different field type"),
    ("toExpLog pin: E is exp(2a)",
     "    D.toExpLog.E = expAn z₀ ∧ D.toExpLog.Lg = D.Lg := ⟨rfl, rfl, rfl, rfl⟩",
     "    D.toExpLog.E = (fun a => expAn z₀ (2 * a)) ∧ D.toExpLog.Lg = D.Lg := ⟨rfl, rfl, rfl, rfl⟩",
     "a different body"),
    ("ofClosure pin: the whole group",
     "    (ExpDomain.ofClosure z₀ S hS h).A = AddSubgroup.closure S := rfl",
     "    (ExpDomain.ofClosure z₀ S hS h).A = ⊤ := rfl",
     "a different body"),
    ("cvalL pin: log read by the principal branch (mutant K4)",
     "example (L : ExprK QI → ℂ → ℂ) (a : ExprK QI) : cvalL L (.log a) = L a := rfl",
     "example (L : ExprK QI → ℂ → ℂ) (a : ExprK QI) :\n    cvalL L (.log a) = fun z => Complex.log (cvalL L a z) := rfl",
     "a different body"),
    ("σZ pin: i ↦ −I (mutant K6)",
     "example (z₀ : ℂ) : σZ z₀ = (algebraMap ℂ (M z₀)).comp σC := rfl",
     "example (z₀ : ℂ) : σZ z₀ ι = algebraMap ℂ (M z₀) (-Complex.I) := by\n  simp [σZ, σC, ι, QF.ω, QuadraticAlgebra.lift_apply_apply]",
     "a false value at the generator"),
    ("ellNeg pin: without iπ (mutant N1)",
     "example (z : ℂ) : ellNeg z = Complex.log (1 + Complex.cos z ^ 2) + Real.pi * Complex.I := rfl",
     "example (z : ℂ) : ellNeg z = Complex.log (1 + Complex.cos z ^ 2) := rfl",
     "a different body"),
    ("negGens pin: ℓ, not ℓ/2 (mutant N2)",
     "    mk (r : ℂ) (fun z => ellNeg z / 2) (halfEll_analytic r).meromorphicAt} := rfl",
     "    mk (r : ℂ) ellNeg (ellNeg_analytic r).meromorphicAt} := rfl",
     "a different body"),
    ("eNeg pin: radicand −1 − cos⁴",
     "        (.inv (.cst ((2 : ℚ) : QI)))) 2))))) := rfl",
     "        (.inv (.cst ((2 : ℚ) : QI)))) 4))))) := rfl",
     "a different integrand"),
    ("negF pin: exponent γ/2",
     "example (γ : ℚ) (z : ℂ) : negF γ z = Complex.exp ((γ : ℂ) * ellNeg z) := rfl",
     "example (γ : ℚ) (z : ℂ) : negF γ z = Complex.exp ((γ : ℂ) / 2 * ellNeg z) := rfl",
     "a different body"),
    ("kbridge without hlogA (review mutant X7; the proof drops the argument too)",
     ["    (hlogA : ∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,\n      mk z₀ (L a) h.meromorphicAt ∈ D.A) :\n    e.Defined (σZ z₀)",
      "  _root_.Risch.Analytic.kbridge z₀ L D e hL hnz hexp hlogA"],
     ["    :\n    e.Defined (σZ z₀)",
      "  _root_.Risch.Analytic.kbridge z₀ L D e hL hnz hexp"],
     "a stronger statement than proved"),
    ("kbridge with the branch only analytic (mutant K5)",
     "      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)",
     "      AnalyticAt ℂ (L a) z₀)",
     "a stronger, false statement (a branch that is not a logarithm)"),
    ("kbridge with z₀ implicit",
     "theorem kbridge (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ)",
     "theorem kbridge {z₀ : ℂ} (L : ExprK QI → ℂ → ℂ)",
     "a binder kind (only #same_binders catches it)"),
    ("negDom_inj with iπ in the domain (mutant N3)",
     "    ∀ a ∈ AddSubgroup.closure (negGens r), expAn (r : ℂ) a = 1 → a = 0",
     "    ∀ a ∈ AddSubgroup.closure (insert (algebraMap ℂ (M (r : ℂ)) (Real.pi * Complex.I)) (negGens r)),\n      expAn (r : ℂ) a = 1 → a = 0",
     "a stronger, false statement (2πi enters)"),
    ("A4-N without hv (the proof drops the argument too)",
     ["    (pr2 : Producers2) (hv : (routeTrig3 pr pr2 (eNeg γ)).verdict = some false) (r : ℝ) :\n    ∃ hF : AnalyticAt ℂ (negF γ) r,",
      "  _root_.Risch.Analytic.negRad_not_elementary γ hγ pr pr2 hv r"],
     ["    (pr2 : Producers2) (r : ℝ) :\n    ∃ hF : AnalyticAt ℂ (negF γ) r,",
      "  _root_.Risch.Analytic.negRad_not_elementary γ hγ pr pr2 r"],
     "a stronger statement than the library proves (decision D4)"),
    ("A4-N1 for any rational γ (mutant N4; the proof drops the argument too)",
     ["theorem eNeg_defined_eval (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (r : ℝ) :",
      "  _root_.Risch.Analytic.eNeg_defined_eval γ hγ r"],
     ["theorem eNeg_defined_eval (γ : ℚ) (r : ℝ) :",
      "  _root_.Risch.Analytic.eNeg_defined_eval γ r"],
     "a stronger statement (γ = 1/3 is not in negDom)"),
    ("A4-Nb with a real shift k",
     "    (pr2 : Producers2) (hv : (routeTrig3 pr pr2 (eNeg γ)).verdict = some false) (r : ℝ) (k : ℤ) :",
     "    (pr2 : Producers2) (hv : (routeTrig3 pr pr2 (eNeg γ)).verdict = some false) (r : ℝ) (k : ℝ) :",
     "a stronger statement (a non-branch)"),
    ("expAn_eq_one_iff with πi for 2πi",
     "    expAn z₀ a = 1 ↔ ∃ n : ℤ, a = algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I))",
     "    expAn z₀ a = 1 ↔ ∃ n : ℤ, a = algebraMap ℂ (M z₀) (n * (Real.pi * Complex.I))",
     "a false statement (exp(iπ) = −1)"),
    ("exists_domain_iff with πi for 2πi",
     "    (∃ D : ExpDomain z₀, S ⊆ D.A) ↔\n      ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈ AddSubgroup.closure S →",
     "    (∃ D : ExpDomain z₀, S ⊆ D.A) ↔\n      ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (Real.pi * Complex.I)) ∈ AddSubgroup.closure S →",
     "a false statement (S = {iπ})"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem kbridge (z₀', 'theorem  kbridge (z₀')]

HELPERS = ("abbrev EK ", "def xK ", "def iK ", "def qK ")
ENTRIES = {"192": "03", "197": "02", "206": "03", "211": "03"}


def link_check(tests_text, rn_texts):
    """The copied lines of Test/Adr41.lean are full lines of the corpus files (grep -xF), each entry
    in the section of its `:NNN:`. Returns a list of failures (empty: passed)."""
    fails = []
    lines = tests_text.split("\n")
    helpers = [l for l in lines if l.startswith(HELPERS)]
    if len(helpers) != len(HELPERS):
        fails.append(f"link: expected {len(HELPERS)} copied helper lines, found {len(helpers)}")
    for line in helpers:
        for k, txt in rn_texts.items():
            if line not in txt.split("\n"):
                fails.append(f"link: helper not a line of RouteNorm{k}: {line[:60]}")
    for n, k in ENTRIES.items():
        copied = [l for l in lines if l.startswith(f"def eK{n} ")]
        if len(copied) != 1:
            fails.append(f"link: expected one copied line for entry {n}, found {len(copied)}")
            continue
        want = copied[0].replace(f"def eK{n} ", "def eK ", 1)
        src = rn_texts[k].split("\n")
        idx = [i for i, l in enumerate(src) if l == want]
        if not idx:
            fails.append(f"link: entry {n} not a line of RouteNorm{k}")
            continue
        ok = False
        for i in idx:
            j = i - 1
            while j >= 0 and not src[j].strip():
                j -= 1
            if j >= 0 and f":{n}:" in src[j]:
                ok = True
        if not ok:
            fails.append(f"link: entry {n}'s line is not in RouteNorm{k}'s section of :{n}:")
        if f"theorem eNeg_{n} : eNeg (" not in tests_text or f") = eK{n} := rfl" not in tests_text:
            fails.append(f"link: Test/Adr41.lean lacks eNeg_{n}")
    return fails


def link_controls(tests_text, rn_texts):
    """Negative controls for link_check (each must fail it) and its honest run."""
    fails = []
    honest = link_check(tests_text, rn_texts)
    if honest:
        fails.append("link check fails on the repository: " + "; ".join(honest))
    # 1. a perturbed copy line
    bad_copy = tests_text.replace("def eK206 : EK := (.exp (.mul (qK (-1/2))", "def eK206 : EK := (.exp (.mul (qK (1/2))", 1)
    if bad_copy == tests_text or not link_check(bad_copy, rn_texts):
        fails.append("link control (perturbed copy) was not rejected")
    # 2. entry 197 changed in its source (RouteNorm02)
    ek = [l for l in tests_text.split("\n") if l.startswith("def eK197 ")]
    if ek:
        src_line = ek[0].replace("def eK197 ", "def eK ", 1)
        bad = dict(rn_texts)
        bad["02"] = rn_texts["02"].replace(src_line, src_line.replace("(qK (3/2))", "(qK (5/2))"), 1)
        if bad["02"] == rn_texts["02"] or not link_check(tests_text, bad):
            fails.append("link control (entry 197 changed in RouteNorm02) was not rejected")
    else:
        fails.append("link control: no eK197 line")
    # 3. a copy that names another entry's line (192's copy carries 206's text)
    l192 = [l for l in tests_text.split("\n") if l.startswith("def eK192 ")]
    l206 = [l for l in tests_text.split("\n") if l.startswith("def eK206 ")]
    if l192 and l206:
        swapped = tests_text.replace(l192[0], l206[0].replace("def eK206 ", "def eK192 ", 1), 1)
        if swapped == tests_text or not link_check(swapped, rn_texts):
            fails.append("link control (192's copy is 206's line) was not rejected")
    else:
        fails.append("link control: no eK192/eK206 line")
    return fails


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr41Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr41_statements-", dir=SCRATCH))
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
    fails += link_controls(TESTS.read_text(encoding="utf-8"),
                           {k: p.read_text(encoding="utf-8") for k, p in RN.items()})
    if fails:
        print("Adr41Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr41Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; corpus link check passed, 3 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
