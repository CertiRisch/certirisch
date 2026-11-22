"""Negative control for Test/Adr56Statements.lean (run: python3 scripts/test_adr56_statements.py).

`Test/Adr56Statements.lean` restates ADR 0056's signed-off statements (F2-S1–S5) verbatim, each
proved by the repository theorem of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons; pins the signed-off definitions (F2-D1–D8) by copies of their bodies (`rfl`), the
structurally recursive `findShiftFrom` by its defining equations; and `#guard`s the deliverable and
its irreducibility half through the interface (rule R2). This script shows the check has teeth
(CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy
(and a whitespace-only change) must pass. On the pattern of `scripts/test_adr54_statements.py` (its
harness, unchanged); the perturbations include weaker statements than signed off, dropped
hypotheses, a binder kind (only `#same_binders` catches it), a change to each kind of definition
pin among them ADR 0056's mutants (M2 shiftBound 0, M3 no shift back, M5 one interpolation point
short, M7 Yun skipped, M11 monicNF without normalization, M16 another factor function, M17
irrCertNF's check weakened), a changed recursion equation, and a flipped R2 guard. Copies are
compiled from the repo root in a fresh per-run directory ~/scratch/test_adr56_statements-XXXXXXXX/
(rule 8), removed when the run passes and kept for inspection when it fails. At most `--jobs N`
compiles at once (default 2).
"""

import argparse
import os
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr56Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("F2-S1 toPoly_normQ with the resultant's arguments swapped",
     "    tp (normQ b) = Polynomial.resultant (P.poly.map Polynomial.C) (bivar b) := by",
     "    tp (normQ b) = Polynomial.resultant (bivar b) (P.poly.map Polynomial.C) := by",
     "another statement (a sign and degree change)"),
    ("F2-S2 exists_good_shift with a smaller bound",
     "    ∃ s ≤ shiftBound a, M1.sqfreeQ (normQ (shiftNF (s : ℚ) a)) = true := by",
     "    ∃ s ≤ shiftBound a / 2, M1.sqfreeQ (normQ (shiftNF (s : ℚ) a)) = true := by",
     "another statement than signed off"),
    ("F2-S3 factorSqfNF_spec without 1 ≤ deg a",
     "theorem factorSqfNF_spec (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a))\n    (hd : 1 ≤ a.natDegree) :",
     "theorem factorSqfNF_spec (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a)) :",
     "a hypothesis dropped (false: a = 1 gives [1], not irreducible)"),
    ("F2-S4 factorNF_spec without e ≥ 1",
     "      ∀ qe ∈ factorNF g, qe.1.leadingCoeff = 1 ∧ Irreducible (tp qe.1) ∧ 1 ≤ qe.2 := by",
     "      ∀ qe ∈ factorNF g, qe.1.leadingCoeff = 1 ∧ Irreducible (tp qe.1) := by",
     "a weaker statement than signed off"),
    ("F2-S4 factorNF_spec with g implicit",
     "theorem factorNF_spec (g : Poly (NF P)) (hg : g ≠ 0) :",
     "theorem factorNF_spec {g : Poly (NF P)} (hg : g ≠ 0) :",
     "a binder kind (only #same_binders catches it)"),
    ("F2-D3 shiftBound 0 (M2)",
     "def shiftBound_C (a : Poly (NF P)) : ℕ := P.d ^ 2 * (P.d * a.natDegree) ^ 2",
     "def shiftBound_C (a : Poly (NF P)) : ℕ := 0",
     "another definition"),
    ("F2-D3 goodShift inverted",
     "def goodShift_C (a : Poly (NF P)) (s : ℕ) : Bool := M1.sqfreeQ (normQ (shiftNF (s : ℚ) a))",
     "def goodShift_C (a : Poly (NF P)) (s : ℕ) : Bool := !M1.sqfreeQ (normQ (shiftNF (s : ℚ) a))",
     "another definition (M14)"),
    ("F2-D3 findShiftFrom's step equation changed",
     "    findShiftFrom a (fuel + 1) s = if goodShift a s then some s else findShiftFrom a fuel (s + 1) := rfl",
     "    findShiftFrom a (fuel + 1) s = if goodShift a s then some s else findShiftFrom a fuel (s + 2) := rfl",
     "another recursion"),
    ("F2-D1 normQ one interpolation point short (M5)",
     "  CPolynomial.CLagrange.interpolate (Finset.range (P.d * b.natDegree + 1)) (fun j : ℕ => (j : ℚ))",
     "  CPolynomial.CLagrange.interpolate (Finset.range (P.d * b.natDegree)) (fun j : ℕ => (j : ℚ))",
     "another definition"),
    ("F2-D4 monicNF without normalization (M11)",
     "def monicNF_C (g : Poly (NF P)) : Poly (NF P) := CPolynomial.C g.leadingCoeff⁻¹ * g",
     "def monicNF_C (g : Poly (NF P)) : Poly (NF P) := g",
     "another definition (M11 is equivalent on values, not as a definition)"),
    ("F2-D5 factorSqfNF without the shift back (M3)",
     "  ps.map fun pe => shiftNF (-(s : ℚ)) (monicNF (CPolynomial.normXgcd b (liftQ pe.1)).1)",
     "  ps.map fun pe => (monicNF (CPolynomial.normXgcd b (liftQ pe.1)).1)",
     "another definition"),
    ("F2-D6 factorNF without Yun (M7)",
     "  ((Risch.Poly.yun g).mapIdx fun i a => (a, i + 1)).flatMap fun ae =>",
     "  ([monicNF g].mapIdx fun i a => (a, i + 1)).flatMap fun ae =>",
     "another definition"),
    ("F2-D7 factorSystemNF with another factor function (M16)",
     "def factorSystemNF_C : FactorDeliverable := fun _ _ => ⟨factorNF, factorNF_spec⟩",
     "def factorSystemNF_C : FactorDeliverable := fun _ _ => ⟨fun g => (factorNF g).take 1, sorry⟩",
     "another definition"),
    ("F2-D8 irrCertNF with a weakened check (M17)",
     "def irrCertNF_C : IrrCertDeliverable (fun _ => Unit) := fun P _ => (factorSystemNF P).toIrrCert",
     "def irrCertNF_C : IrrCertDeliverable (fun _ => Unit) := fun _ _ => ⟨fun g _ => decide (g ≠ 0), fun _ => (), sorry, sorry⟩",
     "another definition"),
    ("R2 an irreducibility guard flipped",
     "#guard (irrCertNF Pi).check (Z ^ 2 - cz 2) () && !(irrCertNF Pi).check (Z ^ 2 + 1) ()",
     "#guard (irrCertNF Pi).check (Z ^ 2 + 1) ()",
     "a false guard"),
]

# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem factorNF_spec (g', 'theorem  factorNF_spec (g')]

def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr56Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=2, help="compiles at once (default 2)")
    jobs = ap.parse_args().jobs
    if jobs < 1:
        ap.error("--jobs must be at least 1")
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr56_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    # every control as (kind, name, text, why); a pattern that does not occur once is a failure
    # found before any compile
    fails, todo = [], []
    for name, old, new in HONEST:
        if old is not None and src.count(old) != 1:
            fails.append((len(todo), f"{name}: pattern occurs {src.count(old)} times"))
            continue
        todo.append(("honest", name, src if old is None else src.replace(old, new), None))
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append((len(todo), f"{name}: pattern occurs {src.count(old)} times (the file changed?)"))
            continue
        todo.append(("perturb", name, src.replace(old, new), why))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda c: compile_copy(work, c[1], c[2]), todo))
    for i, ((kind, name, _, why), (rc, out)) in enumerate(zip(todo, results)):
        if kind == "honest" and (rc != 0 or "error" in out):
            fails.append((i, f"{name}: expected to compile, got rc={rc}: {out[:300]}"))
        elif kind == "perturb" and rc == 0 and "error" not in out:
            fails.append((i, f"{name}: perturbed copy compiled ({why})"))
    fails = [f for _, f in sorted(fails, key=lambda x: x[0])]
    if fails:
        print("Adr56Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr56Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; {len(todo)} compiles, {jobs} at a time)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
