"""Negative control for Test/Adr52Statements.lean (run: python3 scripts/test_adr52_statements.py).

`Test/Adr52Statements.lean` restates ADR 0052's signed-off statements (A-S4, B-S1–B-S3, F-S1–F-S6)
verbatim, each proved by the repository theorem of the same name, with `type_of%` `rfl` and
`#same_binders` comparisons, and pins the signed-off definitions: bodies by copies (`rfl`), the
recursive ones (`findNat`, `henselAll`) by their defining equations, the structures by their
constructors' types, the inductive types by their constructors and exhaustiveness. This script
shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to
compile, and the unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr47_statements.py` (its harness, unchanged); the perturbations include weaker
statements than signed off, false ones (dropped hypotheses), a binder kind (only `#same_binders`
catches it), and a change to each kind of definition pin, among them ADR 0052's review mutants
(v2's `.outOfScope ⇒ Valid`, v2's `μcert` field, M1, M7, M11, M17, P12, P13). The instance pin is
not perturbed: its value is a proof (`Fact` is a `Prop`), so any change is equal by proof
irrelevance. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr52_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails. At most `--jobs N` compiles at once (default 2).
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
from statement_perturb import perturb, sorry_for  # noqa: E402  (T5: only the pins judge a perturbed statement)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr52Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("factorAt pin (ADR 0060 §11as: proved, not rfl) with Berlekamp's factors replaced by f itself",
     "def factorAt_C (m : PQ) (p : ℕ) [Fact p.Prime] (k : ℕ) [Fact (1 < p ^ k)] : List PQ :=\n  let fz := (scaled m (scaleD m)).map (·.num)\n  let gs := berlekamp p (toFp p fz)",
     "def factorAt_C (m : PQ) (p : ℕ) [Fact p.Prime] (k : ℕ) [Fact (1 < p ^ k)] : List PQ :=\n  let fz := (scaled m (scaleD m)).map (·.num)\n  let gs := [toFp p fz]",
     "a different body: the proof through recombineL_eq must not close it"),
    ("F-S1 berlekamp_spec without 1 ≤ deg f",
     "    (hdeg : 1 ≤ f.natDegree) (hsq : Squarefree (CPolynomial.toPoly f)) :\n    (berlekamp p f).prod = f",
     "    (hsq : Squarefree (CPolynomial.toPoly f)) :\n    (berlekamp p f).prod = f",
     "a hypothesis dropped (false: f = 1; review H-1)"),
    ("F-S1 berlekamp_spec without Nodup",
     "    (berlekamp p f).prod = f ∧ (berlekamp p f).Nodup ∧\n",
     "    (berlekamp p f).prod = f ∧\n",
     "a weaker statement than signed off"),
    ("F-S2 rabinWit_complete with p implicit",
     "theorem rabinWit_complete (p : ℕ)",
     "theorem rabinWit_complete {p : ℕ}",
     "a binder kind (only #same_binders catches it)"),
    ("F-S3 henselAll_spec without coprimality",
     "    (hcop : gs.Pairwise fun a b => IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))\n",
     "",
     "a hypothesis dropped (false)"),
    ("F-S4 zcertOf_complete without irreducibility",
     "    (hirr : Irreducible (CPolynomial.toPoly m)) : checkIrrZ m (zcertOf m) = true := by",
     "    : checkIrrZ m (zcertOf m) = true := by",
     "a hypothesis dropped (false)"),
    ("F-S5 factorQ_spec without e ≥ 1",
     "Irreducible (CPolynomial.toPoly qe.1) ∧ 1 ≤ qe.2 := by",
     "Irreducible (CPolynomial.toPoly qe.1) := by",
     "a weaker statement than signed off"),
    ("F-S6 factorQ_certified with another certificate",
     "    ∀ qe ∈ factorQ g, checkIrrZ qe.1 (zcertOf qe.1) = true := by",
     "    ∀ qe ∈ factorQ g, checkIrrZ qe.1 default = true := by",
     "a different statement (false)"),
    ("A-S4 holds_integral_explicit without monicity",
     "    (CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) := by",
     "    Irreducible (CPolynomial.toPoly a.μ) := by",
     "a weaker statement than signed off"),
    ("B-S3 irrCert_of_factorSystem with another check",
     "S.check g w = decide (g ≠ 0 ∧ F.factor g = [(g, 1)]) := by",
     "S.check g w = decide (F.factor g = [(g, 1)]) := by",
     "a different statement"),
    ("B-S1 irrCertSystem_rat with another producer",
     "    ∃ S : IrrCertSystem ℚ ZCert, S.check = checkIrrZ ∧ S.produce = zcertOf := by",
     "    ∃ S : IrrCertSystem ℚ ZCert, S.check = checkIrrZ ∧ S.produce = fun _ => default := by",
     "a different statement (false)"),
    ("A-D3 Meaning: outOfScope claims Valid (v2's meaning; re-review H-1)",
     "  | .outOfScope => ¬ S inp",
     "  | .outOfScope => inp.Valid",
     "a changed body"),
    ("A-D5 Holds: integral without monicity",
     "  | .integral a => (CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) ∧",
     "  | .integral a => Irreducible (CPolynomial.toPoly a.μ) ∧",
     "a changed body (P15)"),
    ("F-D1 berlekamp: one null-space vector too few (M1)",
     "  let r := basis.length\n",
     "  let r := basis.length - 1\n",
     "a changed body"),
    ("F-D4 precision: c dropped (M7)",
     "  (findNat (fun k => 4 * c ^ 2 * normSq < (p ^ k) ^ 2) (4 * c ^ 2 * normSq + 2) 1).getD 1",
     "  (findNat (fun k => 4 * normSq < (p ^ k) ^ 2) (4 * c ^ 2 * normSq + 2) 1).getD 1",
     "a changed body"),
    ("F-D5 zcertAt: Berlekamp's factors as the pattern (M17)",
     "  ⟨scaleD m, [⟨p, ls, mf.rabin⟩], k, ls⟩",
     "  ⟨scaleD m, [mf], k, ls⟩",
     "a changed body"),
    ("F-D7 factorQ: multiplicity i (M11)",
     "  ((Risch.Poly.yun g).mapIdx fun i a => (a, i + 1)).flatMap fun ae =>",
     "  ((Risch.Poly.yun g).mapIdx fun i a => (a, i)).flatMap fun ae =>",
     "a changed body"),
    ("F-D8 irrCertSystemQ: another producer (P13)",
     "  produce := zcertOf\n  sound := irreducible_of_checkIrrZ\n  complete := zcertOf_complete\n",
     "  produce := fun g => zcertOf (g * g)\n  sound := irreducible_of_checkIrrZ\n  complete := sorry\n",
     "a changed body"),
    ("F-D4 findNat: no step",
     "    findNat P (fuel + 1) n = if P n then some n else findNat P fuel (n + 1) := rfl",
     "    findNat P (fuel + 1) n = if P n then some n else findNat P fuel n := rfl",
     "a changed equation"),
    ("F-D3 henselAll: the singleton lifts to [] ",
     "    henselAll p k (fuel + 1) f [g] = [f] := rfl",
     "    henselAll p k (fuel + 1) f [g] = [] := rfl",
     "a changed equation"),
    ("A-D2 AlgAntider with v2's μcert",
     "example : type_of% @AlgAntider.mk = (PQ → AElt → List (PQ × AElt) → AlgAntider) := rfl",
     "example : type_of% @AlgAntider.mk = (PQ → ZCert → AElt → List (PQ × AElt) → AlgAntider) := rfl",
     "a changed structure"),
    ("B-D1 IrrCertSystem: completeness existential again (P12)",
     "      check g (produce g) = true) → IrrCertSystem K W) := rfl",
     "      ∃ w, check g w = true) → IrrCertSystem K W) := rfl",
     "a changed structure"),
    ("B-D2 FactorSystem without e ≥ 1",
     "        ∀ qe ∈ factor g, qe.1.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly qe.1) ∧\n          1 ≤ qe.2) → FactorSystem K) := rfl",
     "        ∀ qe ∈ factor g, qe.1.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly qe.1)) →\n          FactorSystem K) := rfl",
     "a changed structure"),
    ("A-D3 AlgRefuse without outOfScope in the exhaustiveness",
     "    r = .invalidCurve ∨ r = .reducible ∨ r = .zeroDenominator ∨ r = .outOfScope := by",
     "    r = .invalidCurve ∨ r = .reducible ∨ r = .zeroDenominator := by",
     "a changed inductive"),
]

# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem factorQ_spec (g', 'theorem  factorQ_spec (g')]



def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr52Statements.lean"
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
    work = Path(tempfile.mkdtemp(prefix="test_adr52_statements-", dir=SCRATCH))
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
        todo.append(("perturb", name, perturb(src, old, new), why))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda c: compile_copy(work, c[1], c[2]), todo))
    for i, ((kind, name, _, why), (rc, out)) in enumerate(zip(todo, results)):
        if kind == "honest" and (rc != 0 or "error" in out):
            fails.append((i, f"{name}: expected to compile, got rc={rc}: {out[:300]}"))
        elif kind == "perturb" and rc == 0 and "error" not in out:
            fails.append((i, f"{name}: perturbed copy compiled ({why})"))
    fails = [f for _, f in sorted(fails, key=lambda x: x[0])]
    if fails:
        print("Adr52Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr52Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; {len(todo)} compiles, {jobs} at a time)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
