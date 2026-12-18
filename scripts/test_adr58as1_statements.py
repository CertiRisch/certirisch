"""Negative control for Test/Adr58AS1Statements.lean (run: python3 scripts/test_adr58as1_statements.py).

`Test/Adr58AS1Statements.lean` pins the texts ADR 0058 part A's S1 builds (ADR 0057 Appendix D.1 and
D.6): the bodies of `NF P`'s service (`nfCoeffsMod` … `nfAt`, `degOnePrimeNF.find`), K0-R10, K0-P4 and
the Schur lemmas K0-P1–K0-P3. Each statement copy is proved by the repository lemma, with
`type_of%` `rfl` and `#same_binders` comparisons; each body pin is `rfl`. This script
shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to
compile, and the unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr57k03_statements.py`. Copies are compiled from the repo root in a fresh per-run
directory ~/scratch/test_adr58as1_statements-XXXXXXXX/ (rule 8), removed when the run passes and
kept for inspection when it fails.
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
SRC = ROOT / "Test" / "Adr58AS1Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    # D.6
    ("K0-P1 for constant polynomials too (0 ≤ natDegree)",
     "theorem exists_prime_gt_dvd_eval (F : Polynomial ℤ) (hF : 0 < F.natDegree) (B : ℕ) :",
     "theorem exists_prime_gt_dvd_eval (F : Polynomial ℤ) (hF : 0 ≤ F.natDegree) (B : ℕ) :",
     "a stronger, false statement (F = 1)"),
    ("K0-P2 with p % n = 0",
     "    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧\n      ∃ r : ZMod p, (P.map",
     "    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 0 ∧\n      ∃ r : ZMod p, (P.map",
     "a different (false) statement"),
    ("K0-P3 without ¬ p ∣ n",
     "    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧ ¬ p ∣ n ∧ ¬ (p : ℤ) ∣ a.num ∧ ¬ p ∣ a.den ∧",
     "    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧ ¬ (p : ℤ) ∣ a.num ∧ ¬ p ∣ a.den ∧",
     "a different statement (type_of% differs)"),
    ("K0-P3 for a = 0",
     "theorem exists_prime_gt_pow_root (n : ℕ) (hn : 0 < n) (a : ℚ) (ha : a ≠ 0) (B : ℕ) :",
     "theorem exists_prime_gt_pow_root (n : ℕ) (hn : 0 < n) (a : ℚ) (B : ℕ) :",
     "a stronger, false statement"),
    # D.1 statements
    ("K0-P4 with B ≤ p",
     "    ∃ p, B < p ∧ isDegOnePrime P n p = true := by",
     "    ∃ p, B ≤ p ∧ isDegOnePrime P n p = true := by",
     "a different statement"),
    ("K0-P4 with B implicit",
     "theorem exists_degOnePrimeNF (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)] (B n : ℕ) :",
     "theorem exists_degOnePrimeNF (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)] {B : ℕ} (n : ℕ) :",
     "a binder kind (only #same_binders catches it)"),
    ("K0-R10 at every prime (the service-prime hypothesis dropped)",
     ["    (hp : isDegOnePrime P n p = true) [hpr : Fact p.Prime] :",
      "  exact _root_.Risch.GC.K.nfAt_realizes P n p hp"],
     ["    [hpr : Fact p.Prime] :",
      "  exact _root_.Risch.GC.K.nfAt_realizes P n p (by sorry)"],
     "a stronger statement (type_of% differs)"),
    # D.1 bodies
    ("isDegOnePrime without the simple-root conjunct",
     "      (List.finRange P.d).all (fun i => (P.lower.get i).den % p != 0) &&\n      (simpleRootMod P p).isSome) := rfl",
     "      (List.finRange P.d).all (fun i => (P.lower.get i).den % p != 0)) := rfl",
     "a different body"),
    ("simpleRootMod accepting double roots",
     "      evalMod p (nfCoeffsMod P p) r == 0 && evalMod p (derivMod p (nfCoeffsMod P p)) r != 0 := rfl",
     "      evalMod p (nfCoeffsMod P p) r == 0 := rfl",
     "a different body"),
    ("henselRoot with k Newton steps, not k + 1",
     "    (List.range (k + 1)).foldl (fun ρ _ => ρ - evalMod _ (nfCoeffsModM P (p ^ (k + 1))) ρ *",
     "    (List.range k).foldl (fun ρ _ => ρ - evalMod _ (nfCoeffsModM P (p ^ (k + 1))) ρ *",
     "a different body"),
    ("nfAt's isInt reading mod p ^ (k + 1)",
     "    ⟨p, fun a => (nfScaled P p ((simpleRootMod P p).getD 0) a).val % p ^ nfK P p a == 0,",
     "    ⟨p, fun a => (nfScaled P p ((simpleRootMod P p).getD 0) a).val % p ^ (nfK P p a + 1) == 0,",
     "a different body"),
    ("nfK with min for max",
     "    (List.finRange P.d).foldl (fun m i => max m (vpNat p (a.coord i).den (a.coord i).den)) 0 := rfl",
     "    (List.finRange P.d).foldl (fun m i => min m (vpNat p (a.coord i).den (a.coord i).den)) 0 := rfl",
     "a different body"),
    ("vpNat without dividing by p",
     "    if 1 < p ∧ n ≠ 0 ∧ n % p = 0 then 1 + vpNat p fuel (n / p) else 0 := rfl",
     "    if 1 < p ∧ n ≠ 0 ∧ n % p = 0 then 1 + vpNat p fuel n else 0 := rfl",
     "a different body"),
    ("ratModM without the inverse",
     "example (M : ℕ) (q : ℚ) : ratModM M q = (q.num : ZMod M) * ((q.den : ZMod M))⁻¹ := rfl",
     "example (M : ℕ) (q : ℚ) : ratModM M q = (q.num : ZMod M) * (q.den : ZMod M) := rfl",
     "a different body"),
    ("degOnePrimeNF.find past B + 1",
     "example (B n : ℕ) : (degOnePrimeNF P).find B n = nfAt P (Nat.find (exists_degOnePrimeNF P B n)) := rfl",
     "example (B n : ℕ) : (degOnePrimeNF P).find B n = nfAt P (Nat.find (exists_degOnePrimeNF P (B + 1) n)) := rfl",
     "a different body"),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem exists_prime_gt_dvd_eval (F", "theorem  exists_prime_gt_dvd_eval (F")]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr58AS1Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr58as1_statements-", dir=SCRATCH))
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
        print("Adr58AS1Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr58AS1Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
