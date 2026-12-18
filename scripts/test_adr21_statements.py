"""Negative control for Test/Adr21Statements.lean (run: python3 scripts/test_adr21_statements.py).

`Test/Adr21Statements.lean` restates ADR 0021's signed-off statements (Q1–Q8 and Q6a, the eleven
theorems of `Risch/Const/Biquadratic.lean`) verbatim, each proved by the repository lemma of the
same name, with `type_of%` `rfl` and `#same_binders` comparisons.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. On the
pattern of `scripts/test_adr20_statements.py` (lead, 2026-11-14: "an ADR 0021 negative-control
script").

The perturbations include weaker statements (a conclusion conjunct dropped), stronger ones (a
hypothesis or an instance dropped), a changed conclusion, an **extra hypothesis** (a stronger
signed-off text: `Test/BQSignedOff.lean`'s `example … := lemma` form accepts it, this check must
not), and changed binder kinds (caught by `#same_binders` only). Docstrings are not compared.
Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr21_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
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
SRC = ROOT / "Test" / "Adr21Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("Q1 checkBQ_fact_a without h",
     "theorem checkBQ_fact_a (h : checkBQ a b = true) : Fact (¬ IsSquare a) :=",
     "theorem checkBQ_fact_a : Fact (¬ IsSquare a) :=",
     "a stronger, false statement"),
    ("Q1 checkBQ_fact_b without its instance",
     "theorem checkBQ_fact_b [Fact (¬ IsSquare a)] (h : checkBQ a b = true) :",
     "theorem checkBQ_fact_b (h : checkBQ a b = true) :",
     "a stronger statement than signed off (an instance dropped)"),
    ("Q2 checkBQ_iff without ¬ IsSquare b",
     "↔ ¬ IsSquare a ∧ ¬ IsSquare b ∧ ¬ IsSquare (a * b) :=",
     "↔ ¬ IsSquare a ∧ ¬ IsSquare (a * b) :=",
     "a different, false conclusion"),
    ("Q2 checkBQ_iff with an extra hypothesis",
     "theorem checkBQ_iff : checkBQ a b = true ↔",
     "theorem checkBQ_iff (ha0 : a ≠ 0) : checkBQ a b = true ↔",
     "a stronger signed-off text (an extra hypothesis; BQSignedOff's example form accepts it)"),
    ("Q3 isSquare_cast_iff with one disjunct",
     "    IsSquare (⟨b, 0⟩ : QF a) ↔ IsSquare b ∨ IsSquare (a * b) :=",
     "    IsSquare (⟨b, 0⟩ : QF a) ↔ IsSquare b :=",
     "a different, false conclusion"),
    ("Q4 BQ.finrank = 2",
     "    Module.finrank ℚ (BQ a b) = 4 :=",
     "    Module.finrank ℚ (BQ a b) = 2 :=",
     "a false conclusion"),
    ("Q5 BQ.lift_spec without injectivity",
     "BQ.lift ra rb ha hb BQ.ωb = rb ∧\n      Function.Injective (BQ.lift ra rb ha hb) :=",
     "BQ.lift ra rb ha hb BQ.ωb = rb :=",
     "a weaker conclusion"),
    ("Q5 BQ.exists_embed without IsAlgClosed",
     "    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] : Nonempty (BQ a b →+* C) :=",
     "    (C : Type) [Field C] [CharZero C] : Nonempty (BQ a b →+* C) :=",
     "a stronger, false statement (C = ℚ)"),
    ("Q6 checkSplit_spec without ‖ι z‖ ≤ 1",
     "        ‖ι z‖ ≤ 1 ∧ (‖ι z‖ < 1 ↔ redBQ p sa sb z = 0) :=",
     "        (‖ι z‖ < 1 ↔ redBQ p sa sb z = 0) :=",
     "a weaker conclusion"),
    ("Q6a checkSplit_prime with h implicit",
     "theorem checkSplit_prime {p : ℕ} {sa sb : ℕ} (h : checkSplit p a b sa sb = true) :",
     "theorem checkSplit_prime {p : ℕ} {sa sb : ℕ} {h : checkSplit p a b sa sb = true} :",
     "a binder kind (only #same_binders catches it)"),
    ("Q7 redBQ_mul without hz",
     "    {y z : BQ a b} (hy : pIntBQ p y = true) (hz : pIntBQ p z = true) :",
     "    {y z : BQ a b} (hy : pIntBQ p y = true) :",
     "a stronger, false statement"),
    ("Q8 BQ.exists_embed with C implicit",
     "    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] : Nonempty (BQ a b →+* C) :=",
     "    {C : Type} [Field C] [IsAlgClosed C] [CharZero C] : Nonempty (BQ a b →+* C) :=",
     "a binder kind (only #same_binders catches it)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem checkBQ_iff : checkBQ', 'theorem  checkBQ_iff : checkBQ')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "").replace("‖", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr21Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr21_statements-", dir=SCRATCH))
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
        print("Adr21Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr21Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
