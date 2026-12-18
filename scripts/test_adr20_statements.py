"""Negative control for Test/Adr20Statements.lean (run: python3 scripts/test_adr20_statements.py).

`Test/Adr20Statements.lean` restates ADR 0020's signed-off statements proved so far verbatim
(it grows with each stage), each proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. On the
pattern of `scripts/test_adr20_statements.py` (lead, 2026-11-11: "update the statement check");
the perturbation list grows with the statements.

The perturbations include weaker statements (a conclusion conjunct dropped), stronger ones (a
hypothesis dropped), and a changed binder kind (caught by `#same_binders` only). Docstrings are
not compared. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr20_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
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
SRC = ROOT / "Test" / "Adr20Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("U1 without Δ ≠ 0",
     "    (model inp.P).toW.Δ ≠ 0 ∧\n",
     "",
     "a weaker conclusion"),
    ("U2 without hP",
     "    {P Q : Pt d} (hP : ∀ x y, P = some (x, y) →\n      (M.toW.baseChange (QF d)).toAffine.Nonsingular x y)\n",
     "    {P Q : Pt d}\n",
     "a stronger, false statement (invalid points)"),
    ("U3 without p ≠ 2",
     "theorem kernel_torsion_free {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (W",
     "theorem kernel_torsion_free {p : ℕ} [Fact p.Prime] (W",
     "a stronger statement than signed off"),
    ("U3 with 1 ≤ ‖x‖",
     "(hx : 1 < ‖x‖)",
     "(hx : 1 ≤ ‖x‖)",
     "a stronger, false statement (points of good reduction)"),
    ("U3 with hn implicit",
     "    {n : ℕ} (hn : 1 ≤ n)\n",
     "    {n : ℕ} {hn : 1 ≤ n}\n",
     "a binder kind (only #same_binders catches it)"),
    ("U4 without 1 ≤ N",
     "    (N : ℕ) (hN : 1 ≤ N) :\n",
     "    (N : ℕ) :\n",
     "a stronger, false statement (N = 0)"),
    ("U6 without hnd (the amendment)",
     "    (hnd : (pts.map (·.1)).Nodup)\n",
     "",
     "the pre-amendment statement, false (ADR 0020, amendment during the build)"),
    ('U5 without 1 ≤ m',
     '    ∃ (m : ℕ) (w : L), 1 ≤ m ∧ w ≠ 0 ∧\n',
     '    ∃ (m : ℕ) (w : L), w ≠ 0 ∧\n',
     'a weaker conclusion (m = 0 is trivial)'),
    ('U7 without Algebra.IsAlgebraic',
     'theorem rischTor_sound [Algebra.IsAlgebraic ℚ K] (prodA',
     'theorem rischTor_sound (prodA',
     'a stronger statement than signed off'),
    ('U9 without its second conjunct',
     '    (rischTor prodA prodL prodK prodT inp = .refused a b c .noCertificate ↔ prodT inp = none) ∧\n',
     '    (rischTor prodA prodL prodK prodT inp = .refused a b c .noCertificate ↔ prodT inp = none) ∨\n',
     'a weaker conclusion'),
    ('U11 with hc implicit',
     'theorem exists_realization_tor [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorCert}\n    (h : checkTor inp c = true)',
     'theorem exists_realization_tor [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorCert}\n    {h : checkTor inp c = true}',
     'a binder kind (only #same_binders catches it)'),
]
# must still pass
HONEST = [('unchanged', None, None), ('whitespace only', 'theorem model_spec {inp', 'theorem  model_spec {inp')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr20Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr20_statements-", dir=SCRATCH))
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
        print("Adr20Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr20Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
