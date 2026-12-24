"""Negative control for Test/Adr65C6c7Statements.lean (run: python3 scripts/test_adr65c6c7_statements.py).

`Test/Adr65C6c7Statements.lean` restates ADR 0065 C6c-7's signed headline T `completeOn_MC` (§28.33, signed
2026-12-20) verbatim, proved by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons, and pins the bodies of D1 `integrateMCc` and D2 `integrateMC` (D2 as at route R's switch), and since the switch
§28.57's `SC_of_S3`, `SC_of_S4` and the four completeness corollaries on `S₃`, `S₄`. This script shows the check has teeth
(CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. A copy of `scripts/test_adr65c7a_statements.py`'s driver (logic unchanged). Copies
are compiled from the repo root in a fresh per-run directory ~/scratch/test_adr65c6c7_statements-XXXXXXXX/ (rule 8),
removed when the run passes and kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr65C6c7Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ('T scope SC ∧ genus 0',
     'theorem completeOn_MC : CompleteOn2 SC integrateMC := by\n  exact _root_.Risch.GC.C6c7.completeOn_MC',
     'theorem completeOn_MC : CompleteOn2 (fun inp => SC inp ∧ genusMC inp = 0) integrateMC := by\n  sorry',
     'a weaker statement (genus 0 only)'),
    ('T scope Valid',
     'theorem completeOn_MC : CompleteOn2 SC integrateMC := by\n  exact _root_.Risch.GC.C6c7.completeOn_MC',
     'theorem completeOn_MC : CompleteOn2 (fun inp => inp.Valid) integrateMC := by\n  sorry',
     'a stronger, false statement (y² + x² is Valid, not SC)'),
    ('T run integrateMCc',
     'theorem completeOn_MC : CompleteOn2 SC integrateMC := by\n  exact _root_.Risch.GC.C6c7.completeOn_MC',
     'theorem completeOn_MC : CompleteOn2 SC integrateMCc := by\n  sorry',
     'a different statement (the core run, S5)'),
    ('D1 dispatch genus ≤ 1',
     '((if genusMC inp = 0 then',
     '((if genusMC inp ≤ 1 then',
     'a different dispatch (genus 1 to integrateMC0)'),
    ('D1 branches swapped',
     'then integrateMC0 inp else Risch.GC.C6c.D5.integrateMC1 inp)',
     'then Risch.GC.C6c.D5.integrateMC1 inp else integrateMC0 inp)',
     'the dispatch inverted'),
    ('D1 integrateMC0 at every genus',
     'else Risch.GC.C6c.D5.integrateMC1 inp)',
     'else integrateMC0 inp)',
     'genus ≥ 1 never reaches integrateMC1'),
    ('D2 milestones swapped',
     '  ((match Risch.AlgC.M3.integrateM3 inp with\n  | .refused _ =>\n    match Risch.AlgC.M4.P8.integrateM4 inp with',
     '  ((match Risch.AlgC.M4.P8.integrateM4 inp with\n  | .refused _ =>\n    match Risch.AlgC.M3.integrateM3 inp with',
     "§5's order: breaks S6 on K1 ∩ class P"),
    ('D2 milestone 4 skipped',
     '  | .refused _ =>\n    match Risch.AlgC.M4.P8.integrateM4 inp with\n    | .refused _ => Risch.AlgCK.integrateMCcQ inp\n    | r => r\n  | r => r) : AlgResult2 inp) := rfl',
     '  | .refused _ => Risch.AlgCK.integrateMCcQ inp\n  | r => r) : AlgResult2 inp) := rfl',
     'milestone 4 dropped (mutant M5, value-equivalent: only the pin catches it)'),
    ("D2 milestone 4's refusal returned",
     '    | .refused _ => Risch.AlgCK.integrateMCcQ inp',
     '    | .refused w => .refused w',
     "class C's run never reached"),
    ('D2 integrateMC0 for the class C run',
     '    | .refused _ => Risch.AlgCK.integrateMCcQ inp',
     '    | .refused _ => integrateMC0 inp',
     'genus ≥ 1 refused'),
    ('D2 the old run as the last step',
     '    | .refused _ => Risch.AlgCK.integrateMCcQ inp',
     '    | .refused _ => integrateMCc inp',
     "route R's switch undone (the old class C run)"),
    ('Q1 S3 replaced by Valid',
     'theorem SC_of_S3 (inp : AlgInput) (h : Risch.AlgC.M3.S3 inp) : SC inp :=\n  _root_.Risch.GC.C6c7.SC_of_S3 inp h',
     'theorem SC_of_S3 (inp : AlgInput) (h : inp.Valid) : SC inp :=\n  sorry',
     'a stronger, false statement (y² = x² · 2 is Valid, not SC)'),
    ('Q1 S4 conclusion weakened',
     'theorem SC_of_S4 (inp : AlgInput) (h : Risch.AlgC.M4.S4 inp) : SC inp :=\n  _root_.Risch.GC.C6c7.SC_of_S4 inp h',
     'theorem SC_of_S4 (inp : AlgInput) (h : Risch.AlgC.M4.S4 inp) : inp.Valid :=\n  sorry',
     'a weaker statement (Valid only)'),
    ('Q1 S4 hypothesis S3',
     'theorem SC_of_S4 (inp : AlgInput) (h : Risch.AlgC.M4.S4 inp) : SC inp :=\n  _root_.Risch.GC.C6c7.SC_of_S4 inp h',
     'theorem SC_of_S4 (inp : AlgInput) (h : Risch.AlgC.M3.S3 inp) : SC inp :=\n  sorry',
     'a weaker statement (milestone 3 only)'),
    ('corollary S3 MCcQ on SC',
     'theorem completeOn_S3_MCcQ : CompleteOn2 Risch.AlgC.M3.S3 Risch.AlgCK.integrateMCcQ :=\n  _root_.Risch.GC.C6c7.completeOn_S3_MCcQ',
     'theorem completeOn_S3_MCcQ : CompleteOn2 SC Risch.AlgCK.integrateMCcQ :=\n  sorry',
     'a different statement (S-K2)'),
    ('corollary S4 MCcQ on Valid',
     'theorem completeOn_S4_MCcQ : CompleteOn2 Risch.AlgC.M4.S4 Risch.AlgCK.integrateMCcQ :=\n  _root_.Risch.GC.C6c7.completeOn_S4_MCcQ',
     'theorem completeOn_S4_MCcQ : CompleteOn2 (fun inp => inp.Valid) Risch.AlgCK.integrateMCcQ :=\n  sorry',
     'a stronger, false statement'),
    ('corollary S3 MC run M3',
     'theorem completeOn_S3_MC : CompleteOn2 Risch.AlgC.M3.S3 integrateMC :=\n  _root_.Risch.GC.C6c7.completeOn_S3_MC',
     'theorem completeOn_S3_MC : CompleteOn2 Risch.AlgC.M3.S3 Risch.AlgC.M3.integrateM3 :=\n  sorry',
     "a different statement (milestone 3's own headline)"),
    ('corollary S4 MC scope S3',
     'theorem completeOn_S4_MC : CompleteOn2 Risch.AlgC.M4.S4 integrateMC :=\n  _root_.Risch.GC.C6c7.completeOn_S4_MC',
     'theorem completeOn_S4_MC : CompleteOn2 Risch.AlgC.M3.S3 integrateMC :=\n  sorry',
     'a weaker statement (S3 only)'),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem completeOn_MC : CompleteOn2 SC integrateMC', 'theorem  completeOn_MC : CompleteOn2 SC integrateMC')]



def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65C6c7Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65c6c7_statements-", dir=SCRATCH))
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
        rc, out = compile_copy(work, name, src.replace(old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr65C6c7Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65C6c7Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
