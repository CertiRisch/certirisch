"""Negative control for Test/Adr43Statements.lean (run: python3 scripts/test_adr43_statements.py).

`Test/Adr43Statements.lean` restates ADR 0043's signed-off statements (GI5b-S1-S9) verbatim, each
proved by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons, and pins the body of GI5b-D4's `GResult5b.logPartVal` by `rfl`. This script shows
the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy
below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass.
On the pattern of `scripts/test_adr35_statements.py`. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr43_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept for inspection when it fails.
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
SRC = ROOT / "Test" / "Adr43Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("GI5b-S1 without the root term's check",
     '    (hd : checkDeriv inp.C c.B c.dw = true) {rt : RootTerm} (hp : checkRoot inp.C c rt = true)\n    {α : Ck} (hα : α ∈ rootsZ Ck rt.R) :',
     '    (hd : checkDeriv inp.C c.B c.dw = true) {rt : RootTerm}\n    {α : Ck} (hα : α ∈ rootsZ Ck rt.R) :',
     'a stronger, false statement (u = 0 at a root)'),
    ('GI5b-S1 with c implicit',
     'theorem GReal.ldZ_eval (R : GReal inp Ck L) (c : GCert)',
     'theorem GReal.ldZ_eval (R : GReal inp Ck L) {c : GCert}',
     'a binder kind (only #same_binders catches it)'),
    ('GI5b-S1 with the log derivative negated',
     '      R.eValZ c.B (ldZ inp.C.n c rt) α = Differential.logDeriv (R.uValZ c.B c.s rt α) := by',
     '      R.eValZ c.B (ldZ inp.C.n c rt) α = -Differential.logDeriv (R.uValZ c.B c.s rt α) := by',
     'a different, false statement'),
    ('GI5b-S2 with the root part doubled',
     '    R.eVal c.B (ldTrace inp.C.n c rt) = R.rootPart c rt := by',
     '    R.eVal c.B (ldTrace inp.C.n c rt) = 2 * R.rootPart c rt := by',
     'a different, false statement'),
    ("GI5b-S2b without the root terms' checks",
     '    (hinv : (ts.all fun t => checkInv inp.C c t.pc) = true)\n    (hroot : (rts.all fun rt => checkRoot inp.C c rt) = true) :',
     '    (hinv : (ts.all fun t => checkInv inp.C c t.pc) = true) :',
     'a stronger, false statement (an unchecked root term)'),
    ('GI5b-S3 claiming integral',
     '    (rischGC5b prod inp).Holds R := by',
     '    (rischGC5b prod inp).IsIntegral := by',
     'a different, false statement'),
    ('GI5b-S3b without the meaning',
     '    {rts : List RootTerm} (h : (GResult5b.integral (inp := inp) c ts rts).Holds R) :\n    HasElementaryIntegralAnyConstants L R.gVal := by',
     '    {rts : List RootTerm} :\n    HasElementaryIntegralAnyConstants L R.gVal := by',
     'a stronger, false statement'),
    ("GI5b-S4 without GI5a's other result",
     '    (h : ∀ A, rischGC5 (fun i => (prod i).c5) inp ≠ .refused (.residuesIrrational A)) :\n',
     '    :\n',
     'a stronger, false statement'),
    ('GI5b-S5 with the remainder exit on remZero = false',
     '          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .refused r ∧\n        remZero inp.C c₁ cb.rw2 = true) ∧',
     '          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .refused r ∧\n        remZero inp.C c₁ cb.rw2 = false) ∧',
     "a false statement (the run's routing)"),
    ('GI5b-S6 without (ii″e)',
     '        p.res R.gVal = 0) ∧\n      R.ListedEmb s := by\n  exact _root_.Risch.GCInt.rischGC5b_unproved',
     '        p.res R.gVal = 0) := by\n  exact _root_.Risch.GCInt.rischGC5b_unproved',
     'a weaker statement than signed off'),
    ('GI5b-S6 citing a rational place',
     '      isRat (s.placeAt A).μ (v.at A) = false ∧',
     '      isRat (s.placeAt A).μ (v.at A) = true ∧',
     'a different, false statement'),
    ('GI5b-S7 without the zero residues through listed witnesses',
     '      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p → p.res (R.eVal c.B g₁) = 0) ∧\n',
     '',
     "a weaker statement than signed off (option (c)'s content dropped)"),
    ('GI5b-S8 with integral twice',
     '    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsNotElementary) : False := by',
     '    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsIntegral) : False := by',
     'a false statement (two producers may both answer integral)'),
    ("GI5b-S9 for GI5b's own integral answers only",
     '    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsIntegral)\n    (R : GReal inp Ck L) (p : DPlace Ck L) :',
     '    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsIntegral) (hb : p₁ = p₂)\n    (R : GReal inp Ck L) (p : DPlace Ck L) :',
     'a weaker statement than signed off (an extra hypothesis)'),
    ('GI5b-S9 with R implicit',
     '    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsIntegral)\n    (R : GReal inp Ck L) (p : DPlace Ck L) :',
     '    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsIntegral)\n    {R : GReal inp Ck L} (p : DPlace Ck L) :',
     'a binder kind (only #same_binders catches it)'),
    ('GI5b-D4 logPartVal without the root parts',
     '  | .integral c ts rts => R.logPart c ts + (rts.map (R.rootPart c)).sum\n  | _ => 0',
     '  | .integral c ts rts => R.logPart c ts\n  | _ => 0',
     'a different definition (only the rfl pin catches it)'),
    ('GI5b-D4 logPartVal with notElementary answers given a log part',
     '  | .integral c ts rts => R.logPart c ts + (rts.map (R.rootPart c)).sum\n  | _ => 0',
     '  | .integral c ts rts => R.logPart c ts + (rts.map (R.rootPart c)).sum\n  | .notElementary c ts rts => R.logPart c ts\n  | _ => 0',
     'a different definition (only the rfl pin catches it)'),

]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem GReal.ldTrace_eval (R', 'theorem  GReal.ldTrace_eval (R')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr43Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr43_statements-", dir=SCRATCH))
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
        print("Adr43Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr43Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
