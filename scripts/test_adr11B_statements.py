"""Negative control for Test/Adr11BStatements.lean (run: python3 scripts/test_adr11B_statements.py).

`Test/Adr11BStatements.lean` restates ADR 0011 amendment B's statements (S-G0, S-G1, S-G3, S-G7b,
S-G7c; S-S1, S-S3, S-S7b, S-S7c), each proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons; it pins by `Iff.rfl`/`rfl` the two amended
meanings (X9, E7′) and their other clauses, the pre-amendment bodies `HoldsPre`, every `fullCert`
per constructor, `G0XFull.val`, `SupFull.val` and `SupFull.ofCert`; and it compares the types of
X9 and E7′ (with `[CharZero C]`) by `rfl`. This script shows the check has teeth (CLAUDE.md rules
9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr11A_statements.py`. Copies
are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr11B_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr11BStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ('X9 pin: the remainder left as an integrand (the pre-amendment body)',
     '        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +\n          certVal C (ρ.comp Lvl.up) (baseInt w)) := Iff.rfl',
     '        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +\n          ρ (Lvl.up w)) := Iff.rfl',
     'a different body (equal under hconst by S-G3; only a body pin catches it)'),
    ('X9 pin: the remainder dropped',
     '        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +\n          certVal C (ρ.comp Lvl.up) (baseInt w)) := Iff.rfl',
     '        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +\n          0) := Iff.rfl',
     'a different body'),
    ('X9 pin: without the source equation (review H-1)',
     '        e.eval S X = ρ P.F ∧\n        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +\n          certVal',
     '        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +\n          certVal',
     'a different, weaker body'),
    ('X9 pin: the log term dropped',
     '        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +\n          certVal C (ρ.comp Lvl.up) (baseInt w)) := Iff.rfl',
     '        e.eval S X = (ρ v)′ +\n          certVal C (ρ.comp Lvl.up) (baseInt w)) := Iff.rfl',
     'a different body'),
    ('X9 notElementary pin with True',
     '    (G0XResult.notElementary P h j m).Holds C S X ↔\n      ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := Iff.rfl',
     '    (G0XResult.notElementary P h j m).Holds C S X ↔\n      True := Iff.rfl',
     'a false pin'),
    ('HoldsPre pin with the amended identity',
     '        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w)) :=\n  Iff.rfl',
     '        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +\n          certVal C (ρ.comp Lvl.up) (baseInt w)) :=\n  Iff.rfl',
     'a different body (HoldsPre keeps the pre-amendment body verbatim)'),
    ('G0X fullCert pin: the empty base certificate',
     '    (G0XResult.integral P h v c₀ w).fullCert = some ⟨v, c₀, w, baseInt w⟩ := rfl',
     '    (G0XResult.integral P h v c₀ w).fullCert = some ⟨v, c₀, w, ⟨0, [], []⟩⟩ := rfl',
     'a different certificate (baseInt w is not empty in general)'),
    ('G0X fullCert pin: some on notElementary',
     '    (G0XResult.notElementary P h j m).fullCert = none := rfl',
     '    (G0XResult.notElementary P h j m).fullCert = some ⟨0, 0, 0, baseInt 0⟩ := rfl',
     'a false pin'),
    ('G0XFull.val pin: log sign',
     '    G0XFull.val C ρ f = (ρ f.v)′ + (f.c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +',
     '    G0XFull.val C ρ f = (ρ f.v)′ - (f.c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +',
     'a different value'),
    ('E7′ pin: a₀ left as an integrand (the pre-amendment body)',
     '      (inp.src.hasGen = false ∧ R.srcVal = certVal C R.ev (baseInt (inp.a.getD 0 0)) +',
     '      (inp.src.hasGen = false ∧ R.srcVal = R.ev (inp.a.getD 0 0) +',
     'a different body (equal in every realization by S-S3; only a body pin catches it)'),
    ('E7′ pin: h_k only',
     '        ((((ks inp).map fun k => (k, (c.comp k).h + (c.comp k).lin.solVal)).map\n          fun kc',
     '        ((((ks inp).map fun k => (k, (c.comp k).h)).map\n          fun kc',
     'a different body'),
    ('E7′ pin: without the no-generator conjunct',
     '      (inp.src.hasGen = false ∧ R.srcVal = certVal C R.ev (baseInt (inp.a.getD 0 0)) +\n        ((((ks',
     '      (R.srcVal = certVal C R.ev (baseInt (inp.a.getD 0 0)) +\n        ((((ks',
     'a different, weaker body'),
    ('Super HoldsPre pin with a₀ dropped',
     '      (inp.src.hasGen = false ∧ R.srcVal = R.ev (inp.a.getD 0 0) + (R.antideriv c)′) := Iff.rfl',
     '      (inp.src.hasGen = false ∧ R.srcVal = (R.antideriv c)′) := Iff.rfl',
     'a different body'),
    ('SupFull.ofCert pin: the rational part a[1]',
     '    SupFull.ofCert inp c = ⟨baseInt (inp.a.getD 0 0),\n      (ks inp)',
     '    SupFull.ofCert inp c = ⟨baseInt (inp.a.getD 1 0),\n      (ks inp)',
     'a different certificate (the wrong component)'),
    ('Super fullCert pin: some on refused',
     'example {inp : SupInput} (why : SupRefuse) : (SupResult.refused (inp := inp) why).fullCert = none :=',
     'example {inp : SupInput} (why : SupRefuse) : (SupResult.refused (inp := inp) why).fullCert = some ⟨baseInt (inp.a.getD 0 0), []⟩ :=',
     'a false pin'),
    ('SupFull.val pin: the base certificate dropped',
     '    SupFull.val R f = certVal C R.ev f.base +\n      ((f.coeffs',
     '    SupFull.val R f =\n      ((f.coeffs',
     'a different value'),
    ('X9 signature without CharZero',
     '    ({L : Type u} → [Field L] → [Differential L] → {e : Expr} → (C : Type u) → [Field C] →\n      [CharZero C] → [Algebra C L] →',
     '    ({L : Type u} → [Field L] → [Differential L] → {e : Expr} → (C : Type u) → [Field C] →\n      [Algebra C L] →',
     'the pre-amendment-style signature (no CharZero) is not the library\'s'),
    ('E7′ signature without CharZero',
     '    ({C L : Type u} → [Field C] → [CharZero C] → [Field L] → [Differential L] → [Algebra C L] →',
     '    ({C L : Type u} → [Field C] → [Field L] → [Differential L] → [Algebra C L] →',
     'the pre-amendment signature is not the library\'s'),
    ('S-G0 without the Dη hypothesis',
     'theorem deriv_up_x (α β : Lvl 0) (n : ℕ) (ρ : Lvl 1 →+* L)\n    (hD : ∀ g, ρ (Dη α β n g) = (ρ g)′) : ((ρ.comp Lvl.up) (Lvl.x 0))′ = 1 := by',
     'theorem deriv_up_x (α β : Lvl 0) (n : ℕ) (ρ : Lvl 1 →+* L) :\n    ((ρ.comp Lvl.up) (Lvl.x 0))′ = 1 := by',
     'a stronger, false statement (any ring hom)'),
    ('S-G3 without hconst',
     'theorem G0XResult.holds_iff_holdsPre (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {e : Expr}\n    (S : ExpLog L)',
     'theorem G0XResult.holds_iff_holdsPre {e : Expr}\n    (S : ExpLog L)',
     'a stronger statement than proved (C need not be constant)'),
    ('S-G7b with the pre-amendment value',
     '    ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧ e.eval S X = G0XFull.val C ρ f := by',
     '    ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧ e.eval S X = (ρ f.v)′ := by',
     'a different, false statement'),
    ('S-S3 with R implicit',
     'theorem SupResult.holds_iff_holdsPre {inp : SupInput} (R : SupRealization inp C L)',
     'theorem SupResult.holds_iff_holdsPre {inp : SupInput} {R : SupRealization inp C L}',
     'a binder kind (only #same_binders catches it)'),
    ('S-S7c with notElementary',
     '    r.fullCert.isSome ↔ ∃ c hc, r = .integral c hc := by',
     '    r.fullCert.isSome ↔ ∃ c k hc, r = .notElementary c k hc := by',
     'a different, false statement'),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem deriv_up_x (α', 'theorem  deriv_up_x (α')]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr11BStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr11B_statements-", dir=SCRATCH))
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
    if fails:
        print("Adr11BStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr11BStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
