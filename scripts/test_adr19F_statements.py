"""Negative control for Test/Adr19FStatements.lean (run: python3 scripts/test_adr19F_statements.py).

`Test/Adr19FStatements.lean` restates ADR 0019 amendment F's statements (S-S1, S-S3, S-S7b, S-S7c), each proved
by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons; it pins by `Iff.rfl`/`rfl` E7′ as amended and its other clauses, the pre-amendment body
`HoldsPre`, every `fullCert` per constructor, `SupFull.val` and `SupFull.ofCert`; and it compares
E7′'s type (with `[CharZero C]`) by `rfl`. This script shows the check has teeth (CLAUDE.md rules
9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr11A_statements.py`. Copies
are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr19F_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr19FStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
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
    ('E7′ signature without CharZero',
     '    ({C L : Type u} → [Field C] → [CharZero C] → [Field L] → [Differential L] → [Algebra C L] →',
     '    ({C L : Type u} → [Field C] → [Field L] → [Differential L] → [Algebra C L] →',
     'the pre-amendment signature is not the library\'s'),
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
          ('whitespace only', 'theorem SupFull.val_ofCert {inp', 'theorem  SupFull.val_ofCert {inp')]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr19FStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr19F_statements-", dir=SCRATCH))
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
        print("Adr19FStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr19FStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
