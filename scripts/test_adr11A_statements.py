"""Negative control for Test/Adr11AStatements.lean (run: python3 scripts/test_adr11A_statements.py).

`Test/Adr11AStatements.lean` restates ADR 0011 amendment A's signed-off statements (S-E1, S-E2,
S-E3 ×3, S-E5, S-E7a, S-E7b ×6, S-E7c ×6, S-E7d ×6), each proved by the repository lemma of the
same name, with `type_of%` `rfl` and `#same_binders` comparisons; it pins by `Iff.rfl`/`rfl` the
three amended `Holds` bodies (review L-2) and their other clauses, the pre-amendment bodies
`HoldsOdd`, `baseInt`, every `fullCert` per constructor, `toK` and the three `val`s; and it compares
copies of the routed readings `hypReads`, `hypBReads`, `hypKReads` (with `[CharZero C]`) with the
repository's by `rfl`. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. On the pattern of `scripts/test_adr42_statements.py`. Copies are compiled from
the repo root in a fresh per-run directory ~/scratch/test_adr11A_statements-XXXXXXXX/ (rule 8),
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
SRC = ROOT / "Test" / "Adr11AStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('E7 pin: the even part left as an integrand (the pre-amendment body; review L-2)',
     '      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev (c.h + c.lin.solVal) * R.y)′) := Iff.rfl',
     '      R.srcVal = R.ev inp.A + (R.ev (c.h + c.lin.solVal) * R.y)′) := Iff.rfl',
     'a different body (equal in every realization by S-E3; only a body pin catches it)'),
    ('E7 pin: the odd part h only (mutant P2)',
     '      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev (c.h + c.lin.solVal) * R.y)′) := Iff.rfl',
     '      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev c.h * R.y)′) := Iff.rfl',
     'a different body'),
    ('F5 pin: integralLog without its log part (mutant P4)',
     '      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev c.w * R.y)′ +\n        (c.logs.map fun l => ((l.c : ℚ) : L) *',
     '      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev c.w * R.y)′ + 0 * (c.logs.map fun l => ((l.c : ℚ) : L) *',
     'a different body'),
    ('L5 pin: the even part left as an integrand (mutant P5)',
     '      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.evK c.w * R.y)′ +',
     '      R.srcVal = R.ev inp.A + (R.evK c.w * R.y)′ +',
     'a different body'),
    ('HoldsOdd pin: the even part dropped',
     '      R.srcVal = R.ev inp.A + ((R.ev c.h + R.ev c.lin.solVal) * R.y)′) := Iff.rfl',
     '      R.srcVal = ((R.ev c.h + R.ev c.lin.solVal) * R.y)′) := Iff.rfl',
     'a different body'),
    ('baseInt pin: a non-empty fallback (mutant M2, argued equivalent; a body pin catches it)',
     '    | _ => ⟨0, [], []⟩) := rfl',
     '    | _ => ⟨1, [], []⟩) := rfl',
     'a different body'),
    ('fullCert pin: stage 2a odd part h only (mutant X3)',
     '      some ⟨baseInt inp.A, c.h + c.lin.solVal, []⟩ := rfl',
     '      some ⟨baseInt inp.A, c.h, []⟩ := rfl',
     'a different body'),
    ('fullCert pin: some on notElementary (mutant X1)',
     '    (HypResult.notElementary (inp := inp) c h hl).fullCert = none := rfl',
     '    (HypResult.notElementary (inp := inp) c h hl).fullCert = some ⟨baseInt inp.A, 0⟩ := rfl',
     'a different body'),
    ('fullCert pin: HypK .base none (mutant N1)',
     '    (HypKResult.base (K := K) r).fullCert = r.fullCert.map HypBFull.toK := rfl',
     '    (HypKResult.base (K := K) r).fullCert = none := rfl',
     'a different body'),
    ('toK pin: the log terms dropped (mutant N2)',
     '      f.logs.map fun l => ⟨((l.c : ℚ) : K), Risch.G0K.ofQ l.a, Risch.G0K.ofQ l.b⟩⟩ := rfl',
     '      []⟩ := rfl',
     'a different body'),
    ('HypBFull.val pin: the log sign (mutant P9)',
     '        (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -\n          Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum := rfl',
     '        (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) +\n          Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum := rfl',
     'a different body'),
    ('HypFull.val pin: without certVal (mutant P6)',
     '    HypFull.val R f = certVal C R.ev f.base + (R.ev f.odd * R.y)′ := rfl',
     '    HypFull.val R f = (R.ev f.odd * R.y)′ := rfl',
     'a different body'),
    ('hypReads copy: the existence conjunct dropped',
     ['def hypReadsC (C : Type u) [Field C] [CharZero C] [Algebra C L] (inp : HypInput) (r : HypResult inp)\n    (v : L) : Prop :=\n  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),\n      letI : Differential K := restrictDifferential K hK\n      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧\n'],
     ['def hypReadsC (C : Type u) [Field C] [CharZero C] [Algebra C L] (inp : HypInput) (r : HypResult inp)\n    (v : L) : Prop :=\n'],
     'a different reading'),
    ('hypBReads copy: without [CharZero C] (the pre-build signature; Holds needs it)',
     'def hypBReadsC (C : Type u) [Field C] [CharZero C] [Algebra C L]',
     'def hypBReadsC (C : Type u) [Field C] [Algebra C L]',
     'does not elaborate: the amended Holds needs CharZero C'),
    ('S-E7b (Hyp) without the meaning hypothesis',
     '    (h : r.Holds R) {f : HypFull inp} (hf : r.fullCert = some f) : R.srcVal = HypFull.val R f := by',
     '    {f : HypFull inp} (hf : r.fullCert = some f) : R.srcVal = HypFull.val R f := by',
     'a stronger, false statement'),
    ('S-E7c (HypB) without the stage 2a disjunct',
     '      (∃ c hc hb, r = .stage2a (.integral c hc hb)) ∨ ∃ c hc, r = .integralLog c hc := by',
     '      ∃ c hc, r = .integralLog c hc := by',
     'a false statement'),
    ('S-E7d (Hyp): the conclusion weakened to True',
     '    R.srcVal = HypFull.val R f := by\n  apply _root_.Risch.Hyp.EvenPart.rischHyp_fullCert <;> assumption',
     '    True := by\n  trivial',
     "a weaker statement than the library's (type_of% differs)"),
    ('S-E2 without hconst',
     '    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (A : Lvl 0) :\n    certVal C ev (baseInt A) = ev A := by',
     '    (A : Lvl 0) :\n    certVal C ev (baseInt A) = ev A := by',
     'a stronger statement than proved'),
    ('S-E3 (Hyp) with R implicit',
     'theorem HypResult.holds_iff_holdsOdd {inp : HypInput} (R : HypRealization inp C L)',
     'theorem HypResult.holds_iff_holdsOdd {inp : HypInput} {R : HypRealization inp C L}',
     'a binder kind (only #same_binders catches it)'),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem certVal_baseInt (ev', 'theorem  certVal_baseInt (ev')]


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr11AStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr11A_statements-", dir=SCRATCH))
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
        print("Adr11AStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr11AStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
