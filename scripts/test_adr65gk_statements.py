"""Negative control for Test/Adr65GKStatements.lean (run: python3 scripts/test_adr65gk_statements.py).

`Test/Adr65GKStatements.lean` restates ADR 0065 GK-1's signed texts (the field-generic class C, stage 1, signed
draft v1, §28.49: S-K0 `holds_ofK` and `completeOn2_of_K`, S-K0b `CompleteOn2K.sound_hom`, S-K5 `exists_algRealK`)
verbatim, each proved by the repository lemma of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons, and pins the D-K0/D-K1 definitions' bodies (`Risch/GK/Defs.lean`) and `ClassCBase`'s two instances.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile,
and the unmodified copy (and a whitespace-only change) must pass. A statement's perturbed copy has its proof
replaced by `sorry`, so that only the comparisons with the library can reject it; a removed binder's uses become
`sorry`. A copy of `scripts/test_adr65c7b_statements.py`'s driver, with one addition: a perturbed copy must fail
**only at its comparison**: every error must lie in the perturbed pin's block (from the perturbed text to the next
blank line), and none may be an unknown identifier or constant, a parse error or a failed instance search; a
(deterministic) timeout is accepted only for a body pin (the entries marked `body`). Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr65gk_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept for inspection when it fails.
"""

import os
import re
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr65GKStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

HOLDS_STMT = ('theorem holds_ofK {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] '
              '[Field L]\n    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) '
              '(r : AlgResult2K ℚ (toK inp)) :\n    (ofK r).Holds R ↔ r.Holds (toKR R) := by\n'
              '  apply _root_.Risch.AlgCK.holds_ofK <;> assumption')
COMPL_STMT = ('theorem completeOn2_of_K (run : (inp : AlgInput) → AlgResult2 inp)\n'
              '    (runK : (inp : AlgInputK ℚ) → AlgResult2K ℚ inp) (h : ∀ inp, run inp = ofK (runK (toK inp)))\n'
              '    (S : AlgInput → Prop) (hc : CompleteOn2K ℚ (fun i => S ⟨i.C, i.num, i.den⟩) runK) : '
              'CompleteOn2 S run := by\n  apply _root_.Risch.AlgCK.completeOn2_of_K <;> assumption')
SH_STMT = ('theorem CompleteOn2K.sound_hom {S : AlgInputK K₀ → Prop} {run : (inp : AlgInputK K₀) → AlgResult2K K₀ inp}\n'
           '    (hc : CompleteOn2K K₀ S run) (inp : AlgInputK K₀) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] '
           '[CharZero Ck]\n    [Field L] [Differential L] [Algebra Ck L] [CharZero L] (κ : K₀ →+* Ck) :\n'
           '    letI : Algebra K₀ Ck := κ.toAlgebra\n'
           '    letI : Algebra K₀ L := ((algebraMap Ck L).comp κ).toAlgebra\n'
           '    ∀ R : AlgRealK inp Ck L, (run inp).Holds R := by\n'
           '  apply _root_.Risch.AlgCK.CompleteOn2K.sound_hom <;> assumption')
EX_STMT = ('theorem exists_algRealK {inp : AlgInputK K₀} (hS : SCK inp) :\n'
           '    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure K₀) L) '
           '(_ : Algebra K₀ L)\n      (_ : CharZero L), Nonempty (AlgRealK inp (AlgebraicClosure K₀) L) := by\n'
           '  apply _root_.Risch.AlgCK.exists_algRealK <;> assumption')
SORRY_PROOF = ' := by\n  sorry'


def stmt(text, old, new):
    """`text` with `old` replaced by `new` (once) and its proof by `sorry`."""
    assert text.count(old) == 1, old
    t = text.replace(old, new)
    i = t.index(' := by\n  apply ')
    return t[:i] + SORRY_PROOF


EX_VAR = ('variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀]\n\n'
          '-- S-K5 (non-vacuity, checklist item 10)\n' + EX_STMT)
RHOM_Q = ('({ toFun := fun q => ((2 * q : ℚ) : Risch.NumField.NF Risch.GC.C6c.D5.Qi), map_one\' := sorry, '
          'map_mul\' := sorry, map_zero\' := sorry, map_add\' := sorry } : '
          'ℚ →+* Risch.NumField.NF Risch.GC.C6c.D5.Qi)')
RHOM_NF = ('({ toFun := fun z => z + 1, map_one\' := sorry, map_mul\' := sorry, map_zero\' := sorry, '
           'map_add\' := sorry } : Risch.NumField.NF P →+* Risch.NumField.NF P)')

# (name, old, new, why it must fail, kind): kind "stmt" (comparison errors only) or "body" (a timeout is accepted)
PERTURB = [
    # --- S-K0 holds_ofK
    ('holds_ofK as an implication', HOLDS_STMT,
     stmt(HOLDS_STMT, '(ofK r).Holds R ↔ r.Holds (toKR R)', '(ofK r).Holds R → r.Holds (toKR R)'),
     'a weaker statement than signed off (one direction)', 'stmt'),
    ('holds_ofK made trivial', HOLDS_STMT,
     stmt(HOLDS_STMT, '(ofK r).Holds R ↔ r.Holds (toKR R)', '(ofK r).Holds R ↔ (ofK r).Holds R'),
     'a vacuous statement (forgery: every binder kept, the claim gone)', 'stmt'),
    ('holds_ofK with R implicit', HOLDS_STMT,
     stmt(HOLDS_STMT, '(R : AlgReal inp Ck L) (r', '{R : AlgReal inp Ck L} (r'),
     'a binder kind (only #same_binders catches it)', 'stmt'),
    ('holds_ofK with inp renamed', HOLDS_STMT,
     stmt(HOLDS_STMT, HOLDS_STMT.split(' := by')[0],
          HOLDS_STMT.split(' := by')[0].replace('{inp : AlgInput}', '{i : AlgInput}')
          .replace('AlgReal inp Ck L', 'AlgReal i Ck L').replace('(toK inp)', '(toK i)')),
     'a binder name (only #same_binders catches it)', 'stmt'),
    ('holds_ofK at Ck L : Type', HOLDS_STMT,
     stmt(HOLDS_STMT, '{Ck L : Type u}', '{Ck L : Type}'),
     'a weaker statement (universe 0 only)', 'stmt'),
    # --- S-K0 completeOn2_of_K
    ('completeOn2_of_K without h', COMPL_STMT,
     stmt(COMPL_STMT, ' (h : ∀ inp, run inp = ofK (runK (toK inp)))', ''),
     'a stronger, false statement (run need not be runK through ofK)', 'stmt'),
    ('completeOn2_of_K with S implicit', COMPL_STMT,
     stmt(COMPL_STMT, '(S : AlgInput → Prop)', '{S : AlgInput → Prop}'),
     'a binder kind (only #same_binders catches it)', 'stmt'),
    ('completeOn2_of_K with the generic scope True', COMPL_STMT,
     stmt(COMPL_STMT, '(fun i => S ⟨i.C, i.num, i.den⟩)', '(fun _ => True)'),
     'a different statement (the generic scope is not S transported)', 'stmt'),
    # --- S-K0b sound_hom
    ('sound_hom without κ', SH_STMT,
     stmt(SH_STMT.replace(' (κ : K₀ →+* Ck) :', ' :'), 'κ.toAlgebra', '(sorry : K₀ →+* Ck).toAlgebra')
     .replace('.comp κ)', '.comp (sorry : K₀ →+* Ck))'),
     'a different statement (a binder removed, its uses sorry)', 'stmt'),
    ('sound_hom with Ck L implicit', SH_STMT,
     stmt(SH_STMT, '(Ck L : Type)', '{Ck L : Type}'),
     'a binder kind (only #same_binders catches it)', 'stmt'),
    ('sound_hom without its omit', 'omit [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀] in\n' + SH_STMT, SH_STMT,
     'a stronger hypothesis set (DecidableEq, CharZero, ClassCBase binders added)', 'stmt'),
    ('sound_hom for some realization only', SH_STMT,
     stmt(SH_STMT, '∀ R : AlgRealK inp Ck L, (run inp).Holds R', '∃ R : AlgRealK inp Ck L, (run inp).Holds R'),
     'a weaker statement than signed off', 'stmt'),
    # --- S-K5 exists_algRealK
    ('exists_algRealK without hS', EX_STMT,
     stmt(EX_STMT, ' (hS : SCK inp)', ''),
     'a stronger, false statement (an invalid input has no realization)', 'stmt'),
    ('exists_algRealK with inp explicit', EX_STMT,
     stmt(EX_STMT, '{inp : AlgInputK K₀}', '(inp : AlgInputK K₀)'),
     'a binder kind (only #same_binders catches it)', 'stmt'),
    ('exists_algRealK without ClassCBase', EX_VAR,
     stmt(EX_VAR, ' [ClassCBase K₀]\n', '\n'),
     'a different statement (one instance binder fewer than signed)', 'stmt'),
    ('exists_algRealK over any field', EX_VAR,
     stmt(EX_VAR, ' [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀]\n', '\n'),
     'a stronger, false statement (characteristic p allowed)', 'stmt'),
    ('exists_algRealK with constants K₀', EX_STMT,
     stmt(EX_STMT, 'Nonempty (AlgRealK inp (AlgebraicClosure K₀) L)', 'Nonempty (AlgRealK inp K₀ L)'),
     'a different, false statement (the constants are K̄₀, not K₀)', 'stmt'),
    # --- D-K0 bodies
    ('AlgInputK with a list denominator',
     'Curve K₀ → List (Poly K₀) → Poly K₀ → _root_.Risch.AlgCK.AlgInputK K₀',
     'Curve K₀ → List (Poly K₀) → List (Poly K₀) → _root_.Risch.AlgCK.AlgInputK K₀', 'a different structure',
     'body'),
    ('Valid without den ≠ 0', '(inp.C.Valid = true ∧ Irreducible inp.C.toPolyK ∧ inp.den ≠ 0) := rfl',
     '(inp.C.Valid = true ∧ Irreducible inp.C.toPolyK) := rfl', 'a different definition', 'body'),
    ('SCK without AbsIrr', '(inp.Valid ∧ AbsIrr inp.C) := rfl', 'inp.Valid := rfl',
     'a different definition (the scope would admit reducible-over-K̄₀ curves)', 'body'),
    ('AEltK with one denominator coefficient',
     'List (List (Poly K₀)) → List (Poly K₀) → _root_.Risch.AlgCK.AEltK K₀',
     'List (List (Poly K₀)) → Poly K₀ → _root_.Risch.AlgCK.AEltK K₀', 'a different structure', 'body'),
    ('AlgAntider2K without block coefficients', 'AEltK K₀ → List (Poly K₀ × List (Poly K₀ × AEltK K₀)) →',
     'AEltK K₀ → List (Poly K₀ × List (AEltK K₀)) →', 'a different structure', 'body'),
    ('AlgResult2K.integral of an element', '{inp : AlgInputK K₀} → AlgAntider2K K₀ →',
     '{inp : AlgInputK K₀} → AEltK K₀ →', 'a different constructor', 'body'),
    ('AlgResult2K.notElementary with a reason',
     '{inp : AlgInputK K₀} → _root_.Risch.AlgCK.AlgResult2K K₀ inp) := rfl',
     '{inp : AlgInputK K₀} → AlgRefuse → _root_.Risch.AlgCK.AlgResult2K K₀ inp) := rfl',
     'a different constructor', 'body'),
    ('AlgResult2K.refused without a reason', '{inp : AlgInputK K₀} → AlgRefuse →\n', '{inp : AlgInputK K₀} →\n',
     'a different constructor', 'body'),
    ('AlgResult2K.casesOn without notElementary',
     '((a : AlgAntider2K K₀) → motive (.integral a)) → motive .notElementary →\n',
     '((a : AlgAntider2K K₀) → motive (.integral a)) →\n',
     'a different inductive (a constructor more or fewer)', 'body'),
    ('AlgRealK with x′ = 0', '(x y : L) → x′ = 1 →', '(x y : L) → x′ = 0 →', 'a different structure', 'body'),
    ('AlgRealK without its constants field', '    (∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range) →\n', '',
     'a different structure (more constants than Ck: notElementary would mean less)', 'body'),
    ('vx at y', '(algebraMap K₀ L) R.x := rfl', '(algebraMap K₀ L) R.y := rfl', 'a different definition', 'body'),
    ('gVal shifted', '* R.y ^ i) / R.vx inp.den := rfl', '* R.y ^ (i + 1)) / R.vx inp.den := rfl',
     'a different definition', 'body'),
    ('cvalK at 0', '(algebraMap K₀ Ck) ρ := rfl', '(algebraMap K₀ Ck) 0 := rfl', 'a different definition', 'body'),
    ('kx shifted', '* R.x ^ j := rfl', '* R.x ^ (j + 1) := rfl', 'a different definition', 'body'),
    ('eval without its denominator', '* R.y ^ i) / R.kx ρ e.den := rfl', '* R.y ^ i) := rfl',
     'a different definition', 'body'),
    ('rootsZK of the derivative', '  ((CPolynomial.toPoly R).map (algebraMap K₀ Ck)).roots.toFinset := rfl',
     '  (Polynomial.derivative ((CPolynomial.toPoly R).map (algebraMap K₀ Ck))).roots.toFinset := rfl',
     'a different definition', 'body'),
    ('blockValK without the log derivative', '* (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum := rfl',
     '* R.eval ρ cu.2).sum := rfl', 'a different definition', 'body'),
    ('Holds integral without Irreducible',
     '((∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧',
     '((∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic) ∧', 'a weaker meaning of integral', 'body'),
    ('Holds integral without kx 0 den ≠ 0', '      R.kx 0 a.v.den ≠ 0 ∧\n', '',
     'a weaker meaning of integral (a zero denominator)', 'body'),
    ('Holds integral without eval ≠ 0', 'R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧',
     'R.kx ρ cu.2.den ≠ 0) ∧', 'a weaker meaning of integral (log 0)', 'body'),
    ('Holds integral with a minus', 'R.gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockValK R)).sum) := rfl',
     'R.gVal = (R.eval 0 a.v)′ - (a.blocks.map (blockValK R)).sum) := rfl', 'a different meaning of integral',
     'body'),
    ('Holds notElementary without ¬', '  ¬ HasElementaryIntegralAnyConstants L R.gVal := rfl',
     '  HasElementaryIntegralAnyConstants L R.gVal := rfl', 'the opposite meaning', 'body'),
    ('Holds refused False', '(.refused w) = True := rfl', '(.refused w) = False := rfl', 'a different meaning',
     'body'),
    ('meaningK invalidCurve true', '.invalidCurve = (inp.C.Valid = false) := rfl',
     '.invalidCurve = (inp.C.Valid = true) := rfl', 'the opposite meaning', 'body'),
    ('meaningK reducible without ¬', '.reducible = ¬ Irreducible inp.C.toPolyK := rfl',
     '.reducible = Irreducible inp.C.toPolyK := rfl', 'the opposite meaning', 'body'),
    ('meaningK zeroDenominator ≠', '.zeroDenominator = (inp.den = 0) := rfl', '.zeroDenominator = (inp.den ≠ 0) := rfl',
     'the opposite meaning', 'body'),
    ('meaningK outOfScope without ¬', '.outOfScope = ¬ S inp := rfl', '.outOfScope = S inp := rfl',
     'the opposite meaning (refusing in scope)', 'body'),
    ('CompleteOn2K.sound without IsScalarTower', '[Algebra Ck L] [IsScalarTower K₀ Ck L] [CharZero L]\n',
     '[Algebra Ck L] [CharZero L]\n', 'a different structure (soundness for incompatible algebras)', 'body'),
    ('CompleteOn2K.total without S', '(∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why) →',
     '(∀ inp, inp.Valid → ∀ why, run inp ≠ .refused why) →', 'a different structure (total outside the scope)',
     'body'),
    ('CompleteOn2K.refused_of_invalid on valid', '(∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why) →',
     '(∀ inp, inp.Valid → ∃ why, run inp = .refused why) →', 'a different structure', 'body'),
    ('CompleteOn2K without refused_meaning', '    (∀ inp why, run inp = .refused why → meaningK S inp why) →\n',
     '', 'a weaker structure (refusals need not be justified)', 'body'),
    ('toK dropping the numerator', '_root_.Risch.AlgCK.toK inp = ⟨inp.C, inp.num, inp.den⟩ := rfl',
     '_root_.Risch.AlgCK.toK inp = ⟨inp.C, [], inp.den⟩ := rfl', 'a different definition', 'body'),
    ('ofKE dropping the denominator', '_root_.Risch.AlgCK.ofKE e = ⟨e.num, e.den⟩ := rfl',
     '_root_.Risch.AlgCK.ofKE e = ⟨e.num, []⟩ := rfl', 'a different definition', 'body'),
    ('ofKA dropping the block coefficients',
     '⟨ofKE a.v, a.blocks.map fun b => (b.1, b.2.map fun cu => (cu.1, ofKE cu.2))⟩ := rfl',
     '⟨ofKE a.v, a.blocks.map fun b => (b.1, [])⟩ := rfl', 'a different definition', 'body'),
    ('ofK integral to notElementary', '(.integral a) = .integral (ofKA a) := rfl', '(.integral a) = .notElementary := rfl',
     'a different definition', 'body'),
    ('ofK notElementary to refused', '.notElementary = .notElementary := rfl', '.notElementary = .refused .outOfScope := rfl',
     'a different definition', 'body'),
    ('ofK refused with another reason', '(.refused w) = .refused w := rfl', '(.refused w) = .refused .outOfScope := rfl',
     'a different definition', 'body'),
    ('toKR swapping x and y', '⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩ := rfl',
     '⟨R.y, R.x, sorry, sorry, R.const, R.constants, sorry⟩ := rfl', 'a different definition', 'body'),
    # --- D-K1
    ('ClassCBase without fs', '    Risch.AlgC.FactorSystem K₀ → (B : CompPoly.Extension.ExtensionParams ℚ) →',
     '    (B : CompPoly.Extension.ExtensionParams ℚ) →', 'a different class', 'body'),
    ('ClassCBase with emb reversed', '(K₀ →+* Risch.NumField.NF B) → _root_.Risch.AlgCK.ClassCBase K₀',
     '(Risch.NumField.NF B →+* K₀) → _root_.Risch.AlgCK.ClassCBase K₀', 'a different class', 'body'),
    ('ClassCBase ℚ with another factor system', 'ClassCBase.fs (K₀ := ℚ) = Risch.AlgC.factorSystemQ := rfl',
     'ClassCBase.fs (K₀ := ℚ) = (⟨fun p => [(p, 1)], sorry⟩ : Risch.AlgC.FactorSystem ℚ) := rfl',
     'a different instance', 'body'),
    ('ClassCBase ℚ over ℚ(√-2)', 'ClassCBase.B ℚ = Risch.GC.C6c.D5.Qi := rfl',
     'ClassCBase.B ℚ = Risch.NumField.nfParams (CompPoly.CPolynomial.X ^ 2 + 2) sorry := rfl',
     'a different instance', 'body'),
    ('ClassCBase ℚ with emb doubling', '= algebraMap ℚ (Risch.NumField.NF Risch.GC.C6c.D5.Qi) := rfl',
     '= ' + RHOM_Q + ' := rfl', 'a different instance', 'body'),
    ('ClassCBase NF P with another factor system',
     'ClassCBase.fs (K₀ := Risch.NumField.NF P) = Risch.AlgC.F2.factorSystemNF P := rfl',
     'ClassCBase.fs (K₀ := Risch.NumField.NF P) = '
     '(⟨fun p => [(p, 1)], sorry⟩ : Risch.AlgC.FactorSystem (Risch.NumField.NF P)) := rfl',
     'a different instance', 'body'),
    ('ClassCBase NF P over ℚ(i)', 'ClassCBase.B (Risch.NumField.NF P) = P := rfl',
     'ClassCBase.B (Risch.NumField.NF P) = Risch.GC.C6c.D5.Qi := rfl', 'a different instance', 'body'),
    ('ClassCBase NF P with emb shifting', '= RingHom.id (Risch.NumField.NF P) := rfl', '= ' + RHOM_NF + ' := rfl',
     'a different instance', 'body'),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem holds_ofK {inp', 'theorem  holds_ofK {inp')]

# errors a comparison failure never produces (the copy is broken, not compared)
# (compared in lower case: Lean's capitalization of these messages varies between versions)
BAD = ("unknown identifier", "unknown constant", "unexpected token", "unexpected end of input",
       "failed to synthesize", "unknown namespace", "invalid field", "function expected", "expected ')'",
       "expected term")
# Lean prints `error:` or, for some errors, `error(<code>):` (e.g. `error(lean.invalidField):`)
ERR = re.compile(r"^.*?:(\d+):(\d+): error(?:\([^)]*\))?: (.*)$")


def compile_copy(work, name, text):
    d = work / re.sub(r"[^A-Za-z0-9_.-]", "_", name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65GKStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def block_of(text, pos, n):
    """The 1-based line range of the perturbed pin: the replaced text `text[pos:pos + n]` widened to the blank
    lines around it (the paragraph or paragraphs it touches)."""
    lines = text.split("\n")
    start = text[:pos].count("\n") + 1
    end = text[:pos + n].count("\n") + 1
    while start > 1 and lines[start - 2].strip() != "":
        start -= 1
    while end <= len(lines) and lines[end - 1].strip() != "":
        end += 1
    return start, end


def misplaced(out, rng, kind):
    """Errors that are not a comparison failure inside the pin's block."""
    bad = []
    for line in out.splitlines():
        m = ERR.match(line)
        if not m:
            continue
        ln, msg = int(m.group(1)), m.group(3)
        if not rng[0] <= ln <= rng[1]:
            bad.append(f"line {ln} outside {rng}: {msg}")
        elif any(b in msg.lower() for b in BAD):
            bad.append(f"line {ln}: {msg}")
        elif "timeout" in msg.lower() and kind != "body":
            bad.append(f"line {ln}: a timeout in a statement pin: {msg}")
    return bad


PARTS = {"a": ("stmt",), "b": ("body",), "c": ("body",)}
LABEL = {"a": "statements", "b": "bodies: the spec types and meanings", "c": "bodies: refusals, CompleteOn2K, conversions, instances"}
# part b ends and part c begins at this body perturbation (split again, 2026-12-22: part b took 253 s under the lock)
C_FIRST = "meaningK invalidCurve true"


def main(part="a"):
    """Part a (this script): the statement perturbations; part b (scripts/test_adr65gkb_statements.py): the bodies of
    the spec types and meanings; part c (scripts/test_adr65gkc_statements.py): the refusal meanings, CompleteOn2K, the
    conversions and the instances. Split before the first gate (the lead, 2026-12-22: ADR 0068's script went from 262 s alone
    to 861 s in a gate); both run the honest copies."""
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix=f"test_adr65gk{part if part != 'a' else ''}_statements-", dir=SCRATCH))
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
    sel = [x for x in PERTURB if x[4] in PARTS[part]]
    if part in ("b", "c"):
        k = next(i for i, x in enumerate(sel) if x[0] == C_FIRST)
        sel = sel[:k] if part == "b" else sel[k:]
    for name, old, new, why, kind in sel:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        text = src.replace(old, new)
        rc, out = compile_copy(work, name, text)
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
            continue
        if not any(ERR.match(x) for x in out.splitlines()):
            fails.append(f"{name}: failed without a located error: {out[:300]}")
            continue
        bad = misplaced(out, block_of(text, src.index(old), len(new)), kind)
        if bad:
            fails.append(f"{name}: failed, but not only at its comparison: " + "; ".join(bad)[:600])
    if fails:
        print(f"Adr65GKStatements negative control ({LABEL[part]}) FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65GKStatements negative control ({LABEL[part]}) passed ({len(HONEST)} positive, {len(sel)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
