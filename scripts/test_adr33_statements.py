"""Negative control for Test/Adr33Statements.lean (run: python3 scripts/test_adr33_statements.py).

`Test/Adr33Statements.lean` restates ADR 0033's signed-off statements proved so far verbatim (it
grows with each stage), each proved by the repository lemma of the same name, with `type_of%`
`rfl` and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr23_statements.py` (the lead,
2026-11-13: "Statements exactly as signed off, mirrored in a Test/*Statements.lean file so any drift
fails to compile"); the perturbation list grows with the statements. Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr33_statements-XXXXXXXX/ (rule 8), removed
when the run passes and kept for inspection when it fails.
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
SRC = ROOT / "Test" / "Adr33Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("S1 without its certificate hypothesis",
     "(c : ZCert) (h : checkIrrZ m c = true) :\n    Irreducible (CPolynomial.toPoly m)",
     "(c : ZCert) :\n    Irreducible (CPolynomial.toPoly m)",
     "a stronger, false statement (m = z² − 1)"),
    ("S1 with a weaker conclusion",
     "    Irreducible (CPolynomial.toPoly m) := by",
     "    (Irreducible (CPolynomial.toPoly m) ∨ True) := by",
     "a weaker statement than signed off"),
    ("S1 with c implicit",
     "theorem irreducible_of_checkIrrZ (m : PQ) (c : ZCert)",
     "theorem irreducible_of_checkIrrZ (m : PQ) {c : ZCert}",
     "a binder kind (only #same_binders catches it)"),
    ("S1a without hint",
     "    (hint : (scaled m D).all (·.den == 1) = true)\n",
     "",
     "a stronger statement (with a non-integral scaling, `num` drops denominators)"),
    ("S1a without hred",
     "    (hred : ¬ Irreducible (CPolynomial.toPoly m)) (h1 : 1 ≤ m.natDegree) :",
     "    (h1 : 1 ≤ m.natDegree) :",
     "a stronger, false statement (m = z irreducible)"),
    ("S1a without the second factor's positive degree",
     " ∧\n      0 < g.natDegree ∧ 0 < h.natDegree := by",
     " ∧\n      0 < g.natDegree := by",
     "a weaker statement than signed off"),
    ("S1a with D implicit",
     "theorem exists_int_factor (m : PQ) (D : ℕ)",
     "theorem exists_int_factor (m : PQ) {D : ℕ}",
     "a binder kind (only #same_binders catches it)"),
    ("S1b without the checked factorization",
     "    (h : checkModFac fz c = some ds) {g h' : ℤ[X]}",
     "    {g h' : ℤ[X]}",
     "a stronger, false statement (an arbitrary pattern ds)"),
    ("S1b without hg",
     "{g h' : ℤ[X]} (hg : g.Monic) (hh : h'.Monic)\n    (hgh : g * h' = toPolyZ fz) : g.natDegree",
     "{g h' : ℤ[X]} (hh : h'.Monic)\n    (hgh : g * h' = toPolyZ fz) : g.natDegree",
     "a different statement than signed off (no longer the repository's)"),
    ("S1b with c explicit",
     "theorem natDegree_mem_subSums {fz : List ℤ} {c : ModFac}",
     "theorem natDegree_mem_subSums {fz : List ℤ} (c : ModFac)",
     "a binder kind (only #same_binders catches it)"),
    ("S1c without hc1",
     "(hmul : A * B = A' * B') (hc1 : IsCoprime A' B) (hc2",
     "(hmul : A * B = A' * B') (hc2",
     "a stronger, false statement (over ℚ: A = X, A' = X(X+2), B = (X+1)(X+2), B' = X+1)"),
    ("S1c with hA strict-implicit",
     "theorem hensel_unique {A A' B B' : R[X]} (hA : A.Monic)",
     "theorem hensel_unique {A A' B B' : R[X]} ⦃hA : A.Monic⦄",
     "a binder kind (only #same_binders catches it)"),
    ("S1d without the nilpotent kernel",
     "    (hker : ∀ x, φ x = 0 → IsNilpotent x) {a b : R}",
     "    {a b : R}",
     "a stronger, false statement (ℤ → ℤ/2, a = b = 3)"),
    ("S1d with a, b explicit",
     "{a b : R} (h : IsCoprime (φ a) (φ b))",
     "(a b : R) (h : IsCoprime (φ a) (φ b))",
     "a binder kind (only #same_binders catches it)"),
    ("S1e without h monic",
     "theorem mignotte_int {f g h : ℤ[X]} (hh : h.Monic) (hgh",
     "theorem mignotte_int {f g h : ℤ[X]} (hgh",
     "a stronger, false statement (h = 0, f = 0)"),
    ("S1e with i implicit",
     "(hgh : g * h = f) (i : ℕ) :",
     "(hgh : g * h = f) {i : ℕ} :",
     "a binder kind (only #same_binders catches it)"),
    ("S1f without checkLift",
     "    (h : checkLift fz n allowed pc k lifts = true) (hn",
     "    (hn",
     "a stronger, false statement (arbitrary lifts)"),
    ("S1f without 2 * deg g ≤ n",
     "(hgh : g * h' = toPolyZ fz)\n    (hdeg : 2 * g.natDegree ≤ n) :",
     "(hgh : g * h' = toPolyZ fz) :",
     "a stronger statement (Mignotte's bound covers deg g ≤ n/2 only)"),
    ("S1f without hn",
     " (hn : n = (toPolyZ fz).natDegree)\n",
     "\n",
     "a stronger statement (n unrelated to f)"),
    ("S1f without the degree sum",
     " = g ∧\n      (S.map fun j => ((lifts.map (polyZ (pc.p ^ k))).map (·.natDegree)).getD j 0).sum =\n        g.natDegree := by",
     " = g := by",
     "a weaker statement than signed off"),
    ("S1f without the sublist",
     "∃ (S : List ℕ) (_ : S.Sublist (List.range lifts.length)) (_ : Fact",
     "∃ (S : List ℕ) (_ : Fact",
     "a weaker statement than signed off"),
    ("S1f with lifts explicit",
     "    {lifts : List (List ℤ)} {ds : List ℕ} (hpc",
     "    (lifts : List (List ℤ)) {ds : List ℕ} (hpc",
     "a binder kind (only #same_binders catches it)"),
    ("S1g as one direction",
     "    (remMonic f g).all (· == 0) = true ↔ toPolyZ g ∣ toPolyZ f := by",
     "    (remMonic f g).all (· == 0) = true → toPolyZ g ∣ toPolyZ f := by",
     "a weaker statement than signed off"),
    ("S1g without g monic",
     "theorem remMonic_eq_zero_iff (f g : List ℤ) (hg : g.getLast? = some 1) :",
     "theorem remMonic_eq_zero_iff (f g : List ℤ) :",
     "a stronger statement (remMonic treats g's last entry as 1)"),
    ("S1g with g implicit",
     "theorem remMonic_eq_zero_iff (f g : List ℤ)",
     "theorem remMonic_eq_zero_iff (f : List ℤ) {g : List ℤ}",
     "a binder kind (only #same_binders catches it)"),
    ("S3a without h",
     "(z : Option Risch.NumField.ZCert)\n    (h : checkIrrQZ g c z = true) : Irreducible",
     "(z : Option Risch.NumField.ZCert) :\n    Irreducible",
     "a stronger, false statement (g = y² − 1)"),
    ("S3a with a weaker conclusion",
     "Irreducible (CompPoly.CPolynomial.toPoly g) := by",
     "(Irreducible (CompPoly.CPolynomial.toPoly g) ∨ True) := by",
     "a weaker statement than signed off"),
    ("S3a with z implicit",
     "(c : IrrCert) (z : Option Risch.NumField.ZCert)\n",
     "(c : IrrCert) {z : Option Risch.NumField.ZCert}\n",
     "a binder kind (only #same_binders catches it)"),
    ("S3b for any ZCert",
     "theorem checkIrrQZ_none (g : PQ) (c : IrrCert) : checkIrrQZ g c none = checkIrrQ g c := by",
     "theorem checkIrrQZ_none (g : PQ) (c : IrrCert) (z : Option Risch.NumField.ZCert) :\n    checkIrrQZ g c z = checkIrrQ g c := by",
     "a stronger, false statement (a ZCert-only certificate)"),
    ("S3b with g implicit",
     "theorem checkIrrQZ_none (g : PQ)",
     "theorem checkIrrQZ_none {g : PQ}",
     "a binder kind (only #same_binders catches it)"),
    ("S3c without the place check",
     "(w : PlaceW)\n    (h : checkPlace C B π w = true) :\n",
     "(w : PlaceW) :\n",
     "a stronger, false statement (an arbitrary witness)"),
    ("S3c with π only",
     "    Irreducible (CompPoly.CPolynomial.toPoly π) ∧ Irreducible (CompPoly.CPolynomial.toPoly w.μ) := by",
     "    Irreducible (CompPoly.CPolynomial.toPoly π) := by",
     "a weaker statement than signed off"),
    ("S3c with μ only",
     "    Irreducible (CompPoly.CPolynomial.toPoly π) ∧ Irreducible (CompPoly.CPolynomial.toPoly w.μ) := by",
     "    Irreducible (CompPoly.CPolynomial.toPoly w.μ) := by",
     "a weaker statement than signed off"),
    ("S3c with w implicit",
     "theorem checkPlace_irr (C : Curve) (B : OrderBasis) (π : PQ) (w : PlaceW)",
     "theorem checkPlace_irr (C : Curve) (B : OrderBasis) (π : PQ) {w : PlaceW}",
     "a binder kind (only #same_binders catches it)"),
    ("E3 with x implicit",
     "theorem inv_eq_NFinv (x : NF P)",
     "theorem inv_eq_NFinv {x : NF P}",
     "a binder kind (only #same_binders catches it)"),
    ("E4 ratCast with a weaker conclusion",
     "(q : NF P) = NF.ofRat q := by",
     "((q : NF P) = NF.ofRat q ∨ True) := by",
     "a weaker statement than signed off"),
    ("E4 ratCast with q implicit",
     "theorem ratCast_eq_ofRat [Fact (Irreducible P.poly)] (q : ℚ)",
     "theorem ratCast_eq_ofRat [Fact (Irreducible P.poly)] {q : ℚ}",
     "a binder kind (only #same_binders catches it)"),
    ("E4 qsmul with x implicit",
     "theorem qsmul_eq_NFqsmul [Fact (Irreducible P.poly)] (q : ℚ) (x : NF P)",
     "theorem qsmul_eq_NFqsmul [Fact (Irreducible P.poly)] (q : ℚ) {x : NF P}",
     "a binder kind (only #same_binders catches it)"),
    ("S2a without h",
     "(c : ZCert)\n    (h : checkIrrZ m c = true) : Fact",
     "(c : ZCert) : Fact",
     "a stronger, false statement (m = z² − 1)"),
    ("S2a with hd implicit",
     "theorem fact_irreducible_of_checkIrrZ (m : PQ) (hd : 2 ≤ m.natDegree)",
     "theorem fact_irreducible_of_checkIrrZ (m : PQ) {hd : 2 ≤ m.natDegree}",
     "a binder kind (only #same_binders catches it)"),
    ("S2b with Fact (v1)",
     "theorem eq_inv_of_checkInv {x y : NF P}",
     "theorem eq_inv_of_checkInv [Fact (Irreducible P.poly)] {x y : NF P}",
     "a weaker statement (v1's, before review L-1)"),
    ("S2b without h",
     "theorem eq_inv_of_checkInv {x y : NF P} (h : checkInv x y = true) :\n    y = x⁻¹",
     "theorem eq_inv_of_checkInv {x y : NF P} :\n    y = x⁻¹",
     "a stronger, false statement (x = 1, y = 0)"),
    ("S2c with a weaker conclusion",
     ".IsRoot (σ NF.gen) := by",
     ".IsRoot (σ NF.gen) ∨ True := by",
     "a weaker statement than signed off"),
    ("S2c with σ implicit",
     "theorem isRoot_emb (σ : NF P →+* ℂ)",
     "theorem isRoot_emb {σ : NF P →+* ℂ}",
     "a binder kind (only #same_binders catches it)"),
    ("S2d with ∃ for ∃!",
     "    ∃! σ : NF P →+* ℂ, σ NF.gen = r := by",
     "    ∃ σ : NF P →+* ℂ, σ NF.gen = r := by",
     "a weaker statement than signed off"),
    ("S2d without hr",
     "theorem existsUnique_emb {r : ℂ} (hr : (P.poly.map (algebraMap ℚ ℂ)).IsRoot r) :",
     "theorem existsUnique_emb {r : ℂ} :",
     "a stronger, false statement (r not a root)"),
    ("S2d with r explicit",
     "theorem existsUnique_emb {r : ℂ}",
     "theorem existsUnique_emb (r : ℂ)",
     "a binder kind (only #same_binders catches it)"),
    ("S2e without its Fact",
     "theorem card_emb [hP : Fact (Irreducible P.poly)] :",
     "theorem card_emb :",
     "a stronger, false statement (m = z²: one embedding, d = 2)"),
    ("S2e with d + 1",
     "Nat.card (NF P →+* ℂ) = P.d := by",
     "Nat.card (NF P →+* ℂ) = P.d + 1 := by",
     "a different, false statement"),
    ("S2e with the Fact explicit",
     "theorem card_emb [hP : Fact (Irreducible P.poly)] :",
     "theorem card_emb (hP : Fact (Irreducible P.poly)) :",
     "a binder kind (only #same_binders catches it)"),
    ("S2f with Fact (v1)",
     "theorem deriv_algebraMap_eq_zero {L : Type}",
     "theorem deriv_algebraMap_eq_zero [Fact (Irreducible P.poly)] {L : Type}",
     "a weaker statement (v1's, before review L-1)"),
    ("S2f without CharZero",
     "[Field L] [CharZero L]\n    [Differential L]",
     "[Field L]\n    [Differential L]",
     "a different statement than signed off (NF P contains ℚ, so it may stay true)"),
    ("S2f with a implicit",
     "(φ : NF P →+* L) (a : NF P) : (φ a)′ = 0",
     "(φ : NF P →+* L) {a : NF P} : (φ a)′ = 0",
     "a binder kind (only #same_binders catches it)"),
    ("E4 instField without its Fact",
     "def NF.instField [Fact (Irreducible P.poly)] : Field (NF P) :=",
     "def NF.instField : Field (NF P) :=",
     "a stronger, false statement (m = z²: not a field)"),
    ("E4 instField as a CommRing",
     "def NF.instField [Fact (Irreducible P.poly)] : Field (NF P) :=",
     "def NF.instField [Fact (Irreducible P.poly)] : CommRing (NF P) :=",
     "a weaker statement than signed off"),
    ("E4 charZero without its Fact",
     "theorem NF.charZero [Fact (Irreducible P.poly)] : CharZero (NF P) :=",
     "theorem NF.charZero : CharZero (NF P) :=",
     "a different statement than signed off (NF P contains ℚ, so it may stay true)"),
    ("isAlgebraic without its Fact",
     "theorem NF.isAlgebraic [Fact (Irreducible P.poly)] : Algebra.IsAlgebraic",
     "theorem NF.isAlgebraic : Algebra.IsAlgebraic",
     "a different statement (no ℚ-algebra without the field)"),
    ("S2g with the Fact explicit",
     "def NF.constCoords [Fact (Irreducible P.poly)] : ConstCoords (NF P) :=",
     "def NF.constCoords (h : Fact (Irreducible P.poly)) : ConstCoords (NF P) :=",
     "a binder kind (only #same_binders catches it)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem irreducible_of_checkIrrZ (m', 'theorem  irreducible_of_checkIrrZ (m')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr33Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr33_statements-", dir=SCRATCH))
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
        print("Adr33Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr33Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
