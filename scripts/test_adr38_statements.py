"""Negative control for Test/Adr38Statements.lean (run: python3 scripts/test_adr38_statements.py).

`Test/Adr38Statements.lean` restates ADR 0038's signed-off statements verbatim (G5-S1–S7, S10,
P3a–P3e, P4; G5-D8's cases by `rfl`; amendment C's C0-S1–S3, C4-S1, C4-S2; amendment D's D-S1, D-S2,
D-S3a–e; amendment E's E-S1–E-S5; amendment F's F-D1–F-D3 by `rfl` on copies and F-S1–F-S3; amendment G's G-S1–G-S6), each proved by the repository theorem of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md
rules 9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. On the pattern of `scripts/test_adr35_statements.py`; the
perturbations include a stronger statement that is still true (P4 without `hDA`, which `lemmaS5`'s
proof does not use: the check pins the signed-off text, not provability). Copies are compiled from
the repo root in a fresh per-run directory ~/scratch/test_adr38_statements-XXXXXXXX/ (rule 8),
removed when the run passes and kept for inspection when it fails.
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
SRC = ROOT / "Test" / "Adr38Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("G5-S1 without 1 ≤ N",
     "(N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ (Y : Divisor inp.C)",
     "(N : ℕ) :\n    ¬ ∃ (Y : Divisor inp.C)",
     "a stronger, false statement (N = 0: 0 = div 1)"),
    ("G5-S1 with amendment C reverted",
     "      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)",
     "      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS inp.s c.ext)",
     "the pre-amendment text (X read on inp.s's extension, not the replaced support)"),
    ("G5-S1 with c implicit",
     "theorem kprime5 (c : KCert5)",
     "theorem kprime5 {c : KCert5}",
     "a binder kind (only #same_binders catches it)"),
    ("G5-S3 over the extended support",
     "PessTorsion inp.C inp.s inp.D := by",
     "PessTorsion inp.C (extS inp.s c.ext) inp.D := by",
     "a different statement than signed off"),
    ("G5-S4 with m + 1",
     "⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by",
     "⇑E = (fun P => (c.m + 1 : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by",
     "a different, false statement"),
    ("G5-S5 with or",
     "¬ (checkK5 inp c = true ∧ checkTor5 inp t = true)",
     "¬ (checkK5 inp c = true ∨ checkTor5 inp t = true)",
     "a stronger, false statement"),
    ("G5-S7 without the noCertificate clause",
     "    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) ∧\n"
     "    (rischG5 prod inp b = .refused (.noCertificate b) ↔\n"
     "      inScope5 inp.C = true ∧ ∀ p ≤ b.maxP, stepG5 prod inp p = none) := by",
     "    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) := by",
     "a weaker statement than signed off"),
    ("G5-D1 inScope5 with the genus bound restored (amendment H, review L-2)",
     "  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ supGenus C.n f.natDegree\n  | none => false\n\nexample : @Adr38Check.DefsH.inScope5",
     "  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ supGenus C.n f.natDegree &&\n      supGenus C.n f.natDegree ≤ 4\n  | none => false\n\nexample : @Adr38Check.DefsH.inScope5",
     "another definition (the body pin fails)"),
    ("G5-S10 up to genus + 1",
     "∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →",
     "∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree + 1 →",
     "a stronger statement than signed off"),
    ("P3b with order k + 1",
     "    Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ)) ↔",
     "    Place.val C (.inl v) z ≤ WithZero.exp (-(k + 1 : ℤ)) ↔",
     "a different, false statement"),
    ("P3c with the exponent k",
     "        (k * (w.μ.natDegree / fw.π.natDegree)) * q := by",
     "        k * q := by",
     "a different statement than signed off"),
    ("P3d with the residue degrees dropped",
     "piHat fm.1.π ^ (wk.2 * ((wk.1.μ.natDegree / fm.1.π.natDegree : ℕ) : ℤ))",
     "piHat fm.1.π ^ wk.2",
     "a different, false statement"),
    ("P3e with e + 1",
     "      WithZero.exp (-(w.e : ℤ)) := by",
     "      WithZero.exp (-(w.e + 1 : ℤ)) := by",
     "a false statement"),
    ("P4 without hDA",
     "(hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E) (hDA : notDA c.E c.A = true)",
     "(hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E)",
     "a stronger statement than signed off (true: lemmaS5 does not use hDA; the text is pinned)"),
    ("P4 without the j ≥ 1 congruence",
     "        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) ∧\n"
     "      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZero c.p ((b j).coeff i) = true) := by",
     "        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) := by",
     "a weaker statement than signed off"),
    ("C0-S2 for unchecked replacements",
     "(hs : checkSupp C B mc Bi mci s = true) (hr : checkSupp C B mc Bi mci (repS s r) = true) :\n    wdivFun C (repS s r) m = wdivFun C s m := by",
     "(hs : checkSupp C B mc Bi mci s = true) :\n    wdivFun C (repS s r) m = wdivFun C s m := by",
     "a stronger, false statement (an unchecked replacement may name other places)"),
    ("C0-S3 with one more coefficient",
     "precAtLeast (repS s r) N₀ = true := by",
     "precAtLeast (repS s r) (N₀ + 1) = true := by",
     "a stronger statement than signed off (true; the text is pinned)"),
    ("C4-S1 without the mc.one hypothesis",
     "(hs : checkSupp C B mc Bi mci s = true) (hone : mc.one.length ≤ C.n) (mD mE : Mults)",
     "(hs : checkSupp C B mc Bi mci s = true) (mD mE : Mults)",
     "a false statement (OneLen.lean: a padded mc.one passes checkMax)"),
    ("C4-S2 with m + 1",
     "∃ t : TCert5, t.m = m ∧ checkTor5 inp t = true := by",
     "∃ t : TCert5, t.m = m + 1 ∧ checkTor5 inp t = true := by",
     "a different statement than signed off"),
    ("C0-S1 with the replacement and the old witness swapped",
     "PlaceIs C (ps.get k) P ↔ PlaceIs C (fw.places.get (Fin.cast hlen k)) P := by",
     "PlaceIs C (fw.places.get (Fin.cast hlen k)) P ↔ PlaceIs C (ps.get k) P := by",
     "an equivalent statement in different text (the check pins the text)"),
    ("D-S1 without goodRed5",
     "(gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)\n    (b : Fin C.n → Polynomial ℚ) (hb :",
     "(gw : GoodW) (hgcd : Nat.gcd C.n f.natDegree = 1)\n    (b : Fin C.n → Polynomial ℚ) (hb :",
     "a stronger, false statement (review M-2: y² = p·x³ + 1 reduces to a reducible curve)"),
    ("D-S1 summed over every point",
     "(_ : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P ∧ redPt P = Pb),",
     "(_ : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P),",
     "a different, false statement"),
    ("D-S2 bridge without gcd = 1",
     "(hgcd : Nat.gcd C.n f.natDegree = 1)\n    (v : Place C) (P : PtK 𝕂)",
     "(v : Place C) (P : PtK 𝕂)",
     "a stronger, false statement (y² = x⁴ + 1: ordK at ∞ is no one place's order)"),
    ("D-S2 bridge without the sign",
     "((-(WithZero.log (Risch.GC.Place.val C v z)) : ℤ) : WithTop ℤ)",
     "((WithZero.log (Risch.GC.Place.val C v z) : ℤ) : WithTop ℤ)",
     "a different, false statement"),
    ("D-S2 uniqueness without a nonzero order",
     "    (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0)\n    (h0 : ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P ≠ 0) :",
     "    (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0) :",
     "a stronger, false statement (review H-1: a transcendental point lies over no place)"),
    ("D-S2 transcendental lemma for algebraic points",
     "    (hξ : Transcendental ℚ ξ) (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0) :",
     "    (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0) :",
     "a stronger, false statement (x − ξ at (ξ, η))"),
    ("D-S3a with subtraction",
     "redDiv (p := p) C f (D + E) = redDiv (p := p) C f D + redDiv (p := p) C f E",
     "redDiv (p := p) C f (D + E) = redDiv (p := p) C f D - redDiv (p := p) C f E",
     "a false statement"),
    ("D-S3b with deg μ + 1",
     "{P | OverPl (p := p) C f (.inl v) P}.ncard = w.μ.natDegree",
     "{P | OverPl (p := p) C f (.inl v) P}.ncard = w.μ.natDegree + 1",
     "a false statement"),
    ("D-S3c without the places at infinity",
     "degK (redDiv (p := p) C f D) =\n      degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum",
     "degK (redDiv (p := p) C f D) =\n      degE s m",
     "a different, false statement"),
    ("D-S3d without p-integrality",
     "    (hx : pInt p xA = true) :\n    redDiv (p := p) C f (Finsupp.single A 1) =",
     "    :\n    redDiv (p := p) C f (Finsupp.single A 1) =",
     "a stronger, false statement (a non-integral x_A reduces to ∞)"),
    ("D-S3e with D and E swapped",
     "((redDiv (p := p) C f D Pb - redDiv (p := p) C f E Pb : ℤ) : WithTop ℤ)",
     "((redDiv (p := p) C f E Pb - redDiv (p := p) C f D Pb : ℤ) : WithTop ℤ)",
     "a different, false statement (the sign of div a)"),
    ("E-S1 without RatK",
     "    (D : PtK K →₀ ℤ) (hD : RatK k D) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap k K)) P)",
     "    (D : PtK K →₀ ℤ) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap k K)) P)",
     "a stronger, false statement (a non-rational point: the class needs all conjugates)"),
    ("E-S1 with deg D − g + 2",
     "degK D - (((n - 1) * (F.natDegree - 1) / 2 : ℕ) : ℤ) + 1 ≤ (r : ℤ) := by",
     "degK D - (((n - 1) * (F.natDegree - 1) / 2 : ℕ) : ℤ) + 2 ≤ (r : ℤ) := by",
     "a false statement (D = 0 on a curve of genus 0: ℓ = 1)"),
    ("E-S2 with E and D swapped",
     "IsReducedAlong C A E ∧ PrincipalRel C D (E + r • Finsupp.single A 1) a := by",
     "IsReducedAlong C A E ∧ PrincipalRel C (E + r • Finsupp.single A 1) D a := by",
     "a different statement (the sign of div a)"),
    ("E-S3 with σ implicit",
     "theorem ordK_map {K L : Type*} [Field K] [Field L] (σ : K →+* L)",
     "theorem ordK_map {K L : Type*} [Field K] [Field L] {σ : K →+* L}",
     "a binder kind (only #same_binders catches it)"),
    ("E-S3 without the image point",
     "ordK n (F.map σ) (fun i => (b i).map σ) (P.map (Prod.map σ σ)) = ordK n F b P := by",
     "ordK n (F.map σ) (fun i => (b i).map σ) none = ordK n F b P := by",
     "a false statement (orders at different points)"),
    ("E-S4 with Frobenius on both sides",
     "redDiv (p := p) C f D (frobPt p P) = redDiv (p := p) C f D P := by",
     "redDiv (p := p) C f D (frobPt p P) = redDiv (p := p) C f D (frobPt p (frobPt p P)) := by",
     "a different statement than signed off"),
    ("E-S4 with the monic conjunct restored",
     "      polyInt p w.μ = true ∧ polyInt p w.α = true ∧\n        polyInt p (lget w.ys 0) = true)\n    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (P : PtK 𝓀[𝕂]) :",
     "      w.μ.coeff w.μ.natDegree = 1 ∧ polyInt p w.μ = true ∧ polyInt p w.α = true ∧\n        polyInt p (lget w.ys 0) = true)\n    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (P : PtK 𝓀[𝕂]) :",
     "the v1 text (review L-4 dropped it; the v2 text is signed off)"),
    ("E-S5 with N = 0 allowed",
     "    ∃ N : ℕ, 1 ≤ N ∧\n      LinEqK C.n",
     "    ∃ N : ℕ, 0 ≤ N ∧\n      LinEqK C.n",
     "a vacuous statement (N = 0: 0 ∼ 0)"),
    ("E-S5 without the degree hypothesis",
     "    (hdeg : degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum = 0)\n    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :\n    ∃ N : ℕ, 1 ≤ N ∧",
     "    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :\n    ∃ N : ℕ, 1 ≤ N ∧",
     "a stronger, false statement (degree-1 divisors are not torsion)"),
    ('F-S1 without leftInvP',
     '    (hy : pUnit p yA = true) (d : ℕ) (hd : 1 ≤ d) (L : List (List ℚ))\n    (hL : leftInvP p L (taylorM n f xA yA d) d = true) (E : PtK 𝓀[𝕂] →₀ ℤ) (hE0 : 0 ≤ E)',
     '    (hy : pUnit p yA = true) (d : ℕ) (hd : 1 ≤ d) (L : List (List ℚ))\n    (E : PtK 𝓀[𝕂] →₀ ℤ) (hE0 : 0 ≤ E)',
     'a stronger, false statement (at a Weierstrass point ℓ(dĀ) ≥ 2)'),
    ('F-S1 without E ≥ 0',
     '(E : PtK 𝓀[𝕂] →₀ ℤ) (hE0 : 0 ≤ E)\n    (hlin : LinEqK n (redPoly',
     '(E : PtK 𝓀[𝕂] →₀ ℤ)\n    (hlin : LinEqK n (redPoly',
     'a stronger, false statement (E = dĀ + div(x − c))'),
    ("F-S2 without W's statement",
     "    (hW : nonWeier5 inp.C.n f xA yA = true)\n    (hWit : ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p inp.C.n f gw' = true →\n      pInt p xA = true → pUnit p yA = true →\n      WitnessExt (p := p) inp.C f inp.B inp.mc inp.Bi inp.mci xA yA) :\n    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by",
     '    (hW : nonWeier5 inp.C.n f xA yA = true) :\n    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by',
     "C5-S1 itself (milestone W's statement, not this milestone's)"),
    ('F-S2 without the Bézout pair',
     '    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)\n    (hscope : inScope5 inp.C = true)\n    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)\n    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true)\n    (hdeg : degW inp.s inp.D = 0)\n    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CompPoly.CPolynomial.toPoly f).eval xA)\n    (hW : nonWeier5 inp.C.n f xA yA = true)\n    (hWit',
     '    (gw : GoodW)\n    (hscope : inScope5 inp.C = true)\n    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)\n    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true)\n    (hdeg : degW inp.s inp.D = 0)\n    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CompPoly.CPolynomial.toPoly f).eval xA)\n    (hW : nonWeier5 inp.C.n f xA yA = true)\n    (hWit',
     'a stronger, false statement (a repeated factor: checkK5_false_of_common_factor)'),
    ('F-S3 with one code for every certificate',
     'theorem exists_surj_dec : ∃ dec : ℕ → Option (KCert5 ⊕ TCert5), ∀ c, ∃ k, dec k = some c := by',
     'theorem exists_surj_dec : ∃ dec : ℕ → Option (KCert5 ⊕ TCert5), ∃ k, ∀ c, dec k = some c := by',
     'a false statement'),
    ('F-D1 enumProd at any prime',
     '    | some (.inl c) => if c.p == p && checkK5 inp c then some (.inl c) else none',
     '    | some (.inl c) => if checkK5 inp c then some (.inl c) else none',
     'a different definition than signed off (mutant M1)'),
    ('F-D2 degW without infinity',
     '  degE s D + ((s.inf.places.zip D.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum',
     '  degE s D',
     'a different definition than signed off (mutant M6)'),
    ('F-D3 WitnessExt without inDisc',
     '      PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧\n      inDisc p xA yA (((extS (repS s r) ext).fins.getD i default).places.getD j default) = true) ∧',
     '      PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal) ∧',
     'a weaker W than signed off (mutant P5)'),
    ('F-D3 WitnessExt with some point over v (review Y10)',
     '    (∀ v ∈ V, ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) →',
     '    (∀ v ∈ V, ∃ P, OverPl (p := p) C f (.inl v) P ∧ redPt P = ptBar (p := p) xA yA) →',
     'a stronger, false W (review L-3)'),
    ('G-S1 without irreducibility',
     '    (hirr : Irreducible (CPolynomial.toPoly m)) :\n    ∃ c : Risch.NumField.ZCert, Risch.NumField.checkIrrZ m c = true := by',
     '    :\n    ∃ c : Risch.NumField.ZCert, Risch.NumField.checkIrrZ m c = true := by',
     'a stronger, false statement (z² would be certified; ctl_checkIrrZ_reducible)'),
    ('G-S2 without coprimality to f',
     '    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f))\n    (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))\n    (N₀ : ℕ) :\n    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length := by',
     '    (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))\n    (N₀ : ℕ) :\n    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length := by',
     'a stronger, false statement (branch places have e = n)'),
    ('G-S3 with places named at least once',
     '        ∃! i : Fin ws.length, PlaceIs C (ws.get i) v.asIdeal) :',
     '        ∃ i : Fin ws.length, PlaceIs C (ws.get i) v.asIdeal) :',
     'a stronger, false statement (a duplicate breaks Σ e·f = n)'),
    ('G-S3b with fresh separators (review Y3)',
     '    checkFibre C B ⟨fw.π, ws, fw.sep⟩ = true := by',
     '    ∃ sep, checkFibre C B ⟨fw.π, ws, sep⟩ = true := by',
     'a weaker statement than signed off (the replacement keeps fw.sep)'),
    ('G-S4 without the disc hypothesis',
     '    (hV : ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA)\n    (π : PQ) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))',
     '    (π : PQ) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))',
     'a stronger, false statement (the fibre-mate has no inDisc witness)'),
    ('G-S5 without y_A a unit',
     '      pInt p xA = true → pUnit p yA = true →\n      WitnessExt (p := p) C f B mc Bi mci xA yA := by',
     '      pInt p xA = true →\n      WitnessExt (p := p) C f B mc Bi mci xA yA := by',
     "a different statement than signed off (not F-S2's hWit)"),
    ('G-S6 without the Bézout pair',
     '    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)\n    (hscope : inScope5 inp.C = true)\n    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)\n    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (hdeg : degW inp.s inp.D = 0)\n    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA)\n    (hW : nonWeier5 inp.C.n f xA yA = true) :\n    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by\n  exact _root_.Risch.G5.rischG5_total_enum ',
     '    (gw : GoodW)\n    (hscope : inScope5 inp.C = true)\n    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)\n    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (hdeg : degW inp.s inp.D = 0)\n    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA)\n    (hW : nonWeier5 inp.C.n f xA yA = true) :\n    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by\n  exact _root_.Risch.G5.rischG5_total_enum ',
     'C5-S1 as amendment C recorded it, false for f with a repeated factor (checkK5_false_of_common_factor)'),
    ("G5-D8 with nonTorsion meaning True",
     "(G5Result.nonTorsion c).Holds inp = PessTorsion inp.C inp.s inp.D := rfl",
     "(G5Result.nonTorsion c).Holds inp = True := rfl",
     "a vacuous meaning (review M-2)"),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem rischG5_sound (prod', 'theorem  rischG5_sound (prod')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr38Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr38_statements-", dir=SCRATCH))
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
        print("Adr38Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr38Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
