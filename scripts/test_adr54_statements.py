"""Negative control for Test/Adr54Statements.lean (run: python3 scripts/test_adr54_statements.py).

`Test/Adr54Statements.lean` restates ADR 0054's signed-off statements built at stage M1⁰ (M1-S1–S3,
S4, S4c, S6, S7, S8, S13⁰, S14 as amended by amendment A item 3, S15, S16, S17, S20⁰, S21, S24,
S24s) and at M1c (M1-S5, amendment B's `fibreOf_π` and M1-S5c) and at M1e (M1-S13, S22 and S9 as amended by
amendment C, S11 with amendment D's definitions and lemmas, M1-D21's `embR_x`/`embR_y`, S18 as amended,
M1-D22's `DOver`, and M1-S19 with `resDivOf`'s signature) and at M1f (M1-S10s `ordRed_sound`, M1-S10
`ordRed_complete`, amendment E item 7's `ordFuel_bound`, with the bodies of item 6's `SepRed` and of
`ordFuel`, and R2 guards on `ordRed`) and at M1g-a (`integrateM1_integral`, `integrateM1_ne_refused`,
`completeOn_M1_of`, the run's bodies `solveRest`, `resBranch`, `integrateM1`, and R2 guards on
`integrateM1`) and at M1g-b (M1-S20 `completeOn_M1`, M1-S25 `principal_descent`, S25a `res_unseen`,
S25b `dplace_surj`, S25c `powB_integral_Ck`, S25d `integral_of_orders`, amendment F v3's texts) verbatim, each proved by the repository theorem of the same name, with `type_of%` `rfl` and
`#same_binders` comparisons; pins the signed-off definitions (M1-D1–D7, D15 as amended by item 4,
D18, D19, item 4's `red`) and the built run (M1-D20⁰) by copies of their bodies (`rfl`), the
structure `Service` by its constructor's type; and `#guard`s the run and the services (rule R2).
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass. On the
pattern of `scripts/test_adr52_statements.py` (its harness, unchanged); the perturbations include
the two texts amendment A found false (item 1's `s.fins = []` M1-S14; the unreduced M1-D15),
weaker statements than signed off, dropped hypotheses, a binder kind (only `#same_binders`
catches it), a change to each kind of definition pin among them the review's forgeries
(`superM1` without squarefreeness, M12; `checkPrinP` on default constants, M14), amendment B's
gap (`fibreOf_π` made vacuous; M1-S5c over the fibre's own polynomial), amendments C–D's false texts
(no `hlen`, no `precP`, the zero divisor `⟨[], []⟩`, S18 without `hp`), and flipped R2 guards. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr54_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails. At most `--jobs N` compiles at once (default 2).
"""

import argparse
import os
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)
from statement_perturb import perturb, sorry_for  # noqa: E402  (T5: only the pins judge a perturbed statement)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr54Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("M1-S14 checkLP_lcOf in amendment A item 1's wording (s.fins = [])",
     "theorem checkLP_lcOf (C : Curve) [Fact (Irreducible C.toPolyK)]\n"
     "    (hs : checkSuppP C ⟨[], fibreInfOf C⟩ = true) (mD : Mults)\n"
     "    (hm : checkMults ⟨[], fibreInfOf C⟩ mD = true) :\n"
     "    checkLP C ⟨[], fibreInfOf C⟩ mD (lcOf C ⟨[], fibreInfOf C⟩ mD) = true := by",
     "theorem checkLP_lcOf (C : Curve) [Fact (Irreducible C.toPolyK)] (s : WSupp)\n"
     "    (hs : checkSuppP C s = true) (hs0 : s.fins = []) (mD : Mults) (hm : checkMults s mD = true) :\n"
     "    checkLP C s mD (lcOf C s mD) = true := by",
     "false (amendment A item 3's counterexample, the precision-3 witness)"),
    ("M1-S20⁰ completeOn_M10 on S1",
     "theorem completeOn_M10 : CompleteOn S10 integrateM10 := by",
     "theorem completeOn_M10 : CompleteOn S1 integrateM10 := by",
     "another statement (false: residue inputs in S1 are refused)"),
    ("M1-S13⁰ resZero_iff one direction only",
     "    resZero inp = true ↔ ResidueFree inp := by",
     "    resZero inp = true → ResidueFree inp := by",
     "a weaker statement than signed off"),
    ("M1-S24s lin_sol_derivP without the checkLP hypothesis",
     "    (hL : checkLP inp.C (gcertOf inp).s mD (gcertOf inp).lc = true)\n",
     "",
     "a hypothesis dropped"),
    ("M1-S24 linOf_iff with Ck L implicit",
     "theorem linOf_iff {inp : AlgInput} (hS : S10 inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]",
     "theorem linOf_iff {inp : AlgInput} (hS : S10 inp) {Ck L : Type} [Field Ck] [IsAlgClosed Ck]",
     "a binder kind (only #same_binders catches it)"),
    ("M1-S7 checkHerm_hermOf without g.d ≠ 0",
     "(g : BElt) (hg : g.d ≠ 0) :", "(g : BElt) :",
     "a hypothesis dropped (false: g.d = 0)"),
    ("M1-S8 elementary_iff_of_residueFree without the residue hypothesis",
     " (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :",
     " (R : AlgReal inp Ck L) :",
     "a hypothesis dropped (false: log x-type integrands)"),
    ("M1-S3 valid_of_superM1 without den ≠ 0",
     "(h : superM1 inp.C = true) (hd : inp.den ≠ 0) :\n    inp.Valid",
     "(h : superM1 inp.C = true) :\n    inp.Valid",
     "a hypothesis dropped (false: den = 0)"),
    ("M1-S16 prinP_sound with another basis",
     "      PrincipalRel C D E (aElem C (powB C.n) s pc) := by",
     "      PrincipalRel C D E (aElem C (biInf C) s pc) := by",
     "another statement"),
    ("M1-D15 resZero unreduced (the text amendment A item 4 found false)",
     "  isMonoZ (resPolyQ (red inp)) && isMonoZ (resPoly (upper (red inp)))",
     "  isMonoZ (resPolyQ inp) && isMonoZ (resPoly (upper inp))",
     "the definition before amendment A item 4"),
    ("item 4 red without the reduction",
     "def red_C (inp : AlgInput) : AlgInput := { inp with num := yreduce inp.C.n inp.C.low inp.num }",
     "def red_C (inp : AlgInput) : AlgInput := inp",
     "another definition"),
    ("M1-D3⁰ S10 without den ≠ 0",
     "def S10_C (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ ResidueFree inp",
     "def S10_C (inp : AlgInput) : Prop := superM1 inp.C = true ∧ ResidueFree inp",
     "another scope"),
    ("M1-D1 superM1 without squarefreeness (M12)",
     "    | some T => sqfreeQ T\n    | none => false\nexample : @superM1_C",
     "    | some T => true\n    | none => false\nexample : @superM1_C",
     "another scope (the re-review's C_bad passes it)"),
    ("M1-D18a checkSuppP without superM1",
     "  superM1 C && checkC01 C (powB C.n) (mcPow C) && checkC01 C.atInf (biInf C) (mcInf C) &&",
     "  checkC01 C (powB C.n) (mcPow C) && checkC01 C.atInf (biInf C) (mcInf C) &&",
     "a weaker check (the re-review's L-1 forgery)"),
    ("M1-D18c checkPrinP on default constants (M14)",
     "  let mc := mcPow C\n",
     "  let mc : MaxCert := default\n",
     "a weaker check (review H-1's vacuous unit check)"),
    ("M1-D19 upper keeps y⁰",
     "def upper_C (inp : AlgInput) : AlgInput := { inp with num := 0 :: inp.num.drop 1 }",
     "def upper_C (inp : AlgInput) : AlgInput := inp",
     "another definition"),
    ("M1-D19 g0Val reads num₁",
     "  R.vx (inp.num.getD 0 0) / R.vx inp.den",
     "  R.vx (inp.num.getD 1 0) / R.vx inp.den",
     "another definition"),
    ("M1-D6 curveService with an accept-all check",
     "  check := checkEis\n",
     "  check := fun _ _ => true\n",
     "another service (its soundness fails too)"),
    ("M1-D4 Service without completeness",
     "    (∀ a, Scope a → check a (produce a) = true) → Service α W Scope Claim) := rfl",
     "    Service α W Scope Claim) := rfl",
     "another structure"),
    ("M1-D20⁰ integrateM10 without the residue refusal",
     "  else if resZero inp = false then .refused .outOfScope\n",
     "",
     "another run (its headline then fails: residue inputs answered)"),
    ("M1-S5 checkFibre_fibreOf without irreducibility",
     "    (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :\n"
     "    checkFibre C (powB C.n) (fibreOf F C π) = true := by",
     "    (hπ : π.leadingCoeff = 1) :\n"
     "    checkFibre C (powB C.n) (fibreOf F C π) = true := by",
     "a hypothesis dropped"),
    ("amendment B fibreOf_π made vacuous (the gap it closed)",
     "theorem fibreOf_π (F : FactorDeliverable) (C : Curve) (π : PQ) : (fibreOf F C π).π = π := by",
     "theorem fibreOf_π (F : FactorDeliverable) (C : Curve) (π : PQ) : (fibreOf F C π).π = (fibreOf F C π).π := by",
     "a weaker statement than signed off (true of a producer over another π)"),
    ("M1-S5c fibreOf_places over the fibre's own polynomial (fibre_complete_of_basis's form)",
     "      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧",
     "      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly (fibreOf F C π).π}) ∧",
     "the statement before amendment B's substitution"),
    ("M1-S5c fibreOf_places with the inertia degree unscaled",
     "        (P i).inertiaDeg (Polynomial ℚ) = ((fibreOf F C π).places.get i).μ.natDegree / π.natDegree) ∧",
     "        (P i).inertiaDeg (Polynomial ℚ) = ((fibreOf F C π).places.get i).μ.natDegree) ∧",
     "another statement (false over deg π ≥ 2)"),
    ("M1-S5c fibreOf_places without the exhaustion",
     "        (P i).inertiaDeg (Polynomial ℚ) = ((fibreOf F C π).places.get i).μ.natDegree / π.natDegree) ∧\n"
     "      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly π}) →\n"
     "        ∃ i, Q = P i := by",
     "        (P i).inertiaDeg (Polynomial ℚ) = ((fibreOf F C π).places.get i).μ.natDegree / π.natDegree) := by",
     "a weaker statement than signed off (places may be missing)"),
    ('M1-S11 prinOf_spec without precP (the precision flaw; fib3_no_pcert)',
     '    (hp : precP C s mD = true) :\n',
     '    :\n',
     'false (Test/Adr54Dex.lean: fib3_no_pcert)'),
    ("M1-S11 prinOf_spec with the first text's zero divisor",
     '(∀ pc, prinOf C s mD = some pc → checkPrinP C s mD (Mults.zeroOn s) pc = true) ∧',
     '(∀ pc, prinOf C s mD = some pc → checkPrinP C s mD ⟨[], []⟩ pc = true) ∧',
     'false (Test/Adr54Dex.lean: prinOf_spec_false)'),
    ("M1-S9 trager_super without hlen (amendment C's counterexample 2)",
     'theorem trager_super {inp : AlgInput} (hS : S1 inp) (hlen : inp.num.length ≤ inp.C.n)',
     'theorem trager_super {inp : AlgInput} (hS : S1 inp)',
     'false (Test/Adr54Cex.lean: trager_super_unreduced_false)'),
    ("M1-S22 res_upper_branch without hlen (amendment C's counterexample 1)",
     'theorem res_upper_branch {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)\n    (hlen : inp.num.length ≤ inp.C.n)\n',
     'theorem res_upper_branch {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)\n',
     'false (Test/Adr54Cex.lean: res_upper_branch_unreduced_false)'),
    ("M1-S18 dplace_over without hp (amendment C's counterexample 3)",
     '    (hp : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (embR R a)).order ≠ 0) :\n',
     '    :\n',
     'false (a place through a transcendental point; argued, amendment C item 3)'),
    ('M1-S13 resRational_iff one direction only',
     '    resRational inp = true ↔ RationalResidues inp := by',
     '    resRational inp = true → RationalResidues inp := by',
     'a weaker statement than signed off'),
    ('amendment D checkPrinP_prec concluding precP',
     '(h : checkPrinP C s mD (Mults.zeroOn s) pc = true) : precPFin s mD = true',
     '(h : checkPrinP C s mD (Mults.zeroOn s) pc = true) : precP C s mD = true',
     'another statement (the clause at infinity is not necessary)'),
    ('amendment D M1-S5ᴺ checkFibre_fibreOfN without 2 ≤ N',
     '(hirr : Irreducible (CPolynomial.toPoly π)) (N : ℕ) (hN : 2 ≤ N) :\n    checkFibre C (powB C.n) (fibreOfN F C π N) = true',
     '(hirr : Irreducible (CPolynomial.toPoly π)) (N : ℕ) :\n    checkFibre C (powB C.n) (fibreOfN F C π N) = true',
     'a hypothesis dropped'),
    ('amendment D wdivFun_fibreOfN without hfib (review M-2)',
     "    (hfib : ∀ fw ∈ s.fins, fw = fibreOf F C fw.π) (N' : ℕ) (hN : 2 ≤ N') (m : Mults) :",
     "    (N' : ℕ) (hN : 2 ≤ N') (m : Mults) :",
     'a hypothesis dropped'),
    ('amendment D fibreOf_eq at precision 3',
     'fibreOf F C π = fibreOfN F C π 2',
     'fibreOf F C π = fibreOfN F C π 3',
     'false'),
    ('L-1 embR_y read as R.x',
     '    embR R (yF inp.C) = R.y',
     '    embR R (yF inp.C) = R.x',
     'false'),
    ('amendment D precPInf with ≤',
     's.inf.places.all fun w => decide (w.e * C.infExp * (C.n - 1) < w.ys.length)',
     's.inf.places.all fun w => decide (w.e * C.infExp * (C.n - 1) ≤ w.ys.length)',
     'a definition pin changed'),
    ("amendment D precPFin without N-1's clause",
     '        clearExp fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)',
     '        True)',
     'a definition pin changed (N-1)'),
    ('amendment D clearExp rounding down',
     '(((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0',
     '((-wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0',
     'a definition pin changed'),
    ('amendment D Mults.smul by −k',
     'def Mults_smul_C (k : ℤ) (m : Mults) : Mults := Risch.G5.scaleM k m',
     'def Mults_smul_C (k : ℤ) (m : Mults) : Mults := Risch.G5.scaleM (-k) m',
     'a definition pin changed'),
    ('amendment D fibreOfN without its precision argument',
     '(FactorDeliverable → Curve → PQ → ℕ → FibreW)',
     '(FactorDeliverable → Curve → PQ → FibreW)',
     'the signature pin changed'),
    ('M1-D22 DOver with 0 ≤ k (vacuous at k = 0 for order-0 elements)',
     '  1 ≤ k ∧ ∀ (a : FF inp.C) (j : ℤ),',
     '  0 ≤ k ∧ ∀ (a : FF inp.C) (j : ℤ),',
     'a definition pin changed'),
    ("M1-S19 resDiv_spec without hlen (amendment C's counterexample 1)",
     'theorem resDiv_spec (F : FactorDeliverable) {inp : AlgInput} (hS : S1 inp)\n    (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)] :',
     'theorem resDiv_spec (F : FactorDeliverable) {inp : AlgInput} (hS : S1 inp)\n    [Fact (Irreducible inp.C.toPolyK)] :',
     'false on the unreduced input (amendment C, counterexample 1)'),
    ('M1-S19 resDiv_spec without 1 ≤ m (the vacuous m = 0)',
     '    1 ≤ (resDivOf F inp).1 ∧ checkSuppP inp.C (resDivOf F inp).2.1 = true ∧',
     '    checkSuppP inp.C (resDivOf F inp).2.1 = true ∧',
     "a weaker statement than signed off (amendment C's nondegeneracy)"),
    ('M1-S19 resDiv_spec without degW = 0',
     '    Risch.G5.degW (resDivOf F inp).2.1 (resDivOf F inp).2.2 = 0 ∧\n',
     '',
     "a weaker statement than signed off (amendment C's nondegeneracy)"),
    ('M1-S19 resDiv_spec without the index k',
     '        (k : Ck) * (wdivFun inp.C (resDivOf F inp).2.1 (resDivOf F inp).2.2 P : Ck) := by',
     '        (wdivFun inp.C (resDivOf F inp).2.1 (resDivOf F inp).2.2 P : Ck) := by',
     'another statement (false at a ramified reparametrization, k > 1)'),
    ('M1-D22 resDivOf without the factor deliverable',
     '(FactorDeliverable → AlgInput → ℕ × WSupp × Mults)',
     '(AlgInput → ℕ × WSupp × Mults)',
     'the signature pin changed'),
    ("R2 the fibre guard flipped",
     "#guard checkFibre C3 (powB 2) (Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF C3 (q [1, 0, 1]))",
     "#guard !checkFibre C3 (powB 2) (Risch.AlgC.M1.fibreOf Risch.AlgC.F2.factorSystemNF C3 (q [1, 0, 1]))",
     "a false guard"),
    ("R2 the notElementary guard flipped",
     "#guard match integrateM10 inpN with | .notElementary => true | _ => false",
     "#guard match integrateM10 inpN with | .integral _ => true | _ => false",
     "a false guard"),
    ("M1-S10s ordRed_sound without hsep (amendment E item 6)",
     "    (hsep : SepRed p s f)\n    (fuel N : ℕ) (hN : ordRed p C s m fuel = some N)",
     "    (fuel N : ℕ) (hN : ordRed p C s m fuel = some N)",
     "a hypothesis dropped"),
    ("M1-S10s ordRed_sound without degree 0",
     "    (hdeg : degW s m = 0)\n    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,\n"
     "      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)\n"
     "    (hsep : SepRed p s f)\n    (fuel N",
     "    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,\n"
     "      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)\n"
     "    (hsep : SepRed p s f)\n    (fuel N",
     "a hypothesis dropped (false: a divisor of nonzero degree)"),
    ("M1-S10s ordRed_sound with N·D̄ replaced by D̄ (review H-2's misreading)",
     "    1 ≤ N ∧ LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0 := by",
     "    1 ≤ N ∧ LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (redDiv (p := p) C f D) 0 := by",
     "another statement (false: the order-2 divisor (−1, 0) − ∞)"),
    ("M1-S10 ordRed_complete without the fuel bound",
     "    (fuel : ℕ) (hfuel : ordFuel p C.n f.natDegree ≤ fuel) :\n    ∃ N, ordRed p C s m fuel = some N := by",
     "    (fuel : ℕ) :\n    ∃ N, ordRed p C s m fuel = some N := by",
     "a hypothesis dropped (false: fuel 0)"),
    ("M1-S10 ordRed_complete without hint",
     "    (f : PQ) (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)\n"
     "    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)\n"
     "    (hdeg : degW s m = 0)\n    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,\n"
     "      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)\n",
     "    (f : PQ) (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)\n"
     "    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)\n"
     "    (hdeg : degW s m = 0)\n",
     "a hypothesis dropped"),
    ("item 7 ordFuel_bound without N ≤ ordFuel (torsion_of_frob's weaker form)",
     "    ∃ N : ℕ, 1 ≤ N ∧ N ≤ ordFuel p n F.natDegree ∧\n",
     "    ∃ N : ℕ, 1 ≤ N ∧\n",
     "a weaker statement than signed off"),
    ("item 7 ordFuel_bound without Frobenius stability",
     "    (hdeg : degK D = 0) (hfrob : ∀ P, D (frobPt p P) = D P)\n",
     "    (hdeg : degK D = 0)\n",
     "a hypothesis dropped (false: a non-torsion class over the algebraic closure)"),
    ("item 7 ordFuel_bound with K explicit",
     "theorem ordFuel_bound {K : Type*} [Field K]",
     "theorem ordFuel_bound (K : Type*) [Field K]",
     "a binder kind (only #same_binders catches it)"),
    ("item 6 SepRed with the pre-correction third clause (π̄ ∣ f̄ allowed collisions)",
     "  ∀ fw ∈ s.fins, CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f ∨\n"
     "    IsCoprime (redPoly (p := p) (CPolynomial.toPoly fw.π)) (redPoly (p := p) (CPolynomial.toPoly f))\n"
     "example : @SepRed_C",
     "  ∀ fw ∈ s.fins, redPoly (p := p) (CPolynomial.toPoly fw.π) ∣ redPoly (p := p) (CPolynomial.toPoly f) ∨\n"
     "    IsCoprime (redPoly (p := p) (CPolynomial.toPoly fw.π)) (redPoly (p := p) (CPolynomial.toPoly f))\n"
     "example : @SepRed_C",
     "another definition (the weak clause the lead's correction replaced)"),
    ("item 6 SepRed without separability",
     "  (∀ fw ∈ s.fins, polyInt p fw.π = true) ∧\n  (redPoly (p := p) (CPolynomial.toPoly (piProd s))).Separable ∧\n",
     "  (∀ fw ∈ s.fins, polyInt p fw.π = true) ∧\n",
     "another definition"),
    ("ordFuel without the + 1",
     "def ordFuel_C (p n d : ℕ) : ℕ := (n * (p ^ supGenus n d + 1) + n) ^ supGenus n d",
     "def ordFuel_C (p n d : ℕ) : ℕ := (n * p ^ supGenus n d + n) ^ supGenus n d",
     "another definition (a smaller bound than ordFuel_bound proves)"),
    ("R2 the ordRed order-2 guard read as order 1 (mutant M20's value)",
     "#guard ordRed 7 C3 sB ⟨[[1]], [-1]⟩ 20 == some 2",
     "#guard ordRed 7 C3 sB ⟨[[1]], [-1]⟩ 20 == some 1",
     "a flipped guard"),
    ("R2 the ordRed fuel guard flipped",
     "#guard ordRed 7 C3 sB ⟨[[1]], [-1]⟩ 1 == none",
     "#guard ordRed 7 C3 sB ⟨[[1]], [-1]⟩ 1 == some 1",
     "a flipped guard"),
    ("M1g-a integrateM1_ne_refused on S1 (inputs without a base point are refused)",
     "theorem integrateM1_ne_refused (inp : AlgInput) (hS1b : S1b inp) :",
     "theorem integrateM1_ne_refused (inp : AlgInput) (hS1b : S1 inp) :",
     "another statement (false: y² = x³ − 1 has no basePt)"),
    ("M1g-a completeOn_M1_of on S1",
     "    CompleteOn S1b integrateM1 :=",
     "    CompleteOn S1 integrateM1 :=",
     "another statement (false off S1b)"),
    ("M1g-a integrateM1_integral with inp implicit",
     "    [Differential L] [Algebra Ck L] [CharZero L] (inp : AlgInput) (a : AlgAntider)",
     "    [Differential L] [Algebra Ck L] [CharZero L] {inp : AlgInput} (a : AlgAntider)",
     "a binder kind (only #same_binders catches it)"),
    ("M1-D20 integrateM1 without the residue refusal",
     "    else if resRational inp = false then .refused .outOfScope\n    else if isMonoZ",
     "    else if isMonoZ",
     "another definition"),
    ("M1-D20 resBranch with the log coefficient 1/m",
     "          let a : ℚ := 1 / ((rd.1 : ℚ) * N)",
     "          let a : ℚ := 1 / (rd.1 : ℚ)",
     "another definition (residues not cancelled for N > 1)"),
    ("M1-D20 solveRest dropping the extra log terms",
     "        (antiDd (gcertOf J)) rc.v.num rc.v.den, ratLogs rc ++ extra⟩",
     "        (antiDd (gcertOf J)) rc.v.num rc.v.den, ratLogs rc⟩",
     "another definition (the residue branch's log term lost)"),
    ("R2 the residue-branch guard read as one log",
     "#guard logs? (integrateM1 ⟨C3, [q [3, 0, 0, 3], q [3]], q [0, 2, 0, 0, 2]⟩) == some 2",
     "#guard logs? (integrateM1 ⟨C3, [q [3, 0, 0, 3], q [3]], q [0, 2, 0, 0, 2]⟩) == some 1",
     "a flipped guard"),
    ("R2 the integrateM1 notElementary guard flipped",
     "#guard match integrateM1 inpN with | .notElementary => true | _ => false",
     "#guard match integrateM1 inpN with | .integral _ => true | _ => false",
     "a flipped guard"),
    ("R2 the case (c) notElementary guard flipped",
     "#guard match integrateM1 ⟨C3, [q [3, 0, 0, 3], q [3, 2]], q [0, 2, 0, 0, 2]⟩ with | .notElementary => true | _ => false",
     "#guard match integrateM1 ⟨C3, [q [3, 0, 0, 3], q [3, 2]], q [0, 2, 0, 0, 2]⟩ with | .integral _ => true | _ => false",
     "a flipped guard"),
    ("M1-S20 completeOn_M1 on S1",
     "theorem completeOn_M1 : CompleteOn S1b integrateM1 :=",
     "theorem completeOn_M1 : CompleteOn S1 integrateM1 :=",
     "another statement (false off S1b: refused without a base point)"),
    ("M1-S25 principal_descent without hunseen (amendment F v3's known survivor, as a statement)",
     "      (q.φ u).order = (e : ℤ) * D P)\n"
     "    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →\n"
     "      (q.φ u).order = 0) :\n"
     "    ∃ a : FF inp.C, PrincipalRel inp.C D 0 a :=\n"
     "  _root_.Risch.AlgC.M1.principal_descent hS Ck L R D f hf p hdeg u hu hord hunseen",
     "      (q.φ u).order = (e : ℤ) * D P) :\n"
     "    ∃ a : FF inp.C, PrincipalRel inp.C D 0 a :=\n"
     "  _root_.Risch.AlgC.M1.principal_descent hS Ck L R D f hf p hdeg u hu hord",
     "a hypothesis dropped (false: amendment F v3's M-2 argument)"),
    ("M1-S25 principal_descent without hdeg",
     "    (hdeg : degK (liftDiv (p := p) inp.C f D) = 0)\n    (u : L) (hu : u ≠ 0)\n    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e →\n      (q.φ u).order = (e : ℤ) * D P)\n    (hunseen",
     "    (u : L) (hu : u ≠ 0)\n    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e →\n      (q.φ u).order = (e : ℤ) * D P)\n    (hunseen",
     "a hypothesis dropped (false: hdeg_fails_Dinf's witness)"),
    ("M1-S25a res_unseen with Ck L implicit",
     "    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]\n"
     "    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (q : DPlace Ck L)\n",
     "    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]\n"
     "    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (q : DPlace Ck L)\n",
     "a binder kind (only #same_binders catches it)"),
    ("M1-S25b dplace_surj with index 1",
     "    ∃ (q : DPlace Ck L) (e : ℕ), DOver R q P e :=\n  _root_.Risch.AlgC.M1.dplace_surj hS Ck L R P",
     "    ∃ (q : DPlace Ck L), DOver R q P 1 :=\n  _root_.Risch.AlgC.M1.dplace_surj hS Ck L R P",
     "another statement (false at a ramified place)"),
    ("M1-S25c powB_integral_Ck without integrality",
     "    (hz : IsIntegral (Algebra.adjoin Ck {R.x}) z) :\n    ∃ b : Fin inp.C.n → Polynomial Ck,",
     "    :\n    ∃ b : Fin inp.C.n → Polynomial Ck,",
     "a hypothesis dropped (false: z = 1/x)"),
    ("M1-S25d integral_of_orders at every place (x's poles too)",
     "    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :\n    IsIntegral (Algebra.adjoin Ck {R.x}) z :=",
     "    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ z).order) :\n    IsIntegral (Algebra.adjoin Ck {R.x}) z :=",
     "another statement (the copy's hz no longer fits the repository's)"),
]

# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem resZero_iff (inp', 'theorem  resZero_iff (inp')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr54Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=2, help="compiles at once (default 2)")
    jobs = ap.parse_args().jobs
    if jobs < 1:
        ap.error("--jobs must be at least 1")
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr54_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    # every control as (kind, name, text, why); a pattern that does not occur once is a failure
    # found before any compile
    fails, todo = [], []
    for name, old, new in HONEST:
        if old is not None and src.count(old) != 1:
            fails.append((len(todo), f"{name}: pattern occurs {src.count(old)} times"))
            continue
        todo.append(("honest", name, src if old is None else src.replace(old, new), None))
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append((len(todo), f"{name}: pattern occurs {src.count(old)} times (the file changed?)"))
            continue
        todo.append(("perturb", name, perturb(src, old, new), why))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda c: compile_copy(work, c[1], c[2]), todo))
    for i, ((kind, name, _, why), (rc, out)) in enumerate(zip(todo, results)):
        if kind == "honest" and (rc != 0 or "error" in out):
            fails.append((i, f"{name}: expected to compile, got rc={rc}: {out[:300]}"))
        elif kind == "perturb" and rc == 0 and "error" not in out:
            fails.append((i, f"{name}: perturbed copy compiled ({why})"))
    fails = [f for _, f in sorted(fails, key=lambda x: x[0])]
    if fails:
        print("Adr54Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr54Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; {len(todo)} compiles, {jobs} at a time)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
