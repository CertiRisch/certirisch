"""Negative control for Test/Adr69StatementsC.lean, and its path-test statement check (run: python3 scripts/test_adr69c_statements.py).

ADR 0069's statement checks for stages A6e-1, A6d-2, R2-H, R2-K, U4 and A6e-2, split from
`scripts/test_adr69_statements.py` (lead, 2026-12-17, ADR 0069 §29.13: every statement script well under 75% of its
step limit). The rows, pins and path pins moved unchanged; the code is `scripts/test_adr69b_statements.py`'s. Each
perturbed copy must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass (CLAUDE.md
rules 9, 9b). Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr69c_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails.

Stage A6e-1 (§18) adds pins of D-L, D-F, D-H and `FormB`, copies of its fifteen built statements and of the
`hnz` discharges and their corollaries, 9 controls, and path pins on `Test/Adr69A6e1.lean` and the three
A7 kernel files (`path_hyp_along`, `path_hypB_along`, `path_hypK_along`). A6e-E′/A6e-RE (§19.3, signed off
§19.5) add pins of `EAlong` and `RAlong`, copies of their twelve statements, 3 controls, and the path pins of
`path_hyp_e_along` and `kernel_condsOK`.

Stage U4 (§25, signed off §25.8) adds pins of R2-B's checker bodies (`moebP`, `checkPosB`, `checkNzB`,
`checkCondB`, `RiobooCertQB.toQ`, `checkRiobooQB`), copies of `evalR_moebP`, the soundness lemmas, R2Q-B, T-I
(three certificate kinds) and T-X, 5 controls, and path pins on `Test/Adr69U4.lean`.
Stage A6e-2 (§24, signed off §25.8) adds copies of A6e-2-F, -R, -T, 5 controls, and path pins on
`Test/Adr69A6e2.lean` and `Test/Kernel/Adr69A6e2T.lean`.

Stage R2-K (§23.3, signed off §23.7) adds pins of its checkers' bodies (the field layer `smul`, `kmul`,
`kpow`, `kEval`, `nonSq`, `toS`, `toCK`; `checkRootsK`, `partAK`, `partBK`, `checkRootWK`, `nonzeroPolysK`; the
certificates' projections and `checkRiobooK`/`KL`/`KH`), copies of `toCK_injective`, R2K-R, `svalK_ne_zero` and
R2K-I/L/H, 7 controls, and path pins on `Test/Adr69R2K.lean`.

Stage R2-H (§23.2, signed off §23.7) adds pins of its checkers' bodies (`shiftP`, `wsos`, `checkPosH`,
`halfLine`, `checkNzH`, `checkCondH`, `RiobooCertQH.toQ`, `checkRiobooQH`), copies of `evalR_shiftP`, the three
soundness lemmas and R2Q-H, 6 controls, and path pins on `Test/Adr69R2H.lean`.

Stage A6d-2 (§22.4–§22.5, signed off 2026-12-16; amended with `hbr`, §22.11) adds pins of `radDeg`, D-HXA
`HypAlongX`, D-FX0 `yX`/`termsX` and D-FX (six forms), copies of its thirteen statements (A6d-2-P, A6d-2a and
A6d-2b at all six entry points), 6 controls (among them A6d-2-P without `hbr`, the §22.11 counterexample), and
path pins on `Test/Adr69A6d2.lean` (the non-vacuity pair) and the two kernel files `Test/Kernel/Adr69A6d2.lean`,
`Test/Kernel/Adr69A6d2Hyp.lean` (`path_hypK`, `path_hypB`, `path_hyp` and their kernel checks).

**The path-test statement check.** `path_check` asserts that each pinned statement and `#guard` occurs verbatim,
exactly once, in its file. Its negative controls: `hypAlong_zero_false` renamed (`Test/Adr69A6e1.lean`), `conds_e`'s
list changed (`Test/Adr69A6e2.lean`), and an R2-H `#guard` dropped (`Test/Adr69R2H.lean`), must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr69StatementsC.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('A6e-C without the order clause (false: exclLF_zero_term, T = [(1, 0)], g = V = 0: hid holds, Z = J is not discrete)',
     'logForm_along', '(hU : ∀ cu ∈ T, ∀ t ∈ J, MeromorphicAt cu.2 t ∧ meromorphicOrderAt cu.2 t ≠ ⊤)',
     '(hU : ∀ cu ∈ T, ∀ t ∈ J, MeromorphicAt cu.2 t)', 'a false statement'),
    ('A6e-C with the lattice ⊥ (false: g = 0, T = [(1, id), (−1, id)] on ℝ; ℓ₁ = ℓ₂ + 2πi left of 0, ℓ₁ = ℓ₂ right of it: the change is 2πi)',
     'logForm_along', '(F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T :=\n', '(F t₁ - antiLF V T ℓ t₁) ∈ (⊥ : AddSubgroup ℂ) :=\n',
     'a false statement'),
    ('A6e-C at excluded points too (false: ℓ is free on Z, so F − antiLF takes any value at t ∈ Z)', 'logForm_along',
     '∀ t₁ ∈ J \\ Z, ∀ t₂ ∈ J \\ Z,\n            (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T :=\n',
     '∀ t₁ ∈ J, ∀ t₂ ∈ J,\n            (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T :=\n', 'a false statement'),
    ('exclLF pin without the zero clause', None,
     '{t ∈ J | ¬ AnalyticAt ℂ V t ∨ ∃ cu ∈ T, ¬ AnalyticAt ℂ cu.2 t ∨ cu.2 t = 0} := rfl',
     '{t ∈ J | ¬ AnalyticAt ℂ V t ∨ ∃ cu ∈ T, ¬ AnalyticAt ℂ cu.2 t} := rfl', 'a different body'),
    ('jumpLF pin without 2πi', None, 'AddSubgroup.closure {w | ∃ cu ∈ T, w = 2 * Real.pi * Complex.I * cu.1} := rfl',
     'AddSubgroup.closure {w | ∃ cu ∈ T, w = cu.1} := rfl', 'a different body'),
    ('HypAlong pin with Y² = −P', None, 'AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ 2 = lvlFn P z := rfl',
     'AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ 2 = -lvlFn P z := rfl', 'a different body'),
    ('hypBTerms pin with both pair coefficients +c', None,
     '       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * Y z)] := ⟨rfl, rfl⟩',
     '       (((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * Y z)] := ⟨rfl, rfl⟩', 'a different body'),
    ('FormB pin without the discreteness clause', None,
     '      ((∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧\n      ∃ F : ℝ → ℂ,', '      (∃ F : ℝ → ℂ,', 'a different body'),
    ('A6e-K with σ implicit', 'hypK_along', '(σ : QF d →+* ℂ) {J : Set ℝ}', '{σ : QF d →+* ℂ} {J : Set ℝ}',
     'a binder change'),
    ('EAlong pin with pointwise equality (the withdrawn over-claim, §19.5)', None,
     '      hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ) := rfl',
     '      hypSrcFn inp Y =ᶠ[𝓝 (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ) := rfl', 'a different body'),
    ('RAlong pin without the real-value clause', None,
     '    RAlong inp e J VT = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧\n',
     '    RAlong inp e J VT = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧\n', 'a different body'),
    ('A6e-RE (HypK) with σ implicit', 'hypK_e_formB', '(σ : QF o.d →+* ℂ) {J : Set ℝ}', '{σ : QF o.d →+* ℂ} {J : Set ℝ}',
     'a binder change'),
    ('HypAlongX pin with the square identity on a full neighbourhood (tan is undefined at a chart point)', None,
     '      ∀ᶠ z in 𝓝[≠] (x : ℂ), W z ^ 2 = Complex.cos (q * z / 2) ^ radDeg P * lvlFn P (tauq q z) := rfl',
     '      ∀ᶠ z in 𝓝 (x : ℂ), W z ^ 2 = Complex.cos (q * z / 2) ^ radDeg P * lvlFn P (tauq q z) := rfl',
     'a different body'),
    ('yX pin dividing by cos^{deg P} (not its half)', None,
     '    yX q P W z = W z / Complex.cos (q * z / 2) ^ (radDeg P / 2) := rfl',
     '    yX q P W z = W z / Complex.cos (q * z / 2) ^ radDeg P := rfl', 'a different body'),
    ('termsX pin reading the terms in t (no tauq)', None,
     'termsX q T = T.map fun cu => (cu.1, cu.2 ∘ tauq q) := rfl', 'termsX q T = T.map fun cu => (cu.1, cu.2) := rfl',
     'a different body'),
    ('A6d-2-P without hbr (false: the §22.11 counterexample, Cos[x]^3*Sqrt[Sin[x]] at x = 1 with L = Log + 2πi on the radicand)',
     'trig_pullback_gen', '\n    (hbr : ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0)', '', 'a false statement'),
    ('A6d-2a-B with I explicit', 'trig_hypB_formB', '{I : Set ℝ}', '(I : Set ℝ)', 'a binder change'),
    ('A6d-2b-K with σ implicit', 'trig_hypK_formBX', '(σ : QF o.d →+* ℂ) (hEven', '{σ : QF o.d →+* ℂ} (hEven',
     'a binder change'),
    ('checkPosH pin without 0 < c (accepts F2: (x − 2)² on (1, ∞), zero at 2)', None,
     '    (decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&',
     '    (decide (0 ≤ w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&',
     'a different body'),
    ('checkPosH pin without the σ₁ signs (accepts F3: s² − s + 1/8)', None,
     '    (decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&',
     '    (decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) &&', 'a different body'),
    ('shiftP pin shifting the wrong way for up (accepts F4: the side flipped)', None,
     '    (CompPoly.CPolynomial.C b + (if up then CompPoly.CPolynomial.X else -CompPoly.CPolynomial.X)) p := rfl',
     '    (CompPoly.CPolynomial.C b + (if up then -CompPoly.CPolynomial.X else CompPoly.CPolynomial.X)) p := rfl',
     'a different body'),
    ('checkCondH pin accepting a negated witness for logArg (accepts F5)', None,
     '    match polyOf a with | some p => !w.neg && checkPosH p b up w.w | none => false := rfl',
     '    match polyOf a with | some p => checkNzH p b up w | none => false := rfl', 'a different body'),
    ('R2Q-H on the closed half-line (false: 1/(x² − 1) with b = 1, where its condition x² − 1 ≠ 0 fails)',
     'integrateExpr_halfQ', '    let J := halfLine cert.b cert.up',
     '    let J := if cert.up then Set.Ici (cert.b : ℝ) else Set.Iic (cert.b : ℝ)', 'a false statement'),
    ('checkPosH_sound with up implicit', 'checkPosH_sound', '{up : Bool}', '(up : Bool)', 'a binder change'),
    ('nonSq pin without the square test (accepts K1: d = 4, the root 2 of (z − 1)(z − 2) lost)', None,
     '      decide (0 < d) && !decide (Rat.sqrt d * Rat.sqrt d = d)) := rfl', '      decide (0 < d)) := rfl', 'a different body'),
    ('nonSq pin without 0 < d (accepts K2: d = −1/8)', None,
     '      decide (0 < d) && !decide (Rat.sqrt d * Rat.sqrt d = d)) := rfl',
     '      !decide (Rat.sqrt d * Rat.sqrt d = d)) := rfl', 'a different body'),
    ('checkRootsK pin without Nodup (accepts K3: a root listed twice)', None,
     '      nonSq d && decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => kEval d R u == ((0, 0), (0, 0))) := rfl',
     '      nonSq d && rts.length == R.natDegree && rts.all fun u => kEval d R u == ((0, 0), (0, 0))) := rfl',
     'a different body'),
    ('kmul pin with i² = +1', None,
     '      (smul d u.1 v.1 - smul d u.2 v.2, smul d u.1 v.2 + smul d u.2 v.1)) := rfl',
     '      (smul d u.1 v.1 + smul d u.2 v.2, smul d u.1 v.2 + smul d u.2 v.1)) := rfl', 'a different body'),
    ('nonzeroPolysK pin checking only A\'s norm for a non-real root',
     None,
     '          else qnorm d (qmul d (partAK d w.qs r) (partAK d w.qs r) + qmul d (partBK d w.qs r) (partBK d w.qs r))) := rfl',
     '          else qnorm d (partAK d w.qs r)) := rfl', 'a different body'),
    ('R2K-I with the endpoints swapped on the right (false on certK81: ∫₋₁¹ eˣ/(e²ˣ + 1) > 0)',
     'integrateExpr_definiteK',
     ['(gFn e o.vals cert.gen x)) b -\n', '(gFn e o.vals cert.gen x)) a :=\n'],
     ['(gFn e o.vals cert.gen x)) a -\n', '(gFn e o.vals cert.gen x)) b :=\n'], 'a false statement'),
    ('toCK_injective with h implicit', 'toCK_injective', '(h : nonSq d = true)', '{h : nonSq d = true}', 'a binder change'),
    ('checkPosB pin without b₁ < b₂ (accepts the forgery b₁ = b₂ of Test/Adr69U4.lean)', None,
     '      decide (b1 < b2) && checkPosH (moebP p b1 b2) 0 true w) := rfl',
     '      checkPosH (moebP p b1 b2) 0 true w) := rfl', 'a different body'),
    ('moebP pin with (1 + u)^k in place of (1 + u)^{deg p − k}', None,
     '        (CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X) ^ (p.natDegree - k)).sum) := rfl',
     '        (CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X) ^ k).sum) := rfl', 'a different body'),
    ('T-I (whole-line certificate) without the chart-point hypothesis (false: 1/(2 + cos x) with the flagship certificate certCos on (0, 2π): H(tan(x/2)) jumps by −2π/√3 at π)',
     'trig_cell_lineQ', '\n    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)', '', 'a false statement'),
    ('T-X with Lm subtracted on the left (false: 1/(2 + cos x), whose Lp − Lm = 2π/√3 ≠ 0, makes F discontinuous at the chart point)',
     'trig_chart_cross', "Hp (Real.tan (p.q * x / 2)) - Lp", "Hp (Real.tan (p.q * x / 2)) - Lm", 'a false statement'),
    ('checkPosB_sound with w explicit', 'checkPosB_sound', '{w : PosWH}', '(w : PosWH)', 'a binder change'),
    ('A6e-2-T without hbr (a different statement: the principal-branch hypothesis of §22.11 dropped; its truth is '
     'not claimed, the type check refuses it)', 'trig_g0_cross',
     '\n    (hbr : ∀ x ∈ J, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0)', '', 'a different statement'),
    ('A6e-2-T without hcos (a different statement: chart points allowed in J; D3 (a) signed only between them)',
     'trig_g0_cross', '\n    (hcos : ∀ x ∈ J, Real.cos (p.q * x / 2) ≠ 0)', '', 'a different statement'),
    ('A6e-2-R with the integrand negated (false: for log(x)/sqrt(x) on (0, inf), Test/Adr69A6e2.lean, F = realForm off '
     'a discrete set has derivative Re e there, so Re e = -Re e, but log(x)/sqrt(x) is not 0 at x = 4)',
     'g0_cross_of_hyps', 'HasDerivAt F (cvalL L (toK e) t).re t', 'HasDerivAt F (-(cvalL L (toK e) t).re) t',
     'a false statement'),
    ('A6e-2-F without KHypsK (false: J = {0} for log(x)/sqrt(x) with Lprin, whose reading Log z / exp(Log z / 2) is not '
     'analytic at 0)', 'g0_family_exists', '\n    (hkh : ∀ x ∈ J, KHypsK (toK e) x L (D x))', '',
     'a false statement'),
    ('A6e-2-R with J explicit binder changed to implicit', 'g0_cross_of_hyps', '(J : Set ℝ) (hJo', '{J : Set ℝ} (hJo',
     'a binder change'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem hyp_along :', 'theorem  hyp_along :')]

# (file, a statement from `theorem` to `:=`, or a `#guard` line)
PATHS = []
T6 = 'Test/Adr69A6e1.lean'
PATHS += [(T6, s) for s in ['theorem jumpLF_nil : jumpLF [] = ⊥ :=', 'theorem exclLF_id : (0 : ℝ) ∈ exclLF 0 [(1, id)] (Set.Ioo (-1) 1) :=', 'theorem exclLF_pole : (0 : ℝ) ∈ exclLF (fun z => z⁻¹) [] (Set.Ioo (-1) 1) :=', 'theorem exclLF_zero_term (J : Set ℝ) : exclLF 0 [(1, fun _ => 0)] J = J :=', 'theorem hypAlong_zero_false : ¬ HypAlong 1 Set.univ (fun _ => 0) :=', 'theorem arctan_formB :\n    FormB Set.univ (fun z => (1 + z ^ 2)⁻¹) 0 Tat ∧ exclLF 0 Tat Set.univ = ∅ ∧\n      (-(Real.pi : ℂ)) ∈ jumpLF Tat :=', 'theorem inv_formB : FormB (Set.Ioi 0) (fun z => z⁻¹) 0 [(1, id)] ∧ (2 * Real.pi * Complex.I : ℂ) ∈ jumpLF [(1, id)] :=', 'theorem log_cancel_formB : FormB Set.univ (fun _ => 0) 0 [(1, id), (-1, id)] ∧\n    (0 : ℝ) ∈ exclLF 0 [(1, id), (-1, id)] Set.univ :=']]
PATHS += [('Test/Kernel/Adr46Hyp.lean', s) for s in ['theorem path_hyp_along (prF : Risch.G0F.Route.ProducerF) (prG : Risch.GCRoute.ProducerGC) (p : XYProblem)\n    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)\n    (r : HypResult (nq.q.toHyp s))\n    (hr6 : Risch.GCRoute.routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ f.odd ≠ 0 ∧\n      (∀ cu ∈ hypTerms f, ∀ z : ℂ, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0) ∧\n      ∀ (J : Set ℝ) (Y : ℂ → ℂ), IsOpen J → IsPreconnected J → HypAlong (nq.q.toHyp s).P J Y →\n        (∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t) →\n        FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypV f Y) (hypTerms f) :=']]
PATHS += [('Test/Kernel/Adr46HypB.lean', s) for s in ['theorem path_hypB_along (prF : Risch.G0F.Route.ProducerF) (prG : Risch.GCRoute.ProducerGC) (p : XYProblem)\n    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)\n    (r : HypBResult (nq.q.toHyp s))\n    (hr6 : Risch.GCRoute.routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ nzB f.logs ≠ [] ∧\n      ∀ (J : Set ℝ) (Y : ℂ → ℂ), IsOpen J → IsPreconnected J → HypAlong (nq.q.toHyp s).P J Y →\n        (∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ w in 𝓝[≠] (t : ℂ), cu.2 w ≠ 0) ∧\n        ((∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t) →\n          FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypBV f Y) (hypBTerms f Y)) :=']]
PATHS += [('Test/Kernel/Adr46HypK.lean', s) for s in ['theorem path_hypK_along (prF : Risch.G0F.Route.ProducerF) (prG : Risch.GCRoute.ProducerGC) (p : XYProblem)\n    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored) (o : HypKOffer)\n    (r : HypKResult (QF o.d) (nq.q.toHyp s))\n    (hr6 : Risch.GCRoute.routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ nzK f.logs ≠ [] ∧\n      ∀ (σ : QF o.d →+* ℂ) (J : Set ℝ) (Y : ℂ → ℂ), IsOpen J → IsPreconnected J →\n        HypAlong (nq.q.toHyp s).P J Y →\n        (∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ w in 𝓝[≠] (t : ℂ), cu.2 w ≠ 0) ∧\n        ((∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t) →\n          FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y)) :=']]
PATHS += [('Test/Kernel/Adr46Hyp.lean', s) for s in ['theorem path_hyp_e_along (prF : Risch.G0F.Route.ProducerF) (prG : Risch.GCRoute.ProducerGC) (p : XYProblem)\n    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)\n    (r : HypResult (nq.q.toHyp s))\n    (hr6 : Risch.GCRoute.routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ EAlong (nq.q.toHyp s) e (Set.Ioo (1/4) (1/2)) ∧\n      RAlong (nq.q.toHyp s) e (Set.Ioo (1/4) (1/2)) fun Y => (hypV f Y, hypTerms f) :=', 'theorem kernel_condsOK : condsOK = true :=']]
PATHS += [('Test/Adr69A6d2.lean', s) for s in ['theorem hypAlongX_one : HypAlongX 1 P2 Set.univ (fun _ => 1) :=', 'theorem hypAlongX_two_false : ¬ HypAlongX 1 P2 Set.univ (fun _ => 2) :=', 'theorem yX_sign_change : 0 < (yX 1 P2 (fun _ => 1) (Real.pi / 2 : ℝ)).re ∧\n    (yX 1 P2 (fun _ => 1) (3 * Real.pi / 2 : ℝ)).re < 0 :=', 'theorem hbr_refuses (a : ℂ) (ha : 0 < a.re) (him : a.im = 0) :\n    (Complex.log a + 2 * Real.pi * Complex.I).im ≠ 0 :=', 'theorem branch_flips (a : ℂ) :\n    Complex.exp ((1 / 2 : ℂ) * (Complex.log a + 2 * Real.pi * Complex.I)) =\n      -Complex.exp ((1 / 2 : ℂ) * Complex.log a) :=']]
PATHS += [('Test/Kernel/Adr69A6d2.lean', s) for s in ['theorem path_hypK (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eK = some p)\n    (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem) (hq : normXY pE = some nq) (s : HypStored)\n    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))\n    (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r) {f : HypKFull (QF o.d) (nq.q.toHyp s)}\n    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) :\n    ∃ W : ℂ → ℂ, HypAlongX p.q PK Set.univ W ∧\n      FormB Set.univ (cvalL Lprin eK) (hypKVX σ f p.q W) (hypKTermsX σ f p.q W) :=', 'theorem path_hypB (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eB = some p)\n    (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem) (hq : normXY pE = some nq) (s : HypStored)\n    (r : HypBResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r)\n    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) :\n    ∃ W : ℂ → ℂ, HypAlongX p.q PB Set.univ W ∧\n      FormB Set.univ (cvalL Lprin eB) (hypBVX f p.q W) (hypBTermsX f p.q W) :=', 'theorem ctlK_ok : ctlK = true :=', 'theorem ctlB_ok : ctlB = true :=', 'theorem litK_ok : ((toXY etK).bind normXY).map (fun nq => decide (nq.q.a = PK)) = some true :=', 'theorem litB_ok : ((toXY etB).bind normXY).map (fun nq => decide (nq.q.a = PB)) = some true :=', 'theorem odd_refused : ¬ Even (radDeg PA) :=']]
PATHS += [('Test/Kernel/Adr69A6d2Hyp.lean', s) for s in ["theorem path_hyp (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eS = some p)\n    (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem) (hq : normXY pE = some nq) (s : HypStored)\n    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r)\n    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) :\n    ∃ Y : ℂ → ℂ, HypAlong PS ((fun x => Real.tan (p.q * x / 2)) '' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) Y ∧\n      FormB (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (cvalL Lprin eS) (hypV f Y ∘ tauq p.q)\n        (termsX p.q (hypTerms f)) :=", 'theorem ctlS_ok : ctlS = true :=', 'theorem litS_ok : ((toXY etS).bind normXY).map (fun nq => decide (nq.q.a = PS)) = some true :=']]
PATHS += [('Test/Adr69R2H.lean', s) for s in ['#guard (prodQH e2 1 true).isSome', '#guard (prodQH e2 (-1) false).isSome', '#guard (prodQH e3 1 true).isSome', '#guard match prodQH e2 1 true with | some cert => chkQH e2 cert | none => false', '#guard (prodQH e2 0 true).isNone', '#guard (prodQH eNeg2 2 true).isNone', "#guard checkPosH (X' - c' 1) 1 true wLin", "#guard !checkPosH (X' - c' 1) 1 true ⟨0, ⟨1, []⟩, [(1, 1)]⟩", "#guard !checkPosH (X' - c' 1) 1 true { wLin with m := 0 }", "#guard decide (shiftP ((X' - c' 2) * (X' - c' 2)) 1 true =", "#guard !checkPosH ((X' - c' 2) * (X' - c' 2)) 1 true wF2", "#guard decide (shiftP pF3 1 true = X' ^ wF3.m * (c' wF3.w0.c + wsos wF3.w0.sq + X' * wsos wF3.w1))", '#guard !checkPosH pF3 1 true wF3', "#guard !checkPosH (X' - c' 1) 1 false wLin", "#guard checkPosH (X' + c' 1) 1 true wPlus", "#guard checkNzH (-(X' + c' 1)) 1 true ⟨true, wPlus⟩", '#guard !checkCondH (.logArg (.neg (.add .x (.rat 1)))) 1 true ⟨true, wPlus⟩', 'theorem endpoint_not_mem : ((1 : ℚ) : ℝ) ∉ halfLine 1 true :=', "theorem lin_pos (t : ℝ) (ht : 1 < t) : 0 < evalR (X' - c' 1) t :="]]
PATHS += [('Test/Adr69R2H.lean', s) for s in ["#guard decide (shiftP pF2' 1 true = X' ^ wF2'.m * (c' wF2'.w0.c + wsos wF2'.w0.sq + X' * wsos wF2'.w1))", "#guard !checkPosH pF2' 1 true wF2'"]]
PATHS += [('Test/Adr69R2K.lean', s) for s in ['#guard (prodKL e4).isSome', '#guard (prodKL eC).isSome', '#guard match prodKL e4 with | some cert => cert.d == 2 && chkKL e4 cert | none => false', '#guard checkRootsK 2 R8 [((0, 1/4), (0, 0)), ((0, -1/4), (0, 0))]', '#guard !checkRootsK 3 R8 [((0, 1/4), (0, 0)), ((0, -1/4), (0, 0))]', '#guard decide rtsK1.Nodup && rtsK1.length == R12.natDegree &&', '#guard !checkRootsK 4 R12 rtsK1', '#guard !nonSq 4', '#guard rtsK2.all (fun u => kEval (-1/8) R8 u == ((0, 0), (0, 0)))', '#guard !checkRootsK (-1/8) R8 rtsK2', '#guard !checkRootsK 0 R8 [((0, 0), (0, 0)), ((1, 0), (0, 0))]', '#guard !checkRootsK 2 R8 [((0, 1/4), (0, 0)), ((0, 1/4), (0, 0))]', '#guard match prodKL e4 with | some cert => !chkKL e4 { cert with d := 4 } | none => false', "#guard qnorm 2 (X', c' (-1)) == X' * X' - c' 2", "#guard !checkNzH (qnorm 2 (X', c' (-1))) 0 false ⟨false, ⟨0, ⟨1, []⟩, []⟩⟩", "#guard !checkNzH (qnorm 2 (X', c' (-1))) 0 false ⟨true, ⟨0, ⟨1, []⟩, []⟩⟩", 'theorem im_zero_real (d : ℚ) (a : ℚ × ℚ) : (toCK d (a, (0, 0))).im = 0 :=', 'theorem two_inj : Function.Injective (toCK 2) :=']]
PATHS += [('Test/Adr69R2K.lean', s) for s in ['#guard chkK e81 certK81 (-1) 1', '#guard !chkK e81 { certK81 with d := 1 } (-1) 1']]
PATHS += [('Test/Adr69R2K.lean', s) for s in ['#guard !checkRootsK 2 R8 [((0, 1/4), (0, 0))]', '#guard !chkK e81 { certK81 with rootW := [{ rwK81 with chains := [.div (X\', 0), .div (X\', 0)] }] } (-1) 1']]
PATHS += [('Test/Adr69U4.lean', s) for s in ['theorem path_tan_cross (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eTan = some p)\n    (hq1 : p.q = 1) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)\n    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))\n    (ho : o.n = 0) (cp cm : RiobooCertQH) (hkp : checkRiobooQH p.et c cp = true)\n    (hkm : checkRiobooQH p.et c cm = true) (hup : cp.up = true) (hdn : cm.up = false)\n    (hbp : cp.b = 1) (hbm : cm.b = -1) :\n    let Hp := realForm c (vFnQ cp.toQ id) (uFnQ c cp.toQ id) (sFnQ c cp.toQ id)\n      (fun rs α x => -atanSum (psOfQ c cp.toQ rs α) x)\n    let Hm := realForm c (vFnQ cm.toQ id) (uFnQ c cm.toQ id) (sFnQ c cm.toQ id)\n      (fun rs α x => -atanSum (psOfQ c cm.toQ rs α) x)\n    ∃ Lp Lm, Tendsto Hp atTop (𝓝 Lp) ∧ Tendsto Hm atBot (𝓝 Lm) ∧\n      let F := fun x => if x < Real.pi then Hp (Real.tan (p.q * x / 2)) - Lp\n        else if x = Real.pi then 0 else Hm (Real.tan (p.q * x / 2)) - Lm\n      (∀ x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2), HasDerivAt F (cvalL Lprin eTan x).re x) ∧\n        ∀ a ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2), ∀ b ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2),\n          ∫ x in a..b, (cvalL Lprin eTan x).re = F b - F a :=', '#guard !checkCondB (.logArg (.rat (-1))) 0 1 ⟨true, w1⟩', '#guard checkCondB (.logArg (.rat 1)) 0 1 ⟨false, w1⟩', "#guard (prodQB (etOf' eTan) (-1) 1).isSome", "#guard (prodQH (etOf' eTan) 1 true).isSome && (prodQH (etOf' eTan) (-1) false).isSome", "#guard (prodQB (etOf' eSec) (-1) 1).isSome", "#guard (prodQH (etOf' eSec) 1 true).isSome && (prodQH (etOf' eSec) (-1) false).isSome", "#guard (prodQH (etOf' eS1) (-1) true).isSome && (prodQH (etOf' eS1) (-1) false).isSome", "#guard (prodQB (etOf' eTan) (-2) 1).isNone", "#guard (prodQH (etOf' eTan) 0 true).isNone", "#guard checkPosH (moebP (c' 1) 1 1) 0 true w1", "#guard !checkPosB (c' 1) 1 1 w1", "#guard checkPosB (c' 1) 0 1 w1", "#guard decide (moebP (X' - c' (1/2)) 0 1 =", "#guard !checkPosB (X' - c' (1/2)) 0 1 wZ", "#guard checkPosB X' 0 1 ⟨1, ⟨1, []⟩, []⟩", "#guard !checkPosB X' 0 1 ⟨0, ⟨1, []⟩, []⟩", 'theorem path_tan_cell (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eTan = some p)\n    (hq1 : p.q = 1) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)\n    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))\n    (ho : o.n = 0) (cert : RiobooCertQB) (hkc : checkRiobooQB p.et c cert = true)\n    (hb1 : cert.b1 = -1) (hb2 : cert.b2 = 1) :\n    let H :=']]
PATHS += [('Test/Adr69A6e2.lean', '#guard tagR (routeExpr pr e) == "g0 integral"'), ('Test/Adr69A6e2.lean', 'theorem path_g0_cross (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)\n    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)\n    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)\n    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))\n    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)\n    (hr : routeExpr6 pr pr2 prF prG e =\n      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))\n    (J : Set ℝ) (hJ : J = Set.Ioi 0) (L : ExprK QI → ℂ → ℂ) (hL : L = Lprin) :\n    ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L (toK e)) x,\n    ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (p.toG0 s).m →+* M (x : ℂ)),\n      (∀ a, CohF J fun x hx => φ x hx a) ∧\n      (∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L (toK e)) (hF x hx).meromorphicAt = certRHS ic (φ x hx)) ∧\n      (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ ic) ∧\n      ∃ (V : ℝ → ℂ) (U : Lvl (p.toG0 s).m → ℝ → ℂ) (S : RootSumX (p.toG0 s).m → ℂ → ℝ → ℂ)\n        (θ : RootSumX (p.toG0 s).m → ℂ → ℝ → ℝ),\n        RealRep (J \\ exclSet J φ ic) (fun x hx => φ x hx.1 ic.v) V ∧\n        (∀ cu ∈ ic.logs, RealRep (J \\ exclSet J φ ic) (fun x hx => φ x hx.1 cu.2) (U cu.2)) ∧\n        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, RealRep (J \\ exclSet J φ ic)\n          (fun x hx => rootArg (x : ℂ) (φ x hx.1) rs α) (S rs α)) ∧\n        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \\ exclSet J φ ic) (S rs α) (θ rs α)) ∧\n        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L (toK e) t).re t) ∧\n          ∀ t ∈ J \\ exclSet J φ ic, F t = realForm ic V U S θ t  :='), ('Test/Adr69A6e2.lean', 'theorem toXY_g0 : ((toXY e).map fun p => decide (p.kind = .g0)) = some true :='), ('Test/Adr69A6e2.lean', 'theorem conds_e : e.conditions = [.logArg .x, .expArg (.mul (.rat ((1 : ℚ) / 2)) (.log .x)),\n    .nonzero (.exp (.mul (.rat ((1 : ℚ) / 2)) (.log .x)))] :='), ('Test/Kernel/Adr69A6e2T.lean', "theorem path_trig_g0_cross (pr : Producers) (pr2 : Producers2) (p : TrigProblem) (hp : toTrig eC = some p)\n    (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)\n    (s : G0Stored) (c : ParamCert) (hc : checkParam (pE.toG0 s) c = true)\n    (hs : checkSrc (pE.toG0 s) c = true) (ic : TowerIntegralCert (pE.toG0 s).T (gOf (pE.toG0 s) c))\n    (hic : checkTowerIntegral (pE.toG0 s).T (gOf (pE.toG0 s) c) ic = true)\n    (hr : routeExpr3 pr pr2 p.et =\n      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))\n    (J : Set ℝ) (hJ : J = Set.Ioo 0 Real.pi) (L : ExprK QI → ℂ → ℂ) (hL : L = Lprin) (e : ExprK QI) (he : e = eC) :\n    ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L e) x,\n    ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (pE.toG0 s).m →+* M (x : ℂ)),\n      (∀ a, CohF J fun x hx => φ x hx a) ∧\n      (∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L e) (hF x hx).meromorphicAt = certRHS ic (φ x hx)) ∧\n      (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ ic) ∧\n      ∃ (V : ℝ → ℂ) (U : Lvl (pE.toG0 s).m → ℝ → ℂ) (S : RootSumX (pE.toG0 s).m → ℂ → ℝ → ℂ)\n        (θ : RootSumX (pE.toG0 s).m → ℂ → ℝ → ℝ),\n        RealRep (J \\ exclSet J φ ic) (fun x hx => φ x hx.1 ic.v) V ∧\n        (∀ cu ∈ ic.logs, RealRep (J \\ exclSet J φ ic) (fun x hx => φ x hx.1 cu.2) (U cu.2)) ∧\n        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, RealRep (J \\ exclSet J φ ic)\n          (fun x hx => rootArg (x : ℂ) (φ x hx.1) rs α) (S rs α)) ∧\n        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \\ exclSet J φ ic) (S rs α) (θ rs α)) ∧\n        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧\n          ∀ t ∈ J \\ exclSet J φ ic, F t = realForm ic V U S θ t  :="), ('Test/Kernel/Adr69A6e2T.lean', 'theorem ctl_ok : ctl = true :='), ('Test/Kernel/Adr69A6e2T.lean', 'theorem litK_ok : ((toXY etC).map fun pE => decide (pE.kind = .g0)) = some true :=')]
FILES = sorted({f for f, _ in PATHS})


def path_check(texts):
    """Each path-test statement and `#guard` occurs exactly once in its file. Returns failures."""
    fails = []
    for f, stmt in PATHS:
        n = texts.get(f, "").count(stmt)
        if n != 1:
            fails.append(f"path: {stmt.split()[1]} occurs {n} times in {f}")
    return fails


def path_controls(texts):
    """Negative controls for path_check (each must fail it) and its honest run."""
    fails = []
    honest = path_check(texts)
    if honest:
        fails.append("path check fails on the repository: " + "; ".join(honest))
    controls = [
        ("hypAlong_zero_false renamed", 'theorem hypAlong_zero_false : ¬ HypAlong 1 Set.univ (fun _ => 0) :=',
         'theorem hypAlong_zero_false\' : ¬ HypAlong 1 Set.univ (fun _ => 0) :='),
        ("conds_e's list changed", 'theorem conds_e : e.conditions = [.logArg .x,',
         'theorem conds_e : e.conditions = [.logArg (.neg .x),'),
        ("the R2-H #guard dropped", "#guard !checkPosH pF3 1 true wF3", '-- dropped'),
    ]
    for name, old, new in controls:
        # the control's file: the pinned file whose text contains the pattern (exactly one must)
        hits = [f for f, t in texts.items() if old in t]
        if len(hits) != 1:
            fails.append(f"path control ({name}): its pattern is in {len(hits)} files, not 1")
            continue
        f = hits[0]
        bad = texts[f].replace(old, new, 1)
        if bad == texts[f] or not path_check({**texts, f: bad}):
            fails.append(f"path control ({name}) was not rejected")
    return fails


def block(src, name):
    """The span of the statement `name` in the check file: its `-- ` comment to the next one."""
    i = src.index(f"\ntheorem {name} ") + 1
    j = src.find("\n-- ", i)
    return i, (len(src) if j < 0 else j)


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr69Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr69c_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out or "sorry" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, stmt, old, new, why in PERTURB:
        olds, news = (old, new) if isinstance(old, list) else ([old], [new])
        i, j = block(src, stmt) if stmt else (0, len(src))
        part = src[i:j]
        bad = [o for o in olds if part.count(o) != 1]
        if bad:
            fails.append(f"{name}: a pattern does not occur exactly once (the file changed?): {bad[0][:60]!r}")
            continue
        for o, n in zip(olds, news):
            part = part.replace(o, n)
        rc, out = compile_copy(work, name, src[:i] + part + src[j:])
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    fails += path_controls({f: (ROOT / f).read_text(encoding="utf-8") for f in FILES})
    if fails:
        print("Adr69StatementsC negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr69StatementsC negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 3 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
