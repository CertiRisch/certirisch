"""Negative control for Test/Adr68bStatements.lean, and its path-test statement check (run: python3 scripts/test_adr68b_statements.py).

Part b of ADR 0068's statement check, split from `scripts/test_adr68_statements.py` (the lead, 2026-12-21) when that
script's run reached the 900 s self-test limit; the rows, pins and path entries moved unchanged, and the code is
`scripts/test_adr68_statements.py`'s. `Test/Adr68bStatements.lean` restates the signed statements of AC-4 P3
(§17.10), P3-12N (§17.12), AC4-MC (§17.14) and EP (§17.17), each in `∀`-form proved by the repository theorem of the
same name, with `type_of%` `rfl` and `#same_binders` comparisons, and body pins. Each perturbed copy below must
**fail** to compile, and the unmodified copy (and a whitespace-only change) must pass (CLAUDE.md rules 9, 9b; every
statement perturbation is a false statement or a binder change, every body perturbation type-correct with a different
value). Copies are compiled from the repo root in a fresh per-run directory ~/scratch/test_adr68b_statements-XXXXXXXX/
(rule 8), removed when the run passes and kept when it fails.

**The path-test statement check.** `path_check` asserts that the path tests' statements (from `theorem` to `:=`)
and the `#guard` lines occur verbatim, exactly once, in `Test/Adr68P3.lean`, `Test/Adr68MC.lean`,
`Test/Adr68EP.lean` and `Test/Adr68P3MC.lean`. Its negative controls (each must fail it): `path_e13`'s input changed,
`path_mcn`'s negation dropped, `path_ep_Ib1_left`'s limit taken from the other side, a `#guard` dropped
(`prodOk Ib1`), and `path_cb_runC7a`'s run changed to `integrateMC`.

**Stage AC-4 P3** adds rows in the same pattern: body pins of `aAt` (numerator and denominator swapped), `qAt` (the
numerator), `evalXY` (`c^(i+1)`) and `realExpLog` (`Lg = exp`) perturbed; P3-3 without `a > 0` at the sample, with the
branch `a^(1/n)` (no `Q`), with the value `2·realValAt`, and with `g` explicit; P3-3N without the negation; P3-12 without
`a_F ≠ 0`, with `y(sample) = c + 1`, with `Y = y` (no `a_F`), and with `c` explicit; the P3 path tests (`path_e13`,
`path_eE1`, `path_cub`, `path_nm` and their `#guard`s) in `Test/Adr68P3.lean`. No path control is added.

**Stage AC-4 P3-12N** (§17.12) adds rows in the same pattern: P3-12N without the negation, without `runC7a =
notElementary`, without `a_F ≠ 0`, with `Y = y` (no `a_F`), with the value `2·r`, and with `c` explicit; the P3-12N path
tests (`path_ell`, `path_nm3` and their four `#guard`s) in `Test/Adr68P3.lean`. No path control is added.

**Stage AC-4 MC** (§17.14) adds rows in the same pattern: AC4-MC without the run's `integral` answer and with
`Y(sample) = c + 1`; AC4-MCN without the negation and with `Y` explicit; AC4-MCR with `F′ = 2·Re g` and through a
complex root; the path tests `path_mcr`, `path_mc`, `path_mcn` and four `#guard`s in `Test/Adr68MC.lean`.

**Step (1), EP** (§17.17, signed off §17.18) adds rows in the same pattern: body pins of `checkEnd` (the exponent test
with `≤`; without the Bézout check for `s`, `s′`), `rootInCell` (a weak sign change) and `endLhs` (`den^k`) perturbed;
EP-G without integrability and EP-G′ with `L + F c`; EP-F with `‖z‖ ≤ M`; EP-B with `α ≤ 1` and EP-B′ with the bound at
the other end; EP-W without `checkEnd` and with `α < 0`; EP-A without `checkEnd` and with `L − F t`; EP-A′ with the limit
from outside the gap; EP-U3 without `F` an antiderivative and without `a > 0`; EP-U3′ with `cert` explicit; the path
tests (`path_ep_Ib1_left`, `path_ep_Ib1_right`, `path_ep_inv_left`, `path_ep_inv_right`) and their `#guard`s in
`Test/Adr68EP.lean`. No path control is added.

**P3 at genus ≥ 1** (§17.15, option A; no new statements) adds path entries in the same pattern: `path_cb_runC7a`,
`path_cbN_runC7a` and their four `#guard`s in `Test/Adr68P3MC.lean`. No path control is added.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr68bStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('AC-4 P3 aAt pin with numerator and denominator swapped', None,
     'aAt p t = (toR p.a.1.num).eval t / (toR p.a.1.den).eval t := rfl',
     'aAt p t = (toR p.a.1.den).eval t / (toR p.a.1.num).eval t := rfl', 'a different body'),
    ('AC-4 P3 qAt pin with the numerator', None, 'qAt p t = (toR p.a.1.den).eval t := rfl',
     'qAt p t = (toR p.a.1.num).eval t := rfl', 'a different body'),
    ('AC-4 P3 evalXY pin with c^(i+1)', None, '(toR (F.getD i 0)).eval t * c ^ i).sum := rfl',
     '(toR (F.getD i 0)).eval t * c ^ (i + 1)).sum := rfl', 'a different body'),
    ('AC-4 P3 realExpLog pin with Lg = exp', None, 'realExpLog.Lg) = Real.log := rfl',
     'realExpLog.Lg) = Real.exp := rfl', 'a different body'),
    ('P3-3 without a > 0 at the sample (false: e13 on its gap (1, ∞), a(3) = −26, has no real a^(1/3) reading)',
     'real_reading_form3', '(hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)),', '(hpos : True),', 'a false statement'),
    ('P3-3 with the branch a^(1/n), no Q (false when Q(t) ≠ ±1, e.g. a = 1/x: Y = x·x^(−1/n))', 'real_reading_form3',
     'Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)', 'Y t = ((aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)',
     'a false statement'),
    ('P3-3 with the value 2·realValAt (false where e ≠ 0 is defined)', 'real_reading_form3',
     '(gFn inp Y t).re = realValAt t e)', '(gFn inp Y t).re = 2 * realValAt t e)', 'a false statement'),
    ('P3-3 with g explicit', 'real_reading_form3', '{g : Gap} (hg : g ∈ gs)', '(g : Gap) (hg : g ∈ gs)',
     'a binder change'),
    ('P3-3N without the negation (false: the answer is notElementary)', 'notElementary_form3',
     '      ¬ ∃ F : ℂ → ℂ, ElementaryOn', '      ∃ F : ℂ → ℂ, ElementaryOn', 'a false statement'),
    ('P3-12 without a_F ≠ 0 (y = Y/a_F is undefined at a zero of a_F)', 'real_reading_form12',
     '(haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0)', '(haF : True)', 'a false statement'),
    ('P3-12 with y(sample) = c + 1 (false: y(sample) is the root c)', 'real_reading_form12',
     'y ((g.sample : ℚ) : ℝ) = c ∧', 'y ((g.sample : ℚ) : ℝ) = c + 1 ∧', 'a false statement'),
    ('P3-12 with Y = y, no a_F (false on x·y² = 1, where Y = x·y)', 'real_reading_form12',
     'Y t = (((toR aF).eval t * y t : ℝ) : ℂ)', 'Y t = ((y t : ℝ) : ℂ)', 'a false statement'),
    ('P3-12 with c explicit', 'real_reading_form12', '{c : ℝ}\n    (hc : evalXY', '(c : ℝ)\n    (hc : evalXY',
     'a binder change'),
    ('P3-12N without the negation (false: the answer is notElementary)', 'notElementary_form12',
     '      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn', '      ∃ Fn : ℂ → ℂ, ElementaryOn', 'a false statement'),
    ('P3-12N without runC7a = notElementary (false on x·y² = x³ + 1 with 1/y, answered integral)',
     'notElementary_form12', '(ha : runC7a inp = .notElementary)', '(ha : True)', 'a false statement'),
    ('P3-12N without a_F ≠ 0 (y = Y/a_F is undefined at a zero of a_F)', 'notElementary_form12',
     '(haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0)', '(haF : True)', 'a false statement'),
    ('P3-12N with Y = y, no a_F (false on x·y² = x⁴ − 1, where Y = x·y)', 'notElementary_form12',
     'Y t = (((toR aF).eval t * y t : ℝ) : ℂ)', 'Y t = ((y t : ℝ) : ℂ)', 'a false statement'),
    ('P3-12N with the value 2·r (false where r ≠ 0 is defined)', 'notElementary_form12',
     '(gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0))', '(gFn inp Y t).re = 2 * r.eval (t : ℝ) (y t) (fun _ => 0))',
     'a false statement'),
    ('P3-12N with c explicit', 'notElementary_form12', '{c : ℝ} (hc : evalXY', '(c : ℝ) (hc : evalXY',
     'a binder change'),
    ('AC4-MC without the run answering integral', 'interval_gap_MC',
     '(h : Risch.GC.C6c7.integrateMC inp = .integral a)', '(h : True)', 'a false statement'),
    ('AC4-MC with Y(sample) = c + 1', 'interval_gap_MC', 'Y ((g.sample : ℚ) : ℝ) = c ∧', 'Y ((g.sample : ℚ) : ℝ) = c + 1 ∧',
     'a false statement'),
    ('AC4-MCN without the negation (false: the answer is notElementary)', 'notElementary_gap_MC',
     '    ¬ ∃ F : ℂ → ℂ, ElementaryOn', '    ∃ F : ℂ → ℂ, ElementaryOn', 'a false statement'),
    ('AC4-MCN with Y explicit', 'notElementary_gap_MC', '{Y : ℂ → ℂ} (hY', '(Y : ℂ → ℂ) (hY', 'a binder change'),
    ('AC4-MCR with F′ = 2·Re g', 'real_interval_gap_MC', 'HasDerivAt F (gFn inp Y t).re t', 'HasDerivAt F (2 * (gFn inp Y t).re) t',
     'a false statement'),
    ('AC4-MCR through a complex root', 'real_interval_gap_MC',
     '{c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ))',
     '{c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c)', 'a false statement'),
    ('EP D-EC2 with the exponent test d <= j + (n - k) (alpha = 1 allowed)', None,
     '(w.G.getD k 0 == 0 || decide (w.d < w.j.getD k 0 + (n - k)))) := rfl',
     '(w.G.getD k 0 == 0 || decide (w.d ≤ w.j.getD k 0 + (n - k)))) := rfl', 'a definition change'),
    ('EP D-EC2 without the Bezout check for s, s′', None,
     'E == w.s * w.sE && w.su * w.s + w.sv * CompPoly.CPolynomial.derivative w.s == 1 && rootInCell w.s c &&',
     'E == w.s * w.sE && rootInCell w.s c &&', 'a definition change'),
    ('EP rootInCell with a weak sign change (<= 0)', None,
     'rootInCell s (.ivl l u) = decide (s.eval l * s.eval u < 0) := rfl',
     'rootInCell s (.ivl l u) = decide (s.eval l * s.eval u ≤ 0) := rfl', 'a definition change'),
    ('EP endLhs with den^k (not den^(n - k))', None,
     '(fun k acc => bAdd (bScale (G.getD k 0 * inp.den ^ (n - k)) (bPow inp.num k)) acc) []) := rfl',
     '(fun k acc => bAdd (bScale (G.getD k 0 * inp.den ^ k) (bPow inp.num k)) acc) []) := rfl', 'a definition change'),
    ('EP-G without integrability (false: F = 1/x on (0, 1))', 'limit_left_of_integrable',
     '(hi : ∀ c ∈ Ioo a b, IntervalIntegrable f volume a c)', '(hi : True)', 'a false statement'),
    ('EP-G′ with the integral L + F c', 'limit_right_of_integrable', '∫ t in c..b, f t = L - F c',
     '∫ t in c..b, f t = L + F c', 'a false statement'),
    ('EP-F with |z| <= M (false: z² − z − 2 = 0, M = √2, z = 2)', 'fujiwara',
     '‖z‖ ≤ 2 * M', '‖z‖ ≤ M', 'a false statement'),
    ('EP-B with alpha <= 1 (false: 1/t on (0, 1))', 'integrable_left_of_bound', '(hα : α < 1)', '(hα : α ≤ 1)',
     'a false statement'),
    ('EP-B′ with the bound at the left end', 'integrable_right_of_bound',
     '‖f t‖ ≤ K * (b - t) ^ (-α)', '‖f t‖ ≤ K * (t - a) ^ (-α)', 'a false statement'),
    ('EP-W without checkEnd (false: 1/(x − 1) at 1)', 'checkEnd_bound', '(hce : checkEnd inp E c cert = true)',
     '(hce : True)', 'a false statement'),
    ('EP-W with alpha < 0 (false: 1/sqrt(1 − x²) at 1)', 'checkEnd_bound', 'α < 1 ∧ ∀ Y', 'α < 0 ∧ ∀ Y',
     'a false statement'),
    ('EP-A without checkEnd (false: an integrand with a pole at the end)', 'endpoint_left_MC',
     '(hce : checkEnd inp E cl cert = true)', '(hce : True)', 'a false statement'),
    ('EP-A with the integral L − F t', 'endpoint_left_MC', '(gFn inp Y s).re = F t - L', '(gFn inp Y s).re = L - F t',
     'a false statement'),
    ('EP-A′ with the limit from the right (outside the gap)', 'endpoint_right_MC', 'Tendsto F (𝓝[<] (cellRoot E cr))',
     'Tendsto F (𝓝[>] (cellRoot E cr))', 'a false statement'),
    ('EP-U3 without F an antiderivative (false: F = 0)', 'endpoint_left_form3',
     '(hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t e) t)', '(hF : True)', 'a false statement'),
    ('EP-U3 without a > 0 at the sample (the branch is not the user value)', 'endpoint_left_form3',
     '(hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))', '(hpos : True)', 'a false statement'),
    ('EP-U3′ with cert explicit', 'endpoint_right_form3', '{cert : EndCert}', '(cert : EndCert)', 'a binder change'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem checkEnd_bound :', 'theorem  checkEnd_bound :')]

# (file, a statement from `theorem` to `:=`, or a `#guard` line)
PATHS = []
T4 = 'Test/Adr68MC.lean'
PATHS += [(T4, s) for s in ['theorem path_mcr (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC Ib1 = .integral a) {w : SepWit} {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps Ib1 w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}\n    (hc : (fibreC Ib1.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) :\n    ∃ Y : ℂ → ℂ, Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧\n      ∃ F : ℝ → ℝ, ∀ t ∈ g.set E, HasDerivAt F (gFn Ib1 Y t).re t :=', 'theorem path_mc (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC Ib1 = .integral a) {w : SepWit} {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps Ib1 w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℂ}\n    (hc : (fibreC Ib1.C ((g.sample : ℚ) : ℝ)).IsRoot c) :\n    ∃ Y : ℂ → ℂ, BranchAlong Ib1.C (g.set E) Y ∧ ∃ F : ℝ → ℂ, ∀ t ∈ g.set E, HasDerivAt F (gFn Ib1 Y t) t :=', 'theorem path_mcn (h : Risch.GC.C6c7.integrateMC Ib2 = .notElementary) {w : SepWit} {E : PQ} {gs : List Gap}\n    (hw : ac4Gaps Ib2 w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ} (hY : BranchAlong Ib2.C (g.set E) Y) :\n    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn Ib2 Y z :=', '#guard kind (Risch.AlgC.M3.integrateM3 Ib1) == 2 && kind (Risch.AlgC.M4.P8.integrateM4 Ib1) == 2', '#guard kind (Risch.AlgC.M3.integrateM3 Ib2) == 2 && kind (Risch.AlgC.M4.P8.integrateM4 Ib2) == 2', '#guard kind (Risch.GC.C6c7.integrateMC Ib1) == 0', '#guard kind (Risch.GC.C6c7.integrateMC Ib2) == 1']]
T3 = 'Test/Adr68P3.lean'
PATHS += [(T3, s) for s in ['theorem path_ell {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fell (.inv .y) = some (rNum, rDen)) {inp : AlgInput}\n    {aF : PQ} (hm : monicModel Fell rNum rDen = some (inp, aF)) (ha : runC7a inp = .notElementary)\n    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}\n    (hc : evalXY Fell ((g.sample : ℚ) : ℝ) c = 0) :\n    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, y t ^ 2 = t ^ 3 - t) ∧\n    ∃ Y : ℂ → ℂ, (∀ t ∈ g.set E, Y t = (y t : ℂ)) ∧\n      (∀ t ∈ g.set E, y t ≠ 0 → (gFn inp Y t).re = (y t)⁻¹) ∧\n      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z := by', 'theorem path_nm3 {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fnm3 (.inv .y) = some (rNum, rDen))\n    {inp : AlgInput} {aF : PQ} (hm : monicModel Fnm3 rNum rDen = some (inp, aF)) (ha : runC7a inp = .notElementary)\n    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))\n    {g : Gap} (hg : g ∈ gs) (h0 : ∀ t ∈ g.set E, t ≠ 0) {c : ℝ} (hc : evalXY Fnm3 ((g.sample : ℚ) : ℝ) c = 0) :\n    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧\n    ∃ Y : ℂ → ℂ, (∀ t ∈ g.set E, Y t = ((t * y t : ℝ) : ℂ)) ∧\n      (∀ t ∈ g.set E, y t ≠ 0 → (gFn inp Y t).re = (y t)⁻¹) ∧\n      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z := by', '#guard info12 Fell (.inv .y) = some ("notElementary", 1, [-5 / 2, -3 / 8, 3 / 8, 5 / 2], true)', '#guard info12 Fnm3 (.inv .y) = some ("notElementary", pq [0, 1], [-5 / 2, -3 / 8, 3 / 8, 5 / 2], true)', '#guard info12 Fnm2 (.inv .y) = some ("integral", pq [0, 1], [-5 / 2, -3 / 8, 1], true)', '#guard info12 Fnm2 (.mul .y (.inv .x)) = some ("notElementary", pq [0, 1], [-2, -1 / 2, 1], true)']]
PATHS += [(T3, s) for s in ['theorem path_e13 {p : XYProblem} (hp : toXY e13 = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)\n    (hs : checkSrc3 p inp = true) (a : AlgAntider2) (ha : runC7a inp = .integral a) {E : PQ} {gs : List Gap}\n    (hw : ac4GapsOf inp = some (E, gs)) {g : Gap} (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :\n    ∃ Y : ℂ → ℂ, (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧\n      (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e13).DefinedAt (fun _ => 0) t →\n        (gFn inp Y t).re = realValAt t e13) ∧\n      ∃ F : ℝ → ℝ, ∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t := by', 'theorem path_eE1 {p : XYProblem} (hp : toXY eE1 = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)\n    (hs : checkSrc3 p inp = true) (ha : runC7a inp = .notElementary) {w : SepWit} {E : PQ} {gs : List Gap}\n    (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)) :\n    ∃ Y : ℂ → ℂ, (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr eE1).DefinedAt (fun _ => 0) t →\n        (gFn inp Y t).re = realValAt t eE1) ∧\n      ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z := by', 'theorem path_cub {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fcub (.mul .x .y) = some (rNum, rDen)) {inp : AlgInput}\n    {aF : PQ} (hm : monicModel Fcub rNum rDen = some (inp, aF)) (a : AlgAntider2) (ha : runC7a inp = .integral a)\n    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}\n    (hc : evalXY Fcub ((g.sample : ℚ) : ℝ) c = 0) :\n    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, y t ^ 3 = t + 1) ∧\n    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (y t : ℂ)) ∧\n      ∀ t ∈ g.set E, (gFn inp Y t).re = t * y t := by', 'theorem path_nm {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fnm (.mul .y (.inv .x)) = some (rNum, rDen))\n    {inp : AlgInput} {aF : PQ} (hm : monicModel Fnm rNum rDen = some (inp, aF)) (a : AlgAntider2)\n    (ha : runC7a inp = .integral a) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))\n    {g : Gap} (hg : g ∈ gs) (h0 : ∀ t ∈ g.set E, t ≠ 0) {c : ℝ} (hc : evalXY Fnm ((g.sample : ℚ) : ℝ) c = 0) :\n    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧\n    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = ((t * y t : ℝ) : ℂ)) ∧\n      ∀ t ∈ g.set E, (gFn inp Y t).re = y t / t := by', '#guard info3 e13 = some ("integral", [(-3, 28), (0, 1), (3, -26)])', '#guard info3 eE1 = some ("notElementary", [(-5 / 2, -105 / 8), (-3 / 8, 165 / 512), (3 / 8, -165 / 512),', '#guard info12 Fcub (.mul .x .y) = some ("integral", 1, [-3, 3], false)', '#guard info12 Fnm (.mul .y (.inv .x)) = some ("integral", pq [0, 1], [-2, 2], true)']]
T5 = 'Test/Adr68EP.lean'
PATHS += [(T5, s) for s in ['theorem path_ep_Ib1_left (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC Ib1 = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4GapsOf Ib1 = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}\n    (hc : (fibreC Ib1.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert}\n    (_hce : Producer.endCertOf Ib1 E cl = some cert) (hok : checkEnd Ib1 E cl cert = true) :\n    ∃ Y : ℂ → ℂ, BranchAlong Ib1.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧\n      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn Ib1 Y t).re t) ∧\n        ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧\n          ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, (gFn Ib1 Y s).re = F t - L := by', 'theorem path_ep_Ib1_right (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC Ib1 = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4GapsOf Ib1 = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}\n    (hc : (fibreC Ib1.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert}\n    (_hce : Producer.endCertOf Ib1 E cr = some cert) (hok : checkEnd Ib1 E cr cert = true) :\n    ∃ Y : ℂ → ℂ, BranchAlong Ib1.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧\n      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn Ib1 Y t).re t) ∧\n        ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧\n          ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), (gFn Ib1 Y s).re = L - F t := by', 'theorem path_ep_inv_left {p : XYProblem} (hp : toXY eInv = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)\n    (hs : checkSrc3 p inp = true) {E : PQ} {gs : List Gap} (hw : ac4GapsOf inp = some (E, gs)) {g : Gap}\n    (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))\n    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr eInv).DefinedAt (fun _ => 0) t)\n    {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert} (_hce : Producer.endCertOf inp E cl = some cert)\n    (hok : checkEnd inp E cl cert = true) {F : ℝ → ℝ} (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t eInv) t) :\n    ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧\n      ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, realValAt s eInv = F t - L := by', 'theorem path_ep_inv_right {p : XYProblem} (hp : toXY eInv = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)\n    (hs : checkSrc3 p inp = true) {E : PQ} {gs : List Gap} (hw : ac4GapsOf inp = some (E, gs)) {g : Gap}\n    (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))\n    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr eInv).DefinedAt (fun _ => 0) t)\n    {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert} (_hce : Producer.endCertOf inp E cr = some cert)\n    (hok : checkEnd inp E cr cert = true) {F : ℝ → ℝ} (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t eInv) t) :\n    ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧\n      ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), realValAt s eInv = L - F t := by', '#guard checkEnd Iinv (E1 Iinv) cellm1 certInvL', '#guard checkEnd Icb (E1 Icb) cell0 certCb', '#guard !checkEnd Icb4 (E1 Icb4) cell0 certCb4 && allButExp Icb4 (E1 Icb4) cell0 certCb4', '#guard !checkEnd Icb (E1 Icb) cell0 { certCb with', '#guard !checkEnd Icb4 (E1 Icb4) cell0 { certCb4 with d := 2, q := X ^ 2 }', '#guard !checkEnd Ione (E1 Ione) cell0 certOne', '#guard allButExp Ione (E1 Ione) cell0 certOne', '#guard !checkEnd Ione (E1 Ione) cell0 { certOne with d := 1, q := X }', '#guard prodOk Iinv == some [true, true, true, true]', '#guard prodOk Isq == some [true, true, true, true]', '#guard prodOk Icb == some [true, true]', '#guard prodOk I32 == some [false, false, false, false]', '#guard prodOk Icb4 == some [false, false]', '#guard prodOk Ione == some [false, false]', '#guard isIntegral (Risch.GC.C6c7.integrateMC Ib1)', '#guard prodOk Ib1 == some [true, true, true, true]', '#guard info3 eInv == some ([(-4, -15), (0, 1), (4, -15)], [true, true, true, true])']]
T6 = 'Test/Adr68P3MC.lean'
PATHS += [(T6, s) for s in ['theorem path_cb_runC7a {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fcb rI = some (rNum, rDen)) {inp : AlgInput}\n    {aF : PQ} (hm : monicModel Fcb rNum rDen = some (inp, aF)) (a : AlgAntider2)\n    (ha : runC7a inp = .integral a)\n    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}\n    (hc : evalXY Fcb ((g.sample : ℚ) : ℝ) c = 0) :\n    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, y t ^ 3 - y t = t ^ 2) ∧\n    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (y t : ℂ)) ∧\n      ∃ Fn : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt Fn (gFn inp Y t).re t) ∧\n        ∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) rI → (gFn inp Y t).re = 2 * t * (3 * y t ^ 2 - 1)⁻¹ := by', 'theorem path_cbN_runC7a {rNum : List PQ} {rDen : PQ} (hr : rOfXY Fcb rN = some (rNum, rDen)) {inp : AlgInput}\n    {aF : PQ} (hm : monicModel Fcb rNum rDen = some (inp, aF))\n    (ha : runC7a inp = .notElementary)\n    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}\n    (hc : evalXY Fcb ((g.sample : ℚ) : ℝ) c = 0) :\n    ∃ y : ℝ → ℝ, y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, y t ^ 3 - y t = t ^ 2) ∧\n    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (y t : ℂ)) ∧\n      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z := by', '#guard infoMC Fcb rI == some ("integral", "integral", "refused", "refused", 1, [-62 / 27, 0, 62 / 27])', '#guard infoMC Fcb rN == some ("notElementary", "notElementary", "refused", "refused", 1, [-62 / 27, 0, 62 / 27])', '#guard cmpRun e13 == some ("integral", "integral")', '#guard cmpRun eE1 == some ("notElementary", "notElementary")']]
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
        (T3, "path_e13's input changed (eE1 for e13)",
         'theorem path_e13 {p : XYProblem} (hp : toXY e13 = some p)',
         'theorem path_e13 {p : XYProblem} (hp : toXY eE1 = some p)'),
        (T4, "path_mcn's negation dropped",
         '    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn Ib2 Y z :=',
         '    ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn Ib2 Y z :='),
        (T5, "path_ep_Ib1_left's limit taken from the other side",
         '        ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧\n          ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, (gFn Ib1 Y s).re',
         '        ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cl)) (𝓝 L) ∧\n          ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, (gFn Ib1 Y s).re'),
        (T5, "a #guard dropped", '#guard prodOk Ib1 == some [true, true, true, true]\n', ''),
        (T6, "path_cb_runC7a's run changed (integrateMC for runC7a)",
         '    (ha : runC7a inp = .integral a)\n',
         '    (ha : Risch.GC.C6c7.integrateMC inp = .integral a)\n'),
    ]
    for f, name, old, new in controls:
        t = texts[f]
        if t.count(old) != 1:
            fails.append(f"path control ({name}): its pattern does not occur exactly once in {f}")
            continue
        bad = t.replace(old, new, 1)
        if not path_check({**texts, f: bad}):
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
    f = d / "Adr68bStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr68b_statements-", dir=SCRATCH))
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
        print("Adr68bStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr68bStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 5 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
