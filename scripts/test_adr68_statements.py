"""Negative control for Test/Adr68Statements.lean, and the path-test statement check (run: python3 scripts/test_adr68_statements.py).

`Test/Adr68Statements.lean` restates ADR 0068's stage-AC-1 statements (D-EO's interval corollary
`not_elementaryOn_of_germ` and its positive controls `elementaryOn_inv`, `elementaryOn_arctan`, `elementaryOn_sqrt`;
the generic transfer `notElementary_germ_of_generated`, `notElementary_real_of_generated` and its router instances;
`risch_integral_germ`; `integrateK_germ`; `integrateRational_germ`, `integrateRational_real`; the five
`*_notElementary_on` instances; the Gaussian negative control `gaussian_not_elementaryOn`), each in `∀`-form proved by the repository theorem of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons, and body pins of D-EO `ElementaryOn`, D-RF `ratFnC` and `polyQ`.
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to
compile, and the unmodified copy (and a whitespace-only change) must pass. Every statement perturbation is a
false statement (the reason is given; checklist item 12) or a binder change, and every body perturbation is
type-correct with a different value. On the pattern of `scripts/test_adr67_statements.py`. Copies are compiled
from the repo root in a fresh per-run directory ~/scratch/test_adr68_statements-XXXXXXXX/ (rule 8), removed when
the run passes and kept when it fails.

**The path-test statement check.** `path_check` asserts that the path tests' statements (from `theorem` to `:=`)
and the `#guard` lines occur verbatim in `Test/Adr68.lean`, exactly once. Its negative controls:
`path_routed_gauss`'s integrand changed, `path_rat_log`'s interval changed, a `#guard` dropped, and
`path_g0x_branch`'s branch changed (AC-2) must each fail it. AC-2b's route path tests in
`Test/Adr68Routes.lean` (sq, g0k, g0f) are checked the same way.

**Stage AC-2** adds rows in the same pattern: body pins of `branchFn`, `algJumpLattice`, `logFormGerm`, `exclAlg`
perturbed; AC-2c without `hpole`; AC-2a-S without `hTJ` and with `2g`; AC-2a-E with `Z = ∅`; AC-2b-L without the
local logarithms; and the lead's condition (§10.7): AC-2b-g0x, -g0, -sq with the realization sending the integrand
to `−e` or `2e`, and AC-2b-gc's derivative `−e`.

**Stage AC-3** adds rows in the same pattern: body pins of `UnitScales`, `isNotEl` (`ranRel`), `antiGermK`, `CertGerm`,
`IntGerm` (`ranGen`'s `κ'`), `realFormK` perturbed; AC-3a-S without `hyp` and for any answer; AC-3b-S without `hyp`;
AC-3c-S with `Z = ∅` and with `2·Re Fc`; a binder change of AC-3a-U; the AC-3 path tests in `Test/Adr68.lean`, and
one path control (`path_ac3a_li`'s germ changed).

**Stage AC-2a-P** adds rows in the same pattern: AC-2a-P-S with `BranchAlong` weakened to analyticity and without
`hdenJ`; AC-2a-P-E with `Z = ∅`; AC-2a-P-M with `2g` and with `Y` explicit; AC-2a-P-C without `hsep` and with
`Y t₀ = c + 1`; the C5 path test (`path_M4_C5`, `path_logs_C5`, `C5_sep`, `C5`, `inpY5`, two `#guard`s) in
`Test/Adr68.lean`, and one path control (`path_M4_C5`'s answer hypothesis changed).

**Stage AC-4 part 1** adds rows in the same pattern: body pins of `checkSep` (without `D ≠ 0`), `bDer` (off by one),
`gapsOf` (without the last gap), `Gap.sample` (at the lower cell's end), `Gap.set` (`≤`), `ac4Gaps` (`den` dropped)
perturbed; AC4-W without `D(z) ≠ 0`; AC4-G with the sample a zero of `E`, and without `E ≠ 0`; AC4-S with
`Y(sample) = c + 1`; AC4-E with `Z = ∅`; AC4-N with `Y` explicit; AC4-M with `2g`; AC4-R without the real point;
AC4-RX through a complex root; AC4-P without `T > 0`, and with the exponent `1/(n + 1)`; the AC-4 path tests
(`path_C5_gap`, `path_ell_gap`, `path_cub_gap`, their inputs, witnesses and `#guard`s) in `Test/Adr68.lean`, and one
path control (`path_C5_gap`'s answer hypothesis changed).

**Stage AC-4 part 2** adds rows in the same pattern: body pins of `realAlgFn` (`+ Im c·θ`), `realJumpLattice` (`Re c`)
and `ContArgAlg` (without continuity) perturbed; AC4-RF without the real branch, with `F′ = 2·Re g`, and with `Y`
explicit; AC4-RA for `Z = ∅`; AC4-RM through a complex root; the part-2 path tests (`path_C5_real`, `path_cub_real`)
in `Test/Adr68.lean`, and one path control (`path_C5_real`'s answer hypothesis changed).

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
SRC = ROOT / "Test" / "Adr68Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('ElementaryOn pin: without the elementary germ', None,
     'ElementaryOn J F = ∀ s ∈ J, ∃ h : AnalyticAt ℂ F s, IsElementaryGerm (s : ℂ) (mk (s : ℂ) F h.meromorphicAt) := rfl',
     'ElementaryOn J F = ∀ s ∈ J, ∃ h : AnalyticAt ℂ F s, True := rfl', 'a different body'),
    ('ratFnC pin: numerator and denominator swapped', None,
     'ratFnC p z = polyQ p.toRatFunc.num z / polyQ p.toRatFunc.denom z := rfl',
     'ratFnC p z = polyQ p.toRatFunc.denom z / polyQ p.toRatFunc.num z := rfl', 'a different body'),
    ('polyQ pin: evaluated at z + 1', None,
     'polyQ p z = (p.map (algebraMap ℚ ℂ)).eval z := rfl', 'polyQ p z = (p.map (algebraMap ℚ ℂ)).eval (z + 1) := rfl',
     'a different body'),
    ('AC-1-I without the point of J (false for J = ∅)', 'not_elementaryOn_of_germ',
     '∀ {J : Set ℝ} {f : ℂ → ℂ} {s : ℝ} (hs : s ∈ J) (hf', '∀ {J : Set ℝ} {f : ℂ → ℂ} {s : ℝ} (hf',
     'a false statement (J = ∅, s the Gaussian\'s point)'),
    ('positive control 1 on (−1, 1) (no antiderivative of 1/z across 0)', 'elementaryOn_inv',
     ['ElementaryOn (Set.Ioo 0 1) F', 'Set.Ioo (0 : ℝ) 1'], ['ElementaryOn (Set.Ioo (-1) 1) F', 'Set.Ioo (-1 : ℝ) 1'],
     'a false statement'),
    ('positive control 2 for 1/(1 − z²) (a pole at 1)', 'elementaryOn_arctan',
     'deriv F z = 1 / (1 + z ^ 2)', 'deriv F z = 1 / (1 - z ^ 2)', 'a false statement'),
    ('positive control 3 for 1/(z·√(1 + z²)) (a pole at 0)', 'elementaryOn_sqrt',
     'deriv F z = z / sqrtF z', 'deriv F z = z⁻¹ / sqrtF z', 'a false statement'),
    ('AC-1-N with the claim\'s negation dropped (false for e = x)', 'notElementary_germ_of_generated',
     '      e.Defined S X → ¬ HasElementaryIntegralAnyConstants L (e.eval S X))',
     '      e.Defined S X → HasElementaryIntegralAnyConstants L (e.eval S X))', 'a false statement'),
    ('AC-1-N6 for verdict = some true (false for e = x)', 'routeExpr6_notElementary_germ',
     '.verdict = some false)', '.verdict = some true)', 'a false statement'),
    ('AC-1-T without hρ (a non-differential hom)', 'risch_integral_germ',
     ' (hρ : ∀ a, ρ (T.D a) = (ρ a)′)', '', 'a false statement'),
    ('AC-1-K with e and G swapped', 'integrateK_germ',
     '(mk z₀ (cvalL L G) hG.meromorphicAt)′ = mk z₀ (cvalL L e) he.meromorphicAt',
     '(mk z₀ (cvalL L e) he.meromorphicAt)′ = mk z₀ (cvalL L G) hG.meromorphicAt', 'a false statement'),
    ('AC-1-R (a) with the coefficients read as 1 (false for 1/(x² − 1))', 'integrateRational_germ',
     '(c.logs.map fun aG => (aG.1 : M z₀) * ℓ aG.2.toPoly).sum', '(c.logs.map fun aG => ℓ aG.2.toPoly).sum',
     'a false statement'),
    ('AC-1-R (b) with v\'s value for f\'s', 'integrateRational_real',
     'HasDerivAt F (ratFnC f t).re t', 'HasDerivAt F (ratFnC c.v t).re t', 'a false statement'),
    ('AC-1-R (b) without hpole (false for 1/x on (−1, 1))', 'integrateRational_real',
     '\n    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0),', ',', 'a false statement'),
    ('AC-1-I-A without the germ reading hG', 'algC_notElementary_on',
     '(hG : GermHolds hY (.notElementary : AlgResult2 inp))', '', 'a false statement'),
    ('the Gaussian control with the integrand z³ (z⁴/4 is elementary)', 'gaussian_not_elementaryOn',
     'deriv F z = Complex.exp (-z ^ 2)', 'deriv F z = z ^ 3', 'a false statement'),
    # stage AC-2
    ('branchFn pin: /2 for /n (false for n = 3)', None,
     'branchFn T n a c z = c * Complex.exp (Complex.log (polyFn T z / polyFn T a) / n) := rfl',
     'branchFn T n a c z = c * Complex.exp (Complex.log (polyFn T z / polyFn T a) / 2) := rfl', 'a different body'),
    ('algJumpLattice pin: πi for 2πi', None,
     '      w = 2 * Real.pi * Complex.I * Risch.AlgC.cval ρ cu.1} := rfl',
     '      w = Real.pi * Complex.I * Risch.AlgC.cval ρ cu.1} := rfl', 'a different body'),
    ('logFormGerm pin: without the coefficients', None,
     'logFormGerm V terms ℓ = V + (terms.map fun cu => algebraMap ℂ (M z₀) cu.1 * ℓ cu.2).sum := rfl',
     'logFormGerm V terms ℓ = V + (terms.map fun cu => ℓ cu.2).sum := rfl', 'a different body'),
    ('exclAlg pin: without the log arguments\' zeros', None,
     '      kxFn ρ cu.2.den t = 0 ∨ evalFn ρ cu.2 Y t = 0} := rfl', '      kxFn ρ cu.2.den t = 0} := rfl',
     'a different body'),
    ('AC-2c without hpole (false for 1/x on (−1, 1))', 'integrateRational_real_all',
     '\n    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0),', ',', 'a false statement'),
    ('AC-2a-S without hTJ (false on y² = x with g = (3/2)y on (−1, 1): Y jumps at 0, g has no antiderivative)',
     'algAnti_interval', ' (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)', '', 'a false statement'),
    ('AC-2a-S with F an antiderivative of 2g (false on inpI: F − algAntiFn then has derivative g ≢ 0)',
     'algAnti_interval', 'HasDerivAt F (gFn inp Y t) t', 'HasDerivAt F (2 * gFn inp Y t) t', 'a false statement'),
    ('AC-2a-E for every Z (false for Z = ∅ when a log argument vanishes in J)', 'algLogs_exist',
     'J (exclAlg a (branchFn T inp.C.n t₀ c) J) ℓ', 'J ∅ ℓ', 'a false statement'),
    ('AC-2b-L without the local logarithms (false for terms [(1, z)], ℓ = 0)', 'logFormGerm_deriv',
     ' (hℓ : LogBranchesK terms ℓ)', '', 'a false statement'),
    ('AC-2b-g0x: the realization sends F to −e (false where e ≠ 0, e.g. eG at 0: X-S10)', 'g0x_germ6',
     'ι (ρ P.F) = e.eval S (X z₀) ∧', 'ι (ρ P.F) = -e.eval S (X z₀) ∧', 'a false statement'),
    ('AC-2b-g0: the realization sends f to −e (false where e ≠ 0: the ∀R half of the meaning)', 'g0_germ6',
     'ι (R.srcVal (p.toG0 s).src.f) = e.eval S (X z₀) ∧', 'ι (R.srcVal (p.toG0 s).src.f) = -e.eval S (X z₀) ∧',
     'a false statement'),
    ('AC-2b-gc: the antiderivative germ\'s derivative is −e (false where e ≠ 0)', 'gc_germ6',
     '(logFormGerm (ι (R.antider c)) (gcTerms ι R c ts rts) ℓ)′ = e.eval S (X z₀)',
     '(logFormGerm (ι (R.antider c)) (gcTerms ι R c ts rts) ℓ)′ = -e.eval S (X z₀)', 'a false statement'),
    ('AC-2b-sq with the realization over e·2 (binder-free value change; false where e ≠ 0)', 'sq_germ6',
     'ι R.srcVal = e.eval S (X z₀) ∧', 'ι R.srcVal = 2 * e.eval S (X z₀) ∧', 'a false statement'),
    ('UnitScales pin: d ≤ 2 for d = 1', None,
     'UnitScales c = ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d = 1 := rfl',
     'UnitScales c = ∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → d ≤ 2 := rfl', 'a different body'),
    ('isNotEl pin: ranRel with all parts for some part', None,
     '      parts.any fun pr => match pr.2 with | .notElementary => true | _ => false := rfl',
     '      parts.all fun pr => match pr.2 with | .notElementary => true | _ => false := rfl', 'a different body'),
    ('antiGermK pin: coefficients doubled', None,
     'antiGermK z₀ κ\' φ c ℓ ρ = φ c.v + (c.logs.map fun cu => algebraMap ℂ (M z₀) (κ\' cu.1) * ℓ cu.2).sum +',
     'antiGermK z₀ κ\' φ c ℓ ρ = φ c.v + (c.logs.map fun cu => algebraMap ℂ (M z₀) (2 * κ\' cu.1) * ℓ cu.2).sum +',
     'a different body'),
    ('CertGerm pin: the antiderivative germ differentiates to 2g', None,
     '      ∀ ℓ ρ, LogBrK z₀ φ c ℓ → RootBrK z₀ κ\' φ c ρ → (antiGermK z₀ κ\' φ c ℓ ρ)′ = g := rfl',
     '      ∀ ℓ ρ, LogBrK z₀ φ c ℓ → RootBrK z₀ κ\' φ c ρ → (antiGermK z₀ κ\' φ c ℓ ρ)′ = 2 * g := rfl',
     'a different body'),
    ('IntGerm pin: ranGen\'s κ\' not required to extend κ', None,
     '      ∃ κ\' : FQ (k + nEL e₀) →+* ℂ, (∀ c₀, κ\' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀) ∧',
     '      ∃ κ\' : FQ (k + nEL e₀) →+* ℂ, True ∧', 'a different body'),
    ('realFormK pin: Im for Re of the log coefficients', None,
     'realFormK κ\' c V U S θ t = (V t).re + (c.logs.map fun cu => (κ\' cu.1).re * Real.log ‖U cu.2 t‖).sum +',
     'realFormK κ\' c V U S θ t = (V t).re + (c.logs.map fun cu => (κ\' cu.1).im * Real.log ‖U cu.2 t‖).sum +',
     'a different body'),
    ('AC-3a-S without hyp (false at W-3\'s x·log 2 with κ(c₀) = log 2: ADR 0051\'s spike)', 'integrateE_notElementary_germ',
     '\n    (hyp : (integrateE P rel zr pp kummer B rep e₀).Hyp κ S),', ',', 'a false statement'),
    ('AC-3a-S for any answer (false for runE\'s viaP integral on log x at 3: x·log x − x is elementary)',
     'integrateE_notElementary_germ', ' (hne : (integrateE P rel zr pp kummer B rep e₀).isNotEl = true)', '',
     'a false statement'),
    ('AC-3b-S without hyp (false for S2b-C\'s 1/((x − σ₀)(x − c₀)), σ₀ = log 2, at κ c₀ = log 2)',
     'integrateE_integral_germ', '\n    (hyp : (integrateE P rel zr pp kummer B rep e₀).Hyp κ S),', ',',
     'a false statement'),
    ('AC-3c-S with Z = ∅ (false on (−1, 1) for logs [(1, x), (−1, 2x)]: G jumps at 0)', 'realForm_cross_K',
     '∃ Z : Set ℝ, (∀ x ∈ J,', '∃ Z : Set ℝ, Z = ∅ ∧ (∀ x ∈ J,', 'a false statement'),
    ('AC-3c-S with F an antiderivative of 2·Re Fc (false for log x\'s certificate on (1, 2))', 'realForm_cross_K',
     'HasDerivAt F (Fc t).re t', 'HasDerivAt F (2 * (Fc t).re) t', 'a false statement'),
    ('AC-3a-U with rep implicit (binder kind)', 'runE_notElementary_germ_U',
     '∀ {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)\n    (hne',
     '∀ {k : ℕ} {rep : FQRep} (e₀ : ExprK (FQ k)) (hs : S2bIn e₀)\n    (hne', 'binders differ'),
    ('AC-1-R (b) with f implicit (binder kind)', 'integrateRational_real',
     '∀ (f : RatFn ℚ) (c : IntegralCert ℚ)', '∀ {f : RatFn ℚ} (c : IntegralCert ℚ)', 'binders differ'),
    ('AC-2a-P-S with BranchAlong weakened to analytic on J (false: Y = 0 for inpY5 on ℝ, answer v = y: '
     'algAntiFn = 0 while gFn inpY5 0 = −6x(x³ + 1)/E ≢ 0)', 'algAnti_along',
     '(hY : BranchAlong inp.C J Y)', '(hY : ∀ t ∈ J, AnalyticAt ℂ Y (t : ℂ))', 'a false statement'),
    ('AC-2a-P-S without hdenJ (false: ∫ y dx/x on x³ + y³ = 8 over (−1, 1), F ~ 2 log|x| at 0)', 'algAnti_along',
     '    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)\n', '    (a : AlgAntider2)\n',
     'a false statement'),
    ('AC-2a-P-E for every Z (false for Z = ∅ when a log argument vanishes in J)', 'algLogs_exist_along',
     'ContLogAlg a Y J (exclAlg a Y J) ℓ', 'ContLogAlg a Y J ∅ ℓ', 'a false statement'),
    ('AC-2a-P-M with F an antiderivative of 2g (false on inpY5 over ℝ: no log blocks, so F − algAntiFn is constant)',
     'interval_M4_along', 'HasDerivAt F (gFn inp Y t) t', 'HasDerivAt F (2 * gFn inp Y t) t', 'a false statement'),
    ('AC-2a-P-M with Y explicit', 'interval_M4_along', '{Y : ℂ → ℂ} (hY', '(Y : ℂ → ℂ) (hY', 'a binder change'),
    ('AC-2a-P-C without hsep (false: no branch through y = 0 at x = 0 on y² = x, ADR 0067 no_along_sq)',
     'interval_M4_sep', ' (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable)', '', 'a false statement'),
    ('AC-2a-P-C with Y t₀ = c + 1 (false: Y t₀ is a root of f(t₀, ·); inpY5, t₀ = 0, c = 1: 2³ ≠ 1)',
     'interval_M4_sep', 'BranchAlong inp.C J Y ∧ Y t₀ = c ∧', 'BranchAlong inp.C J Y ∧ Y t₀ = c + 1 ∧',
     'a false statement'),
('AC-4 checkSep pin without D ≠ 0', None,
     '    | d :: rest => if d != 0 && rest.all (· == 0) then some d else none) := rfl',
     '    | d :: rest => if rest.all (· == 0) then some d else none) := rfl', 'a different body'),
    ('AC-4 bDer pin with exponent i (off by one)', None,
     'bDer p = (p.drop 1).zipIdx.map fun (c, i) => CompPoly.CPolynomial.C ((i + 1 : ℕ) : ℚ) * c := rfl',
     'bDer p = (p.drop 1).zipIdx.map fun (c, i) => CompPoly.CPolynomial.C ((i : ℕ) : ℚ) * c := rfl', 'a different body'),
    ('AC-4 gapsOf pin without the last gap', None,
     "      [⟨some ((c :: cs).getLast (List.cons_ne_nil _ _)), none⟩] := rfl", '      [] := rfl', 'a different body'),
    ('AC-4 Gap.sample pin at the lower cell\'s upper end', None,
     "Gap.sample ⟨some a, some b⟩ = (cellUpper a + cellLower b) / 2 := rfl", "Gap.sample ⟨some a, some b⟩ = cellUpper a := rfl",
     'a different body'),
    ('AC-4 Gap.set pin with ≤ for the lower root', None,
     '{x | (∀ a, g.lo = some a → cellRoot E a < x) ∧', '{x | (∀ a, g.lo = some a → cellRoot E a ≤ x) ∧', 'a different body'),
    ('AC-4 ac4Gaps pin with E := D (den dropped)', None, '    let E := D * inp.den\n', '    let E := D\n',
     'a different body'),
    ('AC4-W without D(z) ≠ 0 (false: y² = x with A = −1, B = y/2 gives D = x, accepted; at z = 0 the fibre y² is not '
     'separable)', 'checkSep_sound', '{z : ℂ}\n    (hz : polyFn D z ≠ 0),', '{z : ℂ},', 'a false statement'),
    ('AC4-G with the sample a zero of E (false: E = x² + 1 has the one gap ℝ, sample 0, E(0) = 1)', 'gaps_spec',
     '((g.sample : ℚ) : ℝ) ∈ g.set E ∧', '(toR E).eval ((g.sample : ℚ) : ℝ) = 0 ∧', 'a false statement'),
    ('AC4-G without E ≠ 0 (false for E = 0: its one gap ℝ is all zeros)', 'gaps_spec', '∀ {E : PQ} (hE : E ≠ 0),',
     '∀ {E : PQ},', 'a false statement'),
    ('AC4-S with Y(sample) = c + 1 (false: Y(sample) is a root; C5 with w5: one gap, sample 0, c = 1, 2³ ≠ 1)',
     'interval_gap', 'BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧\n      let Z',
     'BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c + 1 ∧\n      let Z', 'a false statement'),
    ('AC4-E for every Z (false for Z = ∅ when a log argument vanishes in the gap)', 'logs_exist_gap',
     'ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ', 'ContLogAlg a Y (g.set E) ∅ ℓ', 'a false statement'),
    ('AC4-N with Y explicit', 'notElementary_gap', '{Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y),\n    ¬',
     '(Y : ℂ → ℂ) (hY : BranchAlong inp.C (g.set E) Y),\n    ¬', 'a binder change'),
    ('AC4-M (milestone 4) with F an antiderivative of 2g (false on C5: no log blocks, F − algAntiFn constant)',
     'interval_gap_M4', 'HasDerivAt F (gFn inp Y t) t', 'HasDerivAt F (2 * gFn inp Y t) t', 'a false statement'),
    ('AC4-R without the real point (false: on C5 at 0 the branch through e^{2πi/3}, a root of y³ − 1, is not real)',
     'branchAlong_real', '(ht₀ : t₀ ∈ J)\n    (hre : (Y t₀).im = 0),', '(ht₀ : t₀ ∈ J),', 'a false statement'),
    ('AC4-RX through a complex root (false: Y t₀ = c real is impossible for c = e^{2πi/3})', 'real_branch_exists',
     '{c : ℝ}\n    (hc : (fibreC inp.C t₀).IsRoot (c : ℂ)),', '{c : ℂ}\n    (hc : (fibreC inp.C t₀).IsRoot c),',
     'a false statement'),
    ('AC4-P without T > 0 (false: on y² = −1, Y² = −1 has no real value)', 'positive_root_along',
     '(hJc : IsPreconnected J) (hpos : ∀ t ∈ J, 0 < (toR T).eval t),', '(hJc : IsPreconnected J),', 'a false statement'),
    ('AC4-P with the exponent 1/(n + 1) (false: on y² = 4, 4^(1/3) is not a root)', 'positive_root_along',
     '((toR T).eval t) ^ ((1 : ℝ) / inp.C.n)', '((toR T).eval t) ^ ((1 : ℝ) / (inp.C.n + 1))', 'a false statement'),
    ('AC-4 realAlgFn pin with + Im c·θ', None,
     "      (b.2.map fun cu => (Risch.AlgC.cval ρ cu.1).re * Real.log ‖evalFn ρ cu.2 Y t‖ -\n        (Risch.AlgC.cval ρ cu.1).im * θ b ρ cu t).sum).sum := rfl",
     "      (b.2.map fun cu => (Risch.AlgC.cval ρ cu.1).re * Real.log ‖evalFn ρ cu.2 Y t‖ +\n        (Risch.AlgC.cval ρ cu.1).im * θ b ρ cu t).sum).sum := rfl", 'a different body'),
    ('AC-4 realJumpLattice pin with Re c', None,
     "∃ ρ ∈ Risch.GCInt.rootsZ ℂ b.1, ∃ cu ∈ b.2, w = -(2 * Real.pi) * (Risch.AlgC.cval ρ cu.1).im} := rfl",
     "∃ ρ ∈ Risch.GCInt.rootsZ ℂ b.1, ∃ cu ∈ b.2, w = -(2 * Real.pi) * (Risch.AlgC.cval ρ cu.1).re} := rfl",
     'a different body'),
    ('AC-4 ContArgAlg pin without continuity', None,
     "      ContinuousOn (θ b ρ cu) (J \\ Z) ∧\n        ∀ t ∈ J \\ Z, evalFn ρ cu.2 Y t = ‖evalFn ρ cu.2 Y t‖ * Complex.exp (θ b ρ cu t * Complex.I) := rfl",
     "      True ∧\n        ∀ t ∈ J \\ Z, evalFn ρ cu.2 Y t = ‖evalFn ρ cu.2 Y t‖ * Complex.exp (θ b ρ cu t * Complex.I) := rfl",
     'a different body'),
    ('AC4-RF without the real branch (false: on C5 the branch through e^{2πi/3} at 0 makes gFn inpY5 Y non-real)',
     'real_interval_gap', ' (hre : ∀ t ∈ g.set E, (Y t).im = 0),', ',', 'a false statement'),
    ('AC4-RF with F′ = 2·Re g (false on C5 over ℝ: no log blocks, so F − realAlgFn is constant)', 'real_interval_gap',
     'HasDerivAt F (gFn inp Y t).re t', 'HasDerivAt F (2 * (gFn inp Y t).re) t', 'a false statement'),
    ('AC4-RF with Y explicit', 'real_interval_gap', '{Y : ℂ → ℂ} (hY : BranchAlong', '(Y : ℂ → ℂ) (hY : BranchAlong',
     'a binder change'),
    ('AC4-RA for Z = ∅ (false: a log argument u = x on a gap through 0 has an argument jumping by π at 0)',
     'args_exist_gap', 'ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ', 'ContArgAlg a Y (g.set E) ∅ θ',
     'a false statement'),
    ('AC4-RM through a complex root (false: a real branch cannot take the value e^{2πi/3})', 'real_interval_gap_runs',
     '{c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)),',
     '{c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c),', 'a false statement'),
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
          ('whitespace only', 'theorem integrateK_germ :', 'theorem  integrateK_germ :')]

# (file, a statement from `theorem` to `:=`, or a `#guard` line)
T = 'Test/Adr68.lean'
PATHS = [(T, s) for s in ['theorem elementaryOn_empty (F : ℂ → ℂ) : ElementaryOn ∅ F :=', 'theorem inv_elementary_germ :\n    ∃ g : M ((1 / 2 : ℝ) : ℂ), IsElementaryGerm ((1 / 2 : ℝ) : ℂ) g ∧\n      g′ = mk ((1 / 2 : ℝ) : ℂ) (fun z => z⁻¹) inv_an.meromorphicAt := by', 'theorem path_rat_log (c : IntegralCert ℚ) (h : integrateRational fLog = .integral c) :\n    let Z := {t ∈ Set.Ioo (-1 : ℝ) 1 | ∃ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t = 0}\n    Z.Finite ∧ ∃ F : ℝ → ℝ, (∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (ratFnC fLog t).re t) ∧\n      ∃ C : ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1 \\ Z,\n        F t = (ratFnC c.v t).re +\n          (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by', 'theorem path_routed_gauss (hv : (routeExpr6 pr0 pr20 prF0 prG0 eGauss).verdict = some false) :\n    ¬ ∃ F : ℂ → ℂ, ElementaryOn Set.univ F ∧\n      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = Complex.exp (-(z * z)) := by', 'theorem path_integrateK (c : RepCertK) (o : RepOutK QI) (hrep : repOfK (ExprK.add cosK sinK) c = .ok o)\n    (hid : ∃ ve vG, o.get ((ExprK.add cosK sinK).subterms.idxOf cosK) = some ve ∧\n      o.get ((ExprK.add cosK sinK).subterms.idxOf sinK) = some vG ∧ o.T.D vG = ve)\n    (h : integrateK cosK sinK = .integral c o hrep hid) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)\n    (hk : KHypsK (ExprK.add cosK sinK) z₀ L D) :\n    ∃ (he : AnalyticAt ℂ (cvalL L cosK) z₀) (hG : AnalyticAt ℂ (cvalL L sinK) z₀),\n      (mk z₀ (cvalL L sinK) hG.meromorphicAt)′ = mk z₀ (cvalL L cosK) he.meromorphicAt :=', '#guard isIntegral (integrateRational fLog)', '#guard isIntegral (integrateRational fInv)', '#guard (routeExpr6 pr0 pr20 prF0 prG0 eGauss).verdict == some false', '#guard match integrateK cosK sinK with | .integral .. => true | _ => false', 'theorem path_rat_log_all (c : IntegralCert ℚ) (h : integrateRational fLog = .integral c) :\n    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) ∧\n    ∃ F : ℝ → ℝ, (∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (ratFnC fLog t).re t) ∧ ∃ C : ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,\n      F t = (ratFnC c.v t).re +\n        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by', "theorem path_rat_log_all' (c : IntegralCert ℚ) (h : integrateRational fLog = .integral c) :\n    (∀ t ∈ Set.Ioo (2 : ℝ) 3, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) ∧\n    ∃ F : ℝ → ℝ, (∀ t ∈ Set.Ioo (2 : ℝ) 3, HasDerivAt F (ratFnC fLog t).re t) ∧ ∃ C : ℝ, ∀ t ∈ Set.Ioo (2 : ℝ) 3,\n      F t = (ratFnC c.v t).re +\n        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by", 'theorem branchFn_C3_branch :\n    ∃ h : AnalyticAt ℂ (branchFn (-(ofList [-1, 0, 0, -1])) 2 0 1) 0,\n      CurveBranch (0 : ℂ) inpN (mk (0 : ℂ) _ h.meromorphicAt) := by', 'theorem path_M3_interval (a : AlgAntider2) (h3 : Risch.AlgC.M3.integrateM3 inpI = .integral a) :\n    let Y := branchFn (-(ofList [-1, 0, 0, -1])) inpI.C.n 0 1\n    let Z := exclAlg a Y (Set.Ioi (-1 / 2))\n    (∀ x ∈ Set.Ioi (-1 / 2 : ℝ), ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧\n    ∃ F : ℝ → ℂ, (∀ t ∈ Set.Ioi (-1 / 2 : ℝ), HasDerivAt F (gFn inpI Y t) t) ∧\n      ∀ ℓ, ContLogAlg a Y (Set.Ioi (-1 / 2)) Z ℓ →\n        ∀ t₁ ∈ Set.Ioi (-1 / 2 : ℝ) \\ Z, ∀ t₂ ∈ Set.Ioi (-1 / 2 : ℝ) \\ Z,\n          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by', 'theorem path_g0x_branch (P : G0XProblem) (hP : toG0X eG = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)\n    (hr : routeExpr6 pr0 pr20 prF0 prG0 eG = .base (.base (.g0x (.integral P hP v c₀ w)))) :\n    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M ((0 : ℝ) : ℂ)),\n      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ ρ : Lvl 1 →+* K,\n        ι (ρ P.F) = mk ((0 : ℝ) : ℂ) Fpos Fpos_an.meromorphicAt ∧ ι (ρ (Lvl.x 1)) = X ((0 : ℝ) : ℂ) ∧\n        ∀ ℓ, LogBranchesK (g0xTerms (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩) ℓ →\n          (logFormGerm (g0xValue (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩)\n            (g0xTerms (ι.toRingHom.comp ρ) ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩) ℓ)′ =\n            mk ((0 : ℝ) : ℂ) Fpos Fpos_an.meromorphicAt := by', 'theorem path_g0x_not_other (P : G0XProblem) (hP : toG0X eG = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)\n    (hr : routeExpr6 pr0 pr20 prF0 prG0 eG = .base (.base (.g0x (.integral P hP v c₀ w)))) :\n    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M ((0 : ℝ) : ℂ))\n      (ρ : Lvl 1 →+* K), ι (ρ P.F) ≠ mk ((0 : ℝ) : ℂ) (fun z => -Fpos z) negFpos_an.meromorphicAt := by', '#guard match Risch.AlgC.M3.integrateM3 Risch.Analytic.A8.inpI with | .integral _ => true | _ => false', '#guard tag6 (routeExpr6 pr0 pr20 prF0 prG0 eG) == "g0x integral"']]
PATHS += [(T, s) for s in ['theorem path_ac3a_li\n    (hne : (runE (towerBuilderFQ 0) repT true eLi).isNotEl = true)\n    (hcase : match runE (towerBuilderFQ 0) repT true eLi with\n      | .viaP .. | .ranAbs .. => True\n      | _ => False)\n    (κ : FQ 0 →+* ℂ) (hκ : RealK κ) :\n    ¬ ∃ g : M ((3 : ℝ) : ℂ), IsElementaryGerm ((3 : ℝ) : ℂ) g ∧\n      g′ = mk ((3 : ℝ) : ℂ) (fun z => (Complex.log z)⁻¹) (log_an3.inv log3_ne).meromorphicAt := by', 'theorem path_ac3b_log\n    (hcase : match runE (towerBuilderFQ 0) repT true eLog with\n      | .viaP .. | .ranAbs .. => True\n      | _ => False)\n    (κ : FQ 0 →+* ℂ) (hκ : RealK κ) :\n    (runE (towerBuilderFQ 0) repT true eLog).IntGerm κ ((3 : ℝ) : ℂ) (cS 3) :=', 'theorem eLi_S2bIn : S2bIn eLi := by', 'theorem eLi_germ (κ : FQ 0 →+* ℂ) :\n    eLi.eval ((algebraMap ℂ (M ((3 : ℝ) : ℂ))).comp κ) (cS 3) (X ((3 : ℝ) : ℂ)) =\n      mk ((3 : ℝ) : ℂ) (fun z => (Complex.log z)⁻¹) (log_an3.inv log3_ne).meromorphicAt := by', '#guard runEKind eLi == "viaP notElementary"', '#guard (runE (towerBuilderFQ 0) repT true eLi).isNotEl', '#guard runEKind eLog == "viaP integral"', '#guard runEKind eGen == "gen integral"', '#guard ansUnitB eGen', '#guard unitScalesB cert1', '#guard !unitScalesB cert2']]
PATHS += [(T, s) for s in ['theorem path_M4_C5 (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧\n      ∃ F : ℝ → ℂ, ∀ t : ℝ, HasDerivAt F (gFn inpY5 Y t) t := by', 'theorem path_logs_C5 (a : AlgAntider2) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧\n      ∃ ℓ, ContLogAlg a Y Set.univ (exclAlg a Y Set.univ) ℓ := by', 'theorem C5_sep (t : ℝ) : (fibreC C5 t).Separable := by', 'def C5 : Curve := ⟨3, [pXK ^ 3 - 1, pXK, 0]⟩', 'def inpY5 : AlgInput := ⟨C5, [-6 * pXK * (pXK ^ 3 + 1), pXK ^ 2 * (27 * pXK ^ 3 - 25), -9 * (pXK ^ 3 + 1)],\n  27 * pXK ^ 6 - 50 * pXK ^ 3 + 27⟩', '#guard Risch.AlgC.M4.classPB inpY5.C', '#guard match Risch.AlgC.M4.P8.integrateM4 inpY5 with | .integral a => a.blocks.isEmpty | _ => false']]
T2 = 'Test/Adr68Routes.lean'
PATHS += [(T2, s) for s in ['theorem path_sq (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)\n    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)\n    (hr : routeExpr6 pr pr2 prF0 prG0 e = .base (.base (.base (.base (.sq p hp s (.integral c hc)))))) :\n    ∃ (F₀ : ℂ → ℂ) (hF₀ : AnalyticAt ℂ F₀ ((1 / 2 : ℝ) : ℂ)),\n      (∀ᶠ t : ℝ in 𝓝 (1 / 2), F₀ t = (realValAt t e : ℂ)) ∧\n      ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M ((1 / 2 : ℝ) : ℂ)),\n        (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : SqRealization (p.toSq s) ℂ K,\n          ι R.srcVal = mk _ F₀ hF₀.meromorphicAt ∧\n          ∀ ℓ, LogBranchesK (sqTerms ι R c) ℓ →\n            (logFormGerm (sqValue ι R c) (sqTerms ι R c) ℓ)′ = mk _ F₀ hF₀.meromorphicAt := by', 'theorem path_g0k (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)\n    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)\n    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)\n    (hr : routeExpr6 pr pr2 prF0 prG0 e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi)))))) :\n    ∃ (F₀ : ℂ → ℂ) (hF₀ : AnalyticAt ℂ F₀ ((1 / 2 : ℝ) : ℂ)),\n      (∀ᶠ t : ℝ in 𝓝 (1 / 2), F₀ t = (realValAt t e : ℂ)) ∧\n      ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (_ : CharZero K)\n        (ι : K →ₐ[ℂ] M ((1 / 2 : ℝ) : ℂ)), (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : OrigRealizationK (p.toG0K o.s) ℂ K,\n          ι (R.srcVal (p.toG0K o.s).src.f) = mk _ F₀ hF₀.meromorphicAt ∧\n          ∀ ℓ, LogBranchesK (g0kTerms ι R ic) ℓ →\n            (logFormGerm (ι (R.ρ (ofRatFnK ic.v))) (g0kTerms ι R ic) ℓ)′ = mk _ F₀ hF₀.meromorphicAt := by', 'theorem path_g0f (inp : G0FInput) (c : G0FCert) (hc : checkG0F inp c = true)\n    (ics : List (Σ fa : Factor, CheckedIC fa))\n    (hr : routeExpr6 pr0 pr20 prFA prG0 eA = .base (.g0f inp (.integral c hc ics))) :\n    ∃ (F₀ : ℂ → ℂ) (hF₀ : AnalyticAt ℂ F₀ ((0 : ℝ) : ℂ)),\n      (∀ᶠ t : ℝ in 𝓝 0, F₀ t = (realValAt t eA : ℂ)) ∧\n      ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M ((0 : ℝ) : ℂ)),\n        (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : G0FRealization inp ℂ K,\n          ι R.srcVal = mk _ F₀ hF₀.meromorphicAt ∧ ι (R.ev (Lvl.x 0)) = Risch.Analytic.X ((0 : ℝ) : ℂ) ∧\n          ∃ q ∈ ics, ∃ ρ : Lvl 0 →+* K, ρ q.1.W = R.srcVal ∧\n            ∀ ℓ, LogBranchesK (certTerms (ι.toRingHom.comp ρ) q.2.1) ℓ →\n              (logFormGerm (ι (ρ q.2.1.v)) (certTerms (ι.toRingHom.comp ρ) q.2.1) ℓ)′ = mk _ F₀ hF₀.meromorphicAt := by', '#guard tag6 (routeExpr6 pr pr2 prF0 prG0 e) == "sq integral"', '#guard tag6 (routeExpr6 pr pr2 prF0 prG0 e) == "g0k integral"', '#guard tag6 (routeExpr6 pr0 pr20 prFA prG0 eA) == "g0f integral"']]
PATHS += [(T, s) for s in ['theorem path_C5_gap (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps inpY5 w5 = some (E, gs)) (hg : (⟨none, none⟩ : Gap) ∈ gs) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧\n      ∃ F : ℝ → ℂ, ∀ t : ℝ, HasDerivAt F (gFn inpY5 Y t) t := by', 'theorem path_ell_gap (h3 : Risch.AlgC.M3.integrateM3 inpEll = .notElementary) {E : PQ} {gs : List Gap}\n    (hw : ac4Gaps inpEll wEll = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ}\n    (hY : BranchAlong inpEll.C (g.set E) Y) :\n    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inpEll Y z :=', 'theorem path_cub_gap (a : AlgAntider2) (h0 : Risch.GC.C6c.integrateMC0 inpCub = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps inpCub wCub = some (E, gs)) {g : Gap} (hg : g ∈ gs) {r : ℂ}\n    (hr : (fibreC inpCub.C (((g.sample : ℚ) : ℝ) : ℂ)).IsRoot r) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpCub.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = r ∧\n      ∃ F : ℝ → ℂ, ∀ t ∈ g.set E, HasDerivAt F (gFn inpCub Y t) t := by', 'def wEll : SepWit := ⟨[c (-4)], [0, c 2]⟩', 'def wCub : SepWit := ⟨[c (-3)], [0, 1]⟩', 'def inpEll : AlgInput := ⟨Cell2, [0, 1], pX⟩', 'def inpCub : AlgInput := ⟨Ccub, [0, pX], 1⟩', '#guard checkSep C5 w5 = some D5', '#guard checkSep C5 ⟨[0], []⟩ = none', '#guard match Risch.AlgC.M3.integrateM3 inpEll with | .notElementary => true | _ => false', '#guard match Risch.GC.C6c.integrateMC0 inpCub with | .integral _ => true | _ => false', '#guard (ac4Gaps inpY5 w5).map (·.2) = some [⟨none, none⟩]', '#guard sepWitOf Crep = none']]
PATHS += [(T, s) for s in ['theorem path_C5_real (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps inpY5 w5 = some (E, gs)) (hg : (⟨none, none⟩ : Gap) ∈ gs) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧ (∀ t : ℝ, (Y t).im = 0) ∧\n      ∃ F : ℝ → ℝ, ∀ t : ℝ, HasDerivAt F (gFn inpY5 Y t).re t ∧ (gFn inpY5 Y t).im = 0 := by', 'theorem path_cub_real (a : AlgAntider2) (h0 : Risch.GC.C6c.integrateMC0 inpCub = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps inpCub wCub = some (E, gs)) {g : Gap} (hg : g ∈ gs) {r : ℝ}\n    (hr : (fibreC inpCub.C (((g.sample : ℚ) : ℝ) : ℂ)).IsRoot (r : ℂ)) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpCub.C (g.set E) Y ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧\n      ∃ F : ℝ → ℝ, ∀ t ∈ g.set E, HasDerivAt F (gFn inpCub Y t).re t ∧ (gFn inpCub Y t).im = 0 := by']]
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
    t = texts[T]
    controls = [
        ("path_routed_gauss's integrand changed",
         '      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = Complex.exp (-(z * z)) := by',
         '      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = Complex.exp (z * z) := by'),
        ("path_rat_log's interval changed", 'let Z := {t ∈ Set.Ioo (-1 : ℝ) 1 |', 'let Z := {t ∈ Set.Ioo (-2 : ℝ) 2 |'),
        ("a #guard dropped", '#guard isIntegral (integrateRational fInv)\n', ''),
        ("path_ac3a_li's germ changed (log z for 1/log z)",
         '      g′ = mk ((3 : ℝ) : ℂ) (fun z => (Complex.log z)⁻¹) (log_an3.inv log3_ne).meromorphicAt := by',
         '      g′ = mk ((3 : ℝ) : ℂ) (fun z => Complex.log z) log_an3.meromorphicAt := by'),
        ("path_M4_C5's answer hypothesis changed (integrateM3 for integrateM4)",
         '(h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) :\n    ∃ Y : ℂ → ℂ, BranchAlong',
         '(h4 : Risch.AlgC.M3.integrateM3 inpY5 = .integral a) :\n    ∃ Y : ℂ → ℂ, BranchAlong'),
        ("path_C5_gap's answer hypothesis changed (integrateM3 for integrateM4)",
         'theorem path_C5_gap (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a)',
         'theorem path_C5_gap (a : AlgAntider2) (h4 : Risch.AlgC.M3.integrateM3 inpY5 = .integral a)'),
        ("path_C5_real's answer hypothesis changed (integrateM3 for integrateM4)",
         'theorem path_C5_real (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a)',
         'theorem path_C5_real (a : AlgAntider2) (h4 : Risch.AlgC.M3.integrateM3 inpY5 = .integral a)'),
        ("path_g0x_branch's branch changed", '        ι (ρ P.F) = mk ((0 : ℝ) : ℂ) Fpos Fpos_an.meromorphicAt ∧',
         '        ι (ρ P.F) = mk ((0 : ℝ) : ℂ) (fun z => -Fpos z) negFpos_an.meromorphicAt ∧'),
    ]
    for name, old, new in controls:
        bad = t.replace(old, new, 1)
        if bad == t or not path_check({**texts, T: bad}):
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
    f = d / "Adr68Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr68_statements-", dir=SCRATCH))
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
        print("Adr68Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr68Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 8 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
