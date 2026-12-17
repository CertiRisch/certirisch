"""Negative control for Test/Adr69Statements.lean, and the path-test statement check (run: python3 scripts/test_adr69_statements.py).

`Test/Adr69Statements.lean` restates ADR 0069's stage-R1 statements (the definite-integral framework DI-G/GC and its
instances for A6c, the trig route, AC-2a-P and AC-2a; Rioboo step 1's R-D, R-A, R-E, R-F), each in `∀`-form proved by
the repository theorem of the same name, with `type_of%` `rfl` and `#same_binders` comparisons, and pins of D-RC
`RiobooChain` (its constructors' types and its recursor's type) and D-AS `atanSum` (its body). This script shows the check has teeth (CLAUDE.md
rules 9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. Every statement perturbation is a false statement (the reason is given; checklist item 12) or a
binder change, and every pin perturbation is type-correct with a different value. On the pattern of
`scripts/test_adr68_statements.py`. Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr69_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails.

Stage A6d-1b adds pins of D-FF `floorForm` and D-OS `oddSign`, its four statements, and path pins on
`Test/Adr69A6d1b.lean` and `Test/Kernel/Adr66Trig.lean` (`path_floor_period`).

Item 1 (improper integrals, §17) adds copies of I-G, I-R, I-T, 6 controls, and path pins on
`Test/Adr69Improper.lean` and `path_improper`.

Stage A6e-1 (§18) adds pins of D-L, D-F, D-H and `FormB`, copies of its fifteen built statements and of the
`hnz` discharges and their corollaries, 9 controls, and path pins on `Test/Adr69A6e1.lean` and the three
A7 kernel files (`path_hyp_along`, `path_hypB_along`, `path_hypK_along`). A6e-E′/A6e-RE (§19.3, signed off
§19.5) add pins of `EAlong` and `RAlong`, copies of their twelve statements, 3 controls, and the path pins of
`path_hyp_e_along` and `kernel_condsOK`.

Stage R2-Q (§20, signed off §20.6) adds pins of its checkers' definitions (`qmul`, `qnorm`, `toRd`,
`checkChainQ`, `dmul`, `dpow`, `dEval`, `toCd`, `checkRootsQ`, `partAQ`, `partBQ`, `nonzeroPolysQ`,
`checkRootWQ`, `checkRiobooQ`, `checkPos`, `checkNz`, `polyOf`, `checkCondL`, `RiobooCertQL.toQ`,
`checkRiobooQL`), copies of its soundness lemmas and of R2Q-I, R2Q-L, R2Q-T, 10 controls, and path pins on
`Test/Adr69R2Q.lean` (its `#guard`s) and `path_floor_checked`.

Stage U4 (§25, signed off §25.8) adds pins of R2-B's checker bodies (`moebP`, `checkPosB`, `checkNzB`,
`checkCondB`, `RiobooCertQB.toQ`, `checkRiobooQB`), copies of `evalR_moebP`, the soundness lemmas, R2Q-B, T-I
(three certificate kinds) and T-X, 5 controls, and path pins on `Test/Adr69U4.lean`.
Stage A6e-2 (§24, signed off §25.8) adds copies of A6e-2-F, -R, -T, 5 controls, and path pins on
`Test/Adr69A6e2.lean` and `Test/Kernel/Adr69A6e2T.lean`.
Stage τ (§28, signed off §28.8) adds pins of D-τN and D-τT, copies of its signed statements (less the false
`rootFn_rational`) and of τ-N′ `rootFn_rational'`, `comp_hnz'`, `rootFn_rational_den` (signed off §28.10), 11 controls, and path pins on
`Test/Adr69Tau.lean`.

Stage sq (§29, signed off §29.11) adds pins of D-SA … D-SX (`compV`, `compT` per constructor), copies of its nine signed
statements and of the five Hyp-Re corollaries (signed by shape), 8 controls (among them Sq-RE with the router's answer
decoupled from its checks, §29.11's condition), and path pins on `Test/Adr69Sq.lean` and `Test/Kernel/Adr69Sq*.lean`.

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

**The path-test statement check.** `path_check` asserts that the path tests' statements (from `theorem` to `:=`)
and the `#guard` line occur verbatim in `Test/Adr69.lean`, exactly once. Its negative controls: `bronstein_integral`'s
value changed, `path_rioboo_of`'s value changed, and the `#guard` dropped must each fail it. Stage R2 adds rows
for the checker's pins (each a different body) and its statements, and path pins on `Test/Adr69R2.lean` (the honest
certificates, the R2-I path tests, the four sharper forgeries).

Not a control: R-F without `hab` (no excluded point between `a` and `b`). With chains, Rioboo's arguments are continuous
through excluded points and the log terms combine analytically there (A6c-K), so that statement is expected to be
true; it is the exact-definite-integral stage's content (ADR 0069 §11), not a false perturbation.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr69Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('RiobooChain pin: step with B·D + A·C = G', None,
     'G ≠ 0 → G ∣ A → G ∣ B → B * D - A * C = G →', 'G ≠ 0 → G ∣ A → G ∣ B → B * D + A * C = G →', 'a different type'),
    ('RiobooChain pin: div without B ≠ 0', None,
     '∀ {A B P : ℝ[X]}, B ≠ 0 → A = P * B → Risch.Analytic.A6r.RiobooChain A B [P] := rfl',
     '∀ {A B P : ℝ[X]}, A = P * B → Risch.Analytic.A6r.RiobooChain A B [P] := rfl', 'a different type'),
    ('RiobooChain pin: swap from (B, A)', None,
     '∀ {A B : ℝ[X]} {Ps : List ℝ[X]}, Risch.Analytic.A6r.RiobooChain (-B) A Ps →',
     '∀ {A B : ℝ[X]} {Ps : List ℝ[X]}, Risch.Analytic.A6r.RiobooChain B A Ps →', 'a different type'),
    ('atanSum pin: arctan dropped', None,
     'Risch.Analytic.A6r.atanSum Ps x = (Ps.map fun P => Real.arctan (P.eval x)).sum := rfl',
     'Risch.Analytic.A6r.atanSum Ps x = (Ps.map fun P => P.eval x).sum := rfl', 'a different body'),
    ('DI-G with the λ = 0 clause unconditional (false: f = 0, F = 0, G the step at 0, Z = {0}, Λ = ⊤ on (−1, 1))',
     'integral_eq_lattice', '      (Set.uIcc a b ∩ Z = ∅ → ∫ x in a..b, f x = G b - G a)',
     '      (∫ x in a..b, f x = G b - G a)', 'a false statement'),
    ('DI-GC with Λ = ⊥ (false: the same step, complex)', 'integral_eq_latticeC',
     '(∃ l ∈ Λ, ∫ x in a..b, f x = G b - G a + l)', '(∃ l ∈ (⊥ : AddSubgroup ℂ), ∫ x in a..b, f x = G b - G a + l)',
     'a false statement'),
    ('DI-A6c with jumpLattice c replaced by ⊥ (false: for 1/(x² + 1) with Z = {0} and θ shifted by 2π on (0, ∞), G_ℝ jumps by −2π·Im α ≠ 0 while the integral is continuous)',
     'realForm_integral_all', '(∃ l ∈ jumpLattice c, ∫ x in a..b, realValAt x e',
     '(∃ l ∈ (⊥ : AddSubgroup ℝ), ∫ x in a..b, realValAt x e', 'a false statement'),
    ('DI-T for 2·Re (false for 1/(2 + cos x) on (−π/2, π/2): the integral of 2g is not that of g)',
     'trig_integral_all', ['      ∫ x in a..b, (cvalL L e x).re = realForm c V U S θ b - realForm c V U S θ a + l)',
                           '        ∫ x in a..b, (cvalL L e x).re = realForm c V U S θ b - realForm c V U S θ a)'],
     ['      ∫ x in a..b, 2 * (cvalL L e x).re = realForm c V U S θ b - realForm c V U S θ a + l)',
      '        ∫ x in a..b, 2 * (cvalL L e x).re = realForm c V U S θ b - realForm c V U S θ a)'], 'a false statement'),
    ('DI-A for 2·gFn (false on AC-2a-P\'s C5 path over ℝ: no log blocks, so λ = 0 and ∫ 2g ≠ ∫ g)',
     'algAnti_along_integral', '      ∫ x in t₁..t₂, gFn inp Y x = algAntiFn a Y ℓ t₂ - algAntiFn a Y ℓ t₁ + l)',
     '      ∫ x in t₁..t₂, 2 * gFn inp Y x = algAntiFn a Y ℓ t₂ - algAntiFn a Y ℓ t₁ + l)', 'a false statement'),
    ('R-D with the sign flipped (false at x = 1 for p. 64\'s chain: f(1) = 4/5)', 'RiobooChain.hasDerivAt',
     '((B.eval x * (derivative A).eval x - A.eval x * (derivative B).eval x)',
     '((A.eval x * (derivative B).eval x - B.eval x * (derivative A).eval x)', 'a false statement'),
    ('R-A without h0 (false: A = B = X on (−1, 1), contArg_XX_false)', 'RiobooChain.contArg',
     '\n    (h0 : ∀ x ∈ J, A.eval (g x) ≠ 0 ∨ B.eval (g x) ≠ 0),', ',', 'a false statement'),
    ('R-A with g explicit', 'RiobooChain.contArg', '{g : ℝ → ℝ} (hg', '(g : ℝ → ℝ) (hg', 'a binder change'),
    ('R-E without B ≠ 0 (false: (0, 0) has no chain, no_chain_zero)', 'riobooChain_exists',
     ' (hB : B ≠ 0)', '', 'a false statement'),
    ('R-F with S = A − iB (false for Bronstein\'s (2.14): the result is −(arctan 5 + arctan 8) < 0 < ∫)',
     'realForm_rioboo_integral', '(((B rs α).eval s : ℝ) : ℂ) * Complex.I)',
     '(((B rs α).eval s : ℝ) : ℂ) * -Complex.I)', 'a false statement'),
    ('R2 pin: checkChain div without B ≠ 0', None,
     'example (A B P : Poly ℚ) : checkChain A B (.div P) = if B ≠ 0 ∧ A = P * B then some [P] else none := rfl',
     'example (A B P : Poly ℚ) : checkChain A B (.div P) = if A = P * B then some [P] else none := rfl', 'a different body'),
    ('R2 pin: checkChain step without the Bézout identity', None,
     '    if G ≠ 0 ∧ A = G * qa ∧ B = G * qb ∧ B * D - A * C = G ∧ A * D + B * C = P * G then\n      (checkChain D C w)',
     '    if G ≠ 0 ∧ A = G * qa ∧ B = G * qb ∧ A * D + B * C = P * G then\n      (checkChain D C w)', 'a different body'),
    ('R2 pin: checkRoots without distinctness', None,
     '    (decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => gEval R u == (0, 0)) := rfl',
     '    (rts.length == R.natDegree && rts.all fun u => gEval R u == (0, 0)) := rfl', 'a different body'),
    ('R2 pin: noRootOn without negB', None,
     '      negB (evalIAt prec (Inclusion.Interval.Icc (dDown l prec) (dUp u prec)) (polyE q s))) := rfl',
     '      false) := rfl', 'a different body'),
    ('R2 pin: checkGen with ≤', None,
     '    (decide (k < vals.length) && decide ((vals.getD k (0, Lvl.x n)).1 < e.subterms.length)) := rfl',
     '    (decide (k ≤ vals.length) && decide ((vals.getD k (0, Lvl.x n)).1 < e.subterms.length)) := rfl',
     'a different body'),
    ('R2 pin: checkRioboo without the generator\'s conditions', None,
     ['          (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd) &&\n        (genExpr e vals cert.gen).conditions.all',
      '          (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd))) := rfl'],
     ['          (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd) &&\n        ([] : List Expr.Cond).all',
      '          (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd))) := rfl'],
     'a different body'),
    ('R2 checkChain_sound with A and B swapped (false: w = div X for (X, 1); RiobooChain 1 X [X] gives −1/(1+x²) = 1/(1+x²))',
     'checkChain_sound', 'RiobooChain (toR A) (toR B) (Ps.map toR)', 'RiobooChain (toR B) (toR A) (Ps.map toR)',
     'a false statement'),
    ('R2 checkRoots_sound claiming no roots (false: R = Z² + 1/4 with its two roots listed)', 'checkRoots_sound',
     'rootsC rs = (rts.map toC).toFinset', 'rootsC rs = ∅', 'a false statement'),
    ('R2 noRootOn_sound claiming a root (false: q = 1)', 'noRootOn_sound',
     'evalR q (Risch.Interval.realValAt t s) ≠ 0', 'evalR q (Risch.Interval.realValAt t s) = 0', 'a false statement'),
    ('R-F′ with g implicit', 'realForm_rioboo_integral_comp', '(g : ℝ → ℝ)', '{g : ℝ → ℝ}', 'a binder change'),
    ('R2-I with the endpoints of the closed form swapped (false for Bronstein\'s (2.14): the integral is positive)',
     'integrateExpr_definite', ['(gFn e o.vals cert.gen x)) b -', '(gFn e o.vals cert.gen x)) a :='],
     ['(gFn e o.vals cert.gen x)) a -', '(gFn e o.vals cert.gen x)) b :='], 'a false statement'),
    ('A6d-1b pin: floorForm with Lm + P at the chart points', None,
     '      (if Real.cos (q * x / 2) = 0 then Lm else H (Real.tan (q * x / 2))) +',
     '      (if Real.cos (q * x / 2) = 0 then Lm + P else H (Real.tan (q * x / 2))) +', 'a different body'),
    ('A6d-1b pin: floorForm with the floor offset −π', None,
     '        P * ⌊(q * x + Real.pi) / (2 * Real.pi)⌋ := rfl', '        P * ⌊(q * x - Real.pi) / (2 * Real.pi)⌋ := rfl',
     'a different body'),
    ('A6d-1b pin: oddSign counting even degrees', None,
     '    Risch.Analytic.A6r.oddSign P = if Odd P.natDegree then (SignType.sign P.leadingCoeff : ℝ) else 0 := rfl',
     '    Risch.Analytic.A6r.oddSign P = (SignType.sign P.leadingCoeff : ℝ) := rfl', 'a different body'),
    ('A6d-1b-G with Lp at the chart points (false for 1/(2 + cos x): the value at π would be Lp + P, not the two-sided limit Lm + P = π/√3, cos_chart_value)',
     'floorForm_hasDerivAt', '    ∀ x, HasDerivAt (floorForm H Lm (Lp - Lm) q) (f x) x',
     '    ∀ x, HasDerivAt (floorForm H Lp (Lp - Lm) q) (f x) x', 'a false statement'),
    ('A6d-1b-G without hm (false: the cos example with Lm = 0 has the wrong chart value and step)', 'floorForm_hasDerivAt',
     '(hm : Tendsto H atBot (𝓝 Lm)) ', '', 'a false statement'),
    ('A6d-1b-L with one limit (false: H = arctan, limits ∓π/2)', 'tendsto_of_bound',
     '∃ Lm Lp, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lp)', '∃ Lm, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lm)',
     'a false statement'),
    ('A6d-1b-L with the bound M/(1 + |t|) (false: h = 1/(1 + |t|), H = sign·log(1 + |t|) has no limits)',
     'tendsto_of_bound', '(hb : ∀ t, |h t| ≤ M / (1 + t ^ 2))', '(hb : ∀ t, |h t| ≤ M / (1 + |t|))', 'a false statement'),
    ('A6d-1b-T over half a period (false for 1/(2 + cos x): ∫₀^π = π/√3, not 2π/√3)', 'trig_floor',
     'x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = Lp - Lm', 'x₀ + Real.pi / p.q, (cvalL L e x).re = Lp - Lm',
     'a false statement'),
    ('A6d-1b-T with H explicit', 'trig_floor', '{H : ℝ → ℝ}', '(H : ℝ → ℝ)', 'a binder change'),
    ('A6d-1b-P with 2π (false on path_floor_period: the period is 2π/√3)', 'trig_period_rioboo',
     '      Lp - Lm = Real.pi * (c.roots.map', '      Lp - Lm = 2 * Real.pi * (c.roots.map', 'a false statement'),
    ('A6d-1b-P counting every arctan (false on path_floor_period: Σ Im α = 0 there, the period 2π/√3)',
     'trig_period_rioboo', 'α.im * ((Ps rs α).map oddSign).sum', 'α.im * ((Ps rs α).length : ℝ)', 'a false statement'),
    ('A6d-1b-P without hbound (false: e = 1, G_ℝ = x has no limits)', 'trig_period_rioboo',
     '\n    (hbound : ∃ M, ∀ t, |realValAt t e| ≤ M / (1 + t ^ 2))', '', 'a false statement'),
    ('I-G without the bound (false: H(t) = ∫₀ᵗ sin(s²) ds has limits ∓√(π/8), but h = sin(t²) is not integrable, so its Bochner integral is 0 ≠ √(π/2))',
     'integral_of_bound', '(hb : ∀ t, |h t| ≤ M / (1 + t ^ 2)) ', '', 'a false statement'),
    ('I-G with Lm − Lp (false: arctan_improper, ∫ 1/(1 + t²) = π > 0)', 'integral_of_bound',
     'MeasureTheory.Integrable h ∧ ∫ t, h t = Lp - Lm', 'MeasureTheory.Integrable h ∧ ∫ t, h t = Lm - Lp',
     'a false statement'),
    ('I-R with 2π (false on path_improper: ∫_ℝ e_t = 2π/√3)', 'integral_rioboo',
     '      ∫ t, realValAt t e = Real.pi * (c.roots.map', '      ∫ t, realValAt t e = 2 * Real.pi * (c.roots.map',
     'a false statement'),
    ('I-R counting every arctan (false on path_improper: Σ Im α = 0 there)', 'integral_rioboo',
     'α.im * ((Ps rs α).map oddSign).sum', 'α.im * ((Ps rs α).length : ℝ)', 'a false statement'),
    ('I-T over half a period (false for 1/(2 + cos x): ∫₀^π = π/√3, ∫_ℝ e_t = 2π/√3)', 'trig_period_integral',
     'x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = ∫ t, realValAt t p.et',
     'x₀ + Real.pi / p.q, (cvalL L e x).re = ∫ t, realValAt t p.et', 'a false statement'),
    ('I-T with pr implicit', 'trig_period_integral', '(pr : Producers)', '{pr : Producers}', 'a binder change'),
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
    ('checkChainQ pin: div without the norm check (accepts a divisor with zero image: d = 4, 2 − √4)', None,
     'checkChainQ d A B (.div P) = if qnorm d B ≠ 0 ∧ A = qmul d P B then some [P] else none := rfl',
     'checkChainQ d A B (.div P) = if A = qmul d P B then some [P] else none := rfl', 'a different body'),
    ('checkRootsQ pin without 0 < d', None,
     '    (decide (0 < d) && decide rts.Nodup && rts.length == R.natDegree',
     '    (decide rts.Nodup && rts.length == R.natDegree', 'a different body'),
    ('dmul pin with (√d·i)² = +d', None,
     'dmul d u v = (u.1 * v.1 - d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1) := rfl',
     'dmul d u v = (u.1 * v.1 + d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1) := rfl', 'a different body'),
    ('checkPos pin without 0 < c (would certify x² ≠ 0)', None,
     '    (decide (0 < w.c) && w.sq.all (fun x => decide (0 ≤ x.1)) &&',
     '    (decide (0 ≤ w.c) && w.sq.all (fun x => decide (0 ≤ x.1)) &&', 'a different body'),
    ('polyOf pin reading an inverse', None, 'example (a : Expr) : polyOf (.inv a) = none := rfl',
     'example (a : Expr) : polyOf (.inv a) = (polyOf a).map fun p => p := rfl', 'a different body'),
    ('checkCondL pin accepting a negated witness for logArg', None,
     '    match polyOf a with | some p => !w.neg && checkPos p w.w | none => false := rfl',
     '    match polyOf a with | some p => checkNz p w | none => false := rfl', 'a different body'),
    ('nonzeroPolysQ pin without d (A² + B′² instead of A² + d·B′²)', None,
     '        else partAQ d w.qs r * partAQ d w.qs r + CompPoly.CPolynomial.C d * (partBQ d w.qs r * partBQ d w.qs r) := rfl',
     '        else partAQ d w.qs r * partAQ d w.qs r + partBQ d w.qs r * partBQ d w.qs r := rfl', 'a different body'),
    ('R2Q-I with the endpoints swapped on the right (false on cert81: ∫₋₁¹ eˣ/(e²ˣ + 1) > 0)',
     'integrateExpr_definiteQ',
     ['(gFn e o.vals cert.gen x)) b -\n', '(gFn e o.vals cert.gen x)) a :=\n'],
     ['(gFn e o.vals cert.gen x)) a -\n', '(gFn e o.vals cert.gen x)) b :=\n'], 'a false statement'),
    ('R2Q-T with 2π (false on path_floor_checked: Lp − Lm = 2π/√3, the sum is 2/√3)', 'trig_floor_checked',
     '        Lp - Lm = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,',
     '        Lp - Lm = 2 * Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,', 'a false statement'),
    ('R2Q-L with cert implicit', 'integrateExpr_lineQ', '(cert : RiobooCertQL)', '{cert : RiobooCertQL}',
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
    ('D-τN pin with ∃ c for ∀ c (a different body: a constant τ passes it)', None,
     'NonConstAt s τ = ∀ c : ℂ, ∃ᶠ w in 𝓝[≠] s, τ w ≠ c := rfl', 'NonConstAt s τ = ∃ c : ℂ, ∃ᶠ w in 𝓝[≠] s, τ w ≠ c := rfl',
     'a different body'),
    ('D-τT pin with τ dropped (a different body)', None,
     'termsComp T τ = T.map fun cu => (cu.1, fun w => cu.2 (τ w)) := rfl', 'termsComp T τ = T.map fun cu => (cu.1, cu.2) := rfl',
     'a different body'),
    ('τ-C without the chain rule (false: τ = 2z, v = x, no logs: certValAt is (2X)′ = 2, the mutant reads 1)',
     'germ_certValAt_comp', 'deriv (fun u => lvlFn v (τ u)) w', 'deriv (lvlFn v) (τ w)', 'a false statement'),
    ('τ-H reading a at w (false: τ = 2z, a = x, φ x = [2z], lvlFn x w = w)', 'germ_lvlFn_comp',
     'GermOf s (fun w => lvlFn a (τ w)) (φ a)', 'GermOf s (fun w => lvlFn a w) (φ a)', 'a false statement'),
    ('τ-N without NonConstAt (false: C1, τ ≡ 0, p = X, q = 1)', 'comp_eventually_ne', ' (hnc : NonConstAt s τ)', '',
     'a false statement'),
    ('τ-E without t ∉ range ℂ (false: C2, t = 0)', 'evalAt_eq_hom', ' (ht : t ∉ (algebraMap ℂ (M s)).range)', '',
     'a false statement'),
    ('τ-NC without t ∉ range ℂ (false: C3, a constant germ)', 'nonConst_of_germ',
     ' (ht : t ∉ (algebraMap ℂ (M s)).range)', '', 'a false statement'),
    ('τ-HK without hc (false: C4, ℚ(i) with ψ honest for σC read against conj ∘ σC)', 'germ_lvlKFn_comp',
     ' (hc : ∀ c : k, ψ (LvlK.const c) = algebraMap ℂ (M s) (σ c))', '', 'a false statement'),
    ('τ-H with φ implicit', 'germ_lvlFn_comp', '(φ : Lvl 0 →+* M s)', '{φ : Lvl 0 →+* M s}', 'a binder change'),
    ("τ-N′ without q ≠ 0 (a different statement: vacuous with q = 0, ctl_ratOff_without_q_ne_zero)", "rootFn_rational'",
     'q ≠ 0 ∧ ', '', 'a different statement'),
    ('τ-N′ with the explicit denominator dropped (false: rsC5 of Test/Adr69Tau.lean, rootFn = 1 + z⁻¹ off 0, no polynomial)', 'rootFn_rational_den',
     'rootFn rs α z = p.eval z / (∏ k ∈ Finset.range (N + 1), D k).eval z', 'rootFn rs α z = p.eval z', 'a false statement'),
    # ADR 0069 §29 (the sq stage, signed off §29.11)
    ("Sq-H without SqAlong's radicand clause (false: ctl_sq_along_without_radicand, P = [x], Y = 1)", 'sq_along',
     '(hY : SqAlong inp.P J Y)', '(hY : ∀ i < inp.P.length, ∀ t ∈ J, AnalyticAt ℂ (Y i) t)', 'a false statement'),
    ('Sq-Z without checkIndep (false: ctl_sq_hnz_without_indep, P = [x²], a − b·y = x − x)', 'sq_hnz',
     '(h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true)',
     '(h : checkSrcQ inp && checkAllComps inp c = true)', 'a false statement'),
    ("SqEAlong pin with pointwise equality (§19.3's withdrawn form)", None,
     'sqSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)) := rfl',
     'sqSrcFn inp Y t = cval (toK e) t ∧ cval (toK e) t = (realValAt t e : ℂ)) := rfl', 'a different statement'),
    ('SqRAlong pin without its real-value clause', None,
     '(∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧\n    FormB J (cval (toK e)) (sqV inp c Y) (sqTerms inp c Y)) := rfl',
     'FormB J (cval (toK e)) (sqV inp c Y) (sqTerms inp c Y)) := rfl', 'a different statement'),
    ('Re-B without hg (false: ctl_formRe_without_hg, g = 0, G = 1)', 'formRe_of_formB',
     ' (hB : FormB J g V T)\n    (hg : ∀ t ∈ J, g t = (G t : ℂ))', ' (hB : FormB J g V T)', 'a false statement'),
    ('Sq-H with Y explicit', 'sq_along', '{Y : ℕ → ℂ → ℂ} (hY : SqAlong', '(Y : ℕ → ℂ → ℂ) (hY : SqAlong', 'a binder change'),
    ('FormRe pinned with a complex antiderivative', None,
     '∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (G t) t) ∧\n    ∀ ℓ, ContLogLF T J Z ℓ →\n      (∀ t ∈ J \\ Z, ∀ᶠ y in 𝓝 t, F y - (antiLF V T ℓ y).re',
     '∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (G t) t) ∧\n    ∀ ℓ, ContLogLF T J Z ℓ →\n      (∀ t ∈ J \\ Z, ∀ᶠ y in 𝓝 t, F y - (antiLF V T ℓ y).re',
     'a different definition'),
    ("Sq-RE with the router's answer decoupled from the checks (§29.11's condition: hc no longer the answer's)", 'sq_e_formB',
     '(hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))',
     '(r : SqResult (p.toSq s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s r)))))',
     'a different statement'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem riobooChain_exists :', 'theorem  riobooChain_exists :')]

# (file, a statement from `theorem` to `:=`, or a `#guard` line)
T = 'Test/Adr69.lean'
PATHS = [(T, s) for s in ['theorem chainB : RiobooChain AB BB [P1, Xp ^ 3, Xp] :=', 'theorem chainBm : RiobooChain AB (-BB) [-P1, -(Xp ^ 3), -Xp] :=', 'theorem bronstein_integral : ∫ x in (1 : ℝ)..2, fB x = Real.arctan 5 + Real.arctan 8 :=', 'theorem naive_wrong : Real.pi / 4 - Real.arctan 2 ≠ ∫ x in (1 : ℝ)..2, fB x :=', 'theorem no_chain_zero (Ps : List ℝ[X]) : ¬ RiobooChain 0 0 Ps :=', 'theorem contArg_XX_false :\n    ¬ ∃ c : ℝ, ContArg (Set.Ioo (-1) 1) (fun x => (((Xp : ℝ[X]).eval x : ℝ) : ℂ) + (((Xp : ℝ[X]).eval x : ℝ) : ℂ) * Complex.I)\n      (fun x => c - atanSum [1] x) :=', 'theorem path_rioboo_of {rc : RepCert} {o : RepOut} {h : repOf eB rc = .ok o}\n    {c : TowerIntegralCert o.T o.top} {hc : checkTowerIntegral o.T o.top c = true} {rs : RootSumX o.n}\n    (hr : integrateExpr eB = .ran rc o h (.integral c hc)) (hv : c.v = 0) (hl : c.logs = [])\n    (hroots : c.roots = [rs]) (hRd : rs.R.natDegree = 2) (hR0 : rs.R.coeff 0 = 1 / 4) (hR1 : rs.R.coeff 1 = 0)\n    (hR2 : rs.R.coeff 2 = 1) (hSd : rs.S.natDegree = 1) (hS0 : rs.S.coeff 0 = Lvl.x o.n ^ 3 - 3 * Lvl.x o.n)\n    (hS1 : rs.S.coeff 1 = 2 * Lvl.x o.n ^ 2 - 4) :\n    rootsC rs = {Complex.I / 2, -(Complex.I / 2)} ∧\n    ∫ x in (1 : ℝ)..2, realValAt x eB =\n      realForm c (fun _ => 0) (fun _ _ => 0) (Sfun o.n) (fun rs α x => -atanSum (Psf o.n rs α) x) 2 -\n        realForm c (fun _ => 0) (fun _ _ => 0) (Sfun o.n) (fun rs α x => -atanSum (Psf o.n rs α) x) 1 ∧\n    realForm c (fun _ => 0) (fun _ _ => 0) (Sfun o.n) (fun rs α x => -atanSum (Psf o.n rs α) x) 2 -\n        realForm c (fun _ => 0) (fun _ _ => 0) (Sfun o.n) (fun rs α x => -atanSum (Psf o.n rs α) x) 1 =\n      Real.arctan 5 + Real.arctan 8 :=', '#guard match integrateExpr eB with\n  | .ran _ o _ (.integral c _) => decide (o.n = 0) && decide (c.v = 0) && c.logs.isEmpty &&\n      match c.roots with\n      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = 1 / 4) && decide (rs.R.coeff 1 = 0) &&\n          decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1) &&\n          decide (rs.S.coeff 0 = Lvl.x o.n ^ 3 - 3 * Lvl.x o.n) && decide (rs.S.coeff 1 = 2 * Lvl.x o.n ^ 2 - 4)\n      | _ => false\n  | _ => false']]
T2 = 'Test/Adr69R2.lean'
PATHS += [(T2, s) for s in ['theorem bronstein_definite (rc : RepCert) (o : RepOut) (h : repOf eB rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)\n    (hr : integrateExpr eB = .ran rc o h (.integral c hc)) (hk : checkRioboo eB o.vals c certB 1 2 = true) :\n    ∫ x in ((1 : ℚ) : ℝ)..((2 : ℚ) : ℝ), realValAt x eB =\n      realForm c (vFn certB (gFn eB o.vals certB.gen)) (uFn c certB (gFn eB o.vals certB.gen))\n          (sFn c certB (gFn eB o.vals certB.gen))\n          (fun rs α x => -atanSum (psOf c certB rs α) (gFn eB o.vals certB.gen x)) 2 -\n        realForm c (vFn certB (gFn eB o.vals certB.gen)) (uFn c certB (gFn eB o.vals certB.gen))\n          (sFn c certB (gFn eB o.vals certB.gen))\n          (fun rs α x => -atanSum (psOf c certB rs α) (gFn eB o.vals certB.gen x)) 1 :=', 'theorem exp_definite (rc : RepCert) (o : RepOut) (h : repOf e81 rc = .ok o)\n    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)\n    (hr : integrateExpr e81 = .ran rc o h (.integral c hc)) (hk : checkRioboo e81 o.vals c cert81 (-1) 1 = true) :\n    ∫ x in ((-1 : ℚ) : ℝ)..((1 : ℚ) : ℝ), realValAt x e81 =\n      realForm c (vFn cert81 (gFn e81 o.vals cert81.gen)) (uFn c cert81 (gFn e81 o.vals cert81.gen))\n          (sFn c cert81 (gFn e81 o.vals cert81.gen))\n          (fun rs α x => -atanSum (psOf c cert81 rs α) (gFn e81 o.vals cert81.gen x)) 1 -\n        realForm c (vFn cert81 (gFn e81 o.vals cert81.gen)) (uFn c cert81 (gFn e81 o.vals cert81.gen))\n          (sFn c cert81 (gFn e81 o.vals cert81.gen))\n          (fun rs α x => -atanSum (psOf c cert81 rs α) (gFn e81 o.vals cert81.gen x)) (-1) :=', '#guard runCheck certB 1 2', '#guard chk e81 cert81 (-1) 1', '#guard chk e274 cert274 (1/2) 2', '#guard !runCheck { certB with rootW := [rwTwice] } 1 2', '#guard !runCheck { certB with rootW := [rwNonRoot] } 1 2', '#guard !runCheck { certB with rootW := [rwNoBezout] } 1 2', '#guard !runCheck { certB with gen := some 99 } 1 2']]
T3 = 'Test/Adr69A6d1b.lean'
PATHS += [(T3, s) for s in ['theorem cos_floor (x : ℝ) :\n    HasDerivAt (floorForm (fun t => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) (-(Real.pi / Real.sqrt 3))\n      (2 * Real.pi / Real.sqrt 3) 1) (1 / (2 + Real.cos x)) x :=', 'theorem cos_naive_jump :\n    ¬ ContinuousAt (fun x => 2 / Real.sqrt 3 * Real.arctan (Real.tan (x / 2) / Real.sqrt 3)) Real.pi :=', 'theorem cos_period : ∫ x in (0 : ℝ)..2 * Real.pi, 1 / (2 + Real.cos x) = 2 * Real.pi / Real.sqrt 3 :=', 'theorem cos_chart_value :\n    floorForm (fun t => 2 / Real.sqrt 3 * Real.arctan (t / Real.sqrt 3)) (-(Real.pi / Real.sqrt 3))\n      (2 * Real.pi / Real.sqrt 3) 1 Real.pi = Real.pi / Real.sqrt 3 :=', 'theorem oddSign_X : oddSign (Polynomial.X : ℝ[X]) = 1 :=', 'theorem oddSign_neg_X : oddSign (-Polynomial.X : ℝ[X]) = -1 :=', 'theorem oddSign_X_sq : oddSign (Polynomial.X ^ 2 : ℝ[X]) = 0 :=']]
T4 = 'Test/Kernel/Adr66Trig.lean'
PATHS += [(T4, s) for s in ['theorem path_floor_period : ∃ (p : TrigProblem) (_ : toTrig eCos = some p) (rc : RepCert) (o : RepOut)\n    (_ : repOf p.et rc = .ok o) (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)\n    (Lm Lp : ℝ),\n    Lp - Lm = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,\n        α.im * ((Psr o.n rs α).map oddSign).sum).sum ∧\n    Lp - Lm = 2 * Real.pi / Real.sqrt 3 ∧\n    (∀ x : ℝ, HasDerivAt (floorForm (realForm c (fun _ => 0) (fun _ _ => 0) (Sr o.n)\n      (fun rs α x => -atanSum (Psr o.n rs α) x)) Lm (Lp - Lm) 1) (2 + Real.cos x)⁻¹ x) ∧\n    ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi, (2 + Real.cos x)⁻¹ = 2 * Real.pi / Real.sqrt 3 :=']]
T5 = 'Test/Adr69Improper.lean'
PATHS += [(T5, s) for s in ['theorem arctan_improper : ∫ t : ℝ, (1 + t ^ 2)⁻¹ = Real.pi :=', 'theorem cos_et_improper : ∫ t : ℝ, 2 / (t ^ 2 + 3) = 2 * Real.pi / Real.sqrt 3 :=', 'theorem zero_bound (k : ℝ) : ∫ _ : ℝ, (0 : ℝ) = k - k :=']]
PATHS += [(T4, s) for s in ['theorem path_improper : ∃ (p : TrigProblem) (_ : toTrig eCos = some p),\n    p.et = etCos ∧ ∫ t, realValAt t p.et = 2 * Real.pi / Real.sqrt 3 ∧\n    ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi, (2 + Real.cos x)⁻¹ = ∫ t, realValAt t p.et :=']]
T6 = 'Test/Adr69A6e1.lean'
PATHS += [(T6, s) for s in ['theorem jumpLF_nil : jumpLF [] = ⊥ :=', 'theorem exclLF_id : (0 : ℝ) ∈ exclLF 0 [(1, id)] (Set.Ioo (-1) 1) :=', 'theorem exclLF_pole : (0 : ℝ) ∈ exclLF (fun z => z⁻¹) [] (Set.Ioo (-1) 1) :=', 'theorem exclLF_zero_term (J : Set ℝ) : exclLF 0 [(1, fun _ => 0)] J = J :=', 'theorem hypAlong_zero_false : ¬ HypAlong 1 Set.univ (fun _ => 0) :=', 'theorem arctan_formB :\n    FormB Set.univ (fun z => (1 + z ^ 2)⁻¹) 0 Tat ∧ exclLF 0 Tat Set.univ = ∅ ∧\n      (-(Real.pi : ℂ)) ∈ jumpLF Tat :=', 'theorem inv_formB : FormB (Set.Ioi 0) (fun z => z⁻¹) 0 [(1, id)] ∧ (2 * Real.pi * Complex.I : ℂ) ∈ jumpLF [(1, id)] :=', 'theorem log_cancel_formB : FormB Set.univ (fun _ => 0) 0 [(1, id), (-1, id)] ∧\n    (0 : ℝ) ∈ exclLF 0 [(1, id), (-1, id)] Set.univ :=']]
PATHS += [('Test/Kernel/Adr46Hyp.lean', s) for s in ['theorem path_hyp_along (prF : Risch.G0F.Route.ProducerF) (prG : Risch.GCRoute.ProducerGC) (p : XYProblem)\n    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)\n    (r : HypResult (nq.q.toHyp s))\n    (hr6 : Risch.GCRoute.routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ f.odd ≠ 0 ∧\n      (∀ cu ∈ hypTerms f, ∀ z : ℂ, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0) ∧\n      ∀ (J : Set ℝ) (Y : ℂ → ℂ), IsOpen J → IsPreconnected J → HypAlong (nq.q.toHyp s).P J Y →\n        (∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t) →\n        FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypV f Y) (hypTerms f) :=']]
PATHS += [('Test/Kernel/Adr46HypB.lean', s) for s in ['theorem path_hypB_along (prF : Risch.G0F.Route.ProducerF) (prG : Risch.GCRoute.ProducerGC) (p : XYProblem)\n    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)\n    (r : HypBResult (nq.q.toHyp s))\n    (hr6 : Risch.GCRoute.routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ nzB f.logs ≠ [] ∧\n      ∀ (J : Set ℝ) (Y : ℂ → ℂ), IsOpen J → IsPreconnected J → HypAlong (nq.q.toHyp s).P J Y →\n        (∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ w in 𝓝[≠] (t : ℂ), cu.2 w ≠ 0) ∧\n        ((∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t) →\n          FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypBV f Y) (hypBTerms f Y)) :=']]
PATHS += [('Test/Kernel/Adr46HypK.lean', s) for s in ['theorem path_hypK_along (prF : Risch.G0F.Route.ProducerF) (prG : Risch.GCRoute.ProducerGC) (p : XYProblem)\n    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored) (o : HypKOffer)\n    (r : HypKResult (QF o.d) (nq.q.toHyp s))\n    (hr6 : Risch.GCRoute.routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ nzK f.logs ≠ [] ∧\n      ∀ (σ : QF o.d →+* ℂ) (J : Set ℝ) (Y : ℂ → ℂ), IsOpen J → IsPreconnected J →\n        HypAlong (nq.q.toHyp s).P J Y →\n        (∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ w in 𝓝[≠] (t : ℂ), cu.2 w ≠ 0) ∧\n        ((∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t) →\n          FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y)) :=']]
PATHS += [('Test/Kernel/Adr46Hyp.lean', s) for s in ['theorem path_hyp_e_along (prF : Risch.G0F.Route.ProducerF) (prG : Risch.GCRoute.ProducerGC) (p : XYProblem)\n    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)\n    (r : HypResult (nq.q.toHyp s))\n    (hr6 : Risch.GCRoute.routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))\n    (hlit : nq.q.toHyp s = qLit.toHyp s) :\n    ∃ f, r.fullCert = some f ∧ EAlong (nq.q.toHyp s) e (Set.Ioo (1/4) (1/2)) ∧\n      RAlong (nq.q.toHyp s) e (Set.Ioo (1/4) (1/2)) fun Y => (hypV f Y, hypTerms f) :=', 'theorem kernel_condsOK : condsOK = true :=']]
T7 = 'Test/Adr69R2Q.lean'
PATHS += [(T7, s) for s in ['#guard chkQ e81 cert81 (-1) 1', '#guard chkQ e81 cert81d4 (-1) 1', '#guard !chkQ e81 { cert81 with d := 0 } (-1) 1', '#guard !chkQ e81 { cert81 with d := -1 } (-1) 1', '#guard !chkQ e81 { cert81 with rootW := [{ rw81 with roots := [(0, 1/2), (0, 1/2)] }] } (-1) 1', '#guard !chkQ e81 { cert81 with rootW := [{ rw81 with roots := [(0, 1/2), (0, -1)] }] } (-1) 1', '#guard !chkQ e81 { cert81 with rootW := [rw81d4] } (-1) 1', "#guard !chkQ e81 { cert81 with rootW := [{ rw81 with chains := [.div (X', 0), .div (-X', 0)] }] } (-1) 1", '#guard chkQL etCos certCos', '#guard !chkQL etCos { certCos with d := 1 }', "#guard !chkQL etCos { certCos with nzW := [⟨false, ⟨1, []⟩⟩, ⟨false, ⟨2, [(1, X')]⟩⟩, ⟨false, ⟨3, [(1, X')]⟩⟩] }", "#guard !chkQL etCos { certCos with condW := [⟨false, ⟨4, [(1, X')]⟩⟩] }", '#guard !chkQL etCos { certCos with condW := [] }', '#guard !chkQL e81 { certCos with d := 1, rootW := [rw81], nzW := [], condW := [] }', '#guard (checkChainQ 1 (lift Aq) (lift Bq) chPQ).isSome', "#guard (checkChainQ 1 (lift Aq) (lift Bq) (.step (lift (c' (1/2) * X')) (lift (c' (1/2) * X' ^ 2 - c' (1/2)))", "#guard (checkChainQ 1 (lift Aq) (lift Bq) (.step (lift (-(c' (1/2) * X'))) (lift (c' (1/2) * X' ^ 2 - c' (1/2)))", "#guard (checkChainQ 4 (0, 0) (c' 2, c' (-1)) (.div (0, 0))).isNone", "#guard (checkChainQ 3 (0, 0) (c' 2, c' (-1)) (.div (0, 0))).isSome", "#guard (checkChainQ 1 (0, 0) (0, 0) (.step (lift (c' 1)) (lift (c' 1)) (0, 0) (0, 0) (0, 0) (0, 0)", "#guard !checkPos (X' * X') ⟨0, [(1, X')]⟩", "#guard !checkPos (c' 1 - X' * X') ⟨1, [(-1, X')]⟩", "#guard checkPos (X' * X' + c' 1) ⟨1, [(1, X')]⟩", '#guard (polyOf (.inv .x)).isNone', '#guard !checkCondL (.nonzero (.inv .x)) ⟨false, ⟨1, []⟩⟩', "#guard !checkCondL (.logArg (.neg (.add (.mul .x .x) (.rat 1)))) ⟨true, ⟨1, [(1, X')]⟩⟩", "#guard checkCondL (.logArg (.add (.mul .x .x) (.rat 1))) ⟨false, ⟨1, [(1, X')]⟩⟩", '#guard !forgeNeg (-1/8)', '#guard (prodQL etCos).isSome', '#guard (prodQL e81).isNone']]
PATHS += [(T4, s) for s in ['theorem path_floor_checked : ∃ (p : TrigProblem) (_ : toTrig eCos = some p) (rc : RepCert) (o : RepOut)\n    (h : repOf p.et rc = .ok o) (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)\n    (_ : routeExpr3 pr0 pr20 p.et = .base (.base (.direct (.ran rc o h (.integral c hc))))),\n    checkRiobooQL p.et c certCos = true ∧\n    let H :=', 'theorem chkQL_ok : chkQL = true :=']]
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
PATHS += [('Test/Adr69Tau.lean', s) for s in ['theorem ctl_comp_without_nonconst :', 'theorem ctl_evalAt_without_ht :',
    'theorem ctl_nonConst_without_ht :', 'theorem ctl_lvlKFn_without_hc :', 'theorem ctl_rootFn_rational_false :\n    ¬ ∀ (rs : RootSumX 0) (α : ℂ), ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, rootFn rs α z = p.eval z / q.eval z :=',
    'theorem rootFn_rsC5 (z : ℂ) : rootFn rsC5 1 z = 1 + z⁻¹ :=', 'theorem sq_not_const : Analytic.X (0 : ℂ) ^ 2 ∉ (algebraMap ℂ (M 0)).range :=', 'theorem rootFn_rsP_zero : rootFn rsP 1 0 = 0 :=', 'theorem probe_reduced_den_false :', 'theorem probe_unreduced_den :', 'theorem ctl_ratOff_without_q_ne_zero :']]
PATHS += [('Test/Adr69Sq.lean', s) for s in ['theorem ctl_sq_along_without_radicand : ¬ ∀ (inp : SqInput) (c : SqCert),',
    'theorem ctl_sq_hnz_without_indep : ¬ ∀ (inp : SqInput) (c : SqCert),',
    'theorem ctl_formRe_without_hg : ¬ ∀ (J : Set ℝ) (g V : ℂ → ℂ) (T : LTerms) (G : ℝ → ℝ),',
    'theorem formRe_zero_false : ¬ FormRe (Set.Ioo 0 1) (fun _ => 1) (fun _ => 0) [] :=',
    'theorem sqAlong_zero_false : ¬ SqAlong [xL] (Set.Ioo 0 1) (fun _ _ => 0) :=',
    'theorem probe_k0 (c : IndepCert) : checkIndep [] c = false :=',
    'theorem probe_zero_radicand : checkIndep [0] ⟨[(0, 1)], []⟩ = false :=',
    'theorem probe_square_radicand : checkIndep [xL ^ 2] ⟨[(0, 1)], []⟩ = false :=',
    'theorem probe_repeated_inside : checkIndep [(xL - 1) ^ 2 * (xL + 1)] ⟨[(0, 1)], []⟩ = false :=',
    'theorem probe_repeated_across : checkIndep [xL, xL] ⟨[(0, 1), (0, 1)], [(1, 0)]⟩ = false :=',
    'theorem no_branch_at_zero : ¬ ∃ Y : ℂ → ℂ, AnalyticAt ℂ Y 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), Y z ^ 2 = z :=',
    'theorem probe_conditions_fail_at_zero : ¬ ∀ cd ∈ eSqrtX.conditions, cd.RealHoldsAt 0 :=',
    'theorem formB_empty (g V : ℂ → ℂ) (T : LTerms) : FormB ∅ g V T :=',
    '#guard isRefusedR (rischSq (fun _ => some cAllZero) inpC)']]
PATHS += [('Test/Kernel/Adr69Sq.lean', s) for s in ['theorem kernel_P : (toXYk e).map XYkProblem.P = some sqIn.P :=',
    'theorem kernel_IS : (checkIndep sqIn.P sqCLit.indep && checkSrcQ sqIn) = true :=',
    'theorem kernel_A : checkAllComps sqIn sqCLit = true :=', '#guard isSqIntegral (routeExpr2 pr pr2 e)',
    'theorem path_sq (prF : ProducerF) (prG : ProducerGC) (p : XYkProblem)']]
PATHS += [('Test/Kernel/Adr69SqK1.lean', s) for s in ['theorem probe_k1_sq : FormB (Set.Ioo (-1) 1) (sqSrcFn inp1 Y1) (sqV inp1 c1 Y1) (sqTerms inp1 c1 Y1) :=',
    'theorem probe_k1_agree (F : ℝ → ℂ)', 'theorem probe_k1_g0 (pr2 : Producers2)', '#guard isG0Integral (routeExpr pr e1)',
    '#guard isIntegralR (rischSq (fun _ => some c1) inp1)']]
PATHS += [('Test/Kernel/Adr69SqLog.lean', s) for s in ['theorem sq_along_log : FormB (Set.Ioi 0) (sqSrcFn sqIn Yb) (sqV sqIn sqC Yb) (sqTerms sqIn sqC Yb) :=']]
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
        ("bronstein_integral's value changed",
         'theorem bronstein_integral : ∫ x in (1 : ℝ)..2, fB x = Real.arctan 5 + Real.arctan 8 :=',
         'theorem bronstein_integral : ∫ x in (1 : ℝ)..2, fB x = Real.arctan 5 + Real.arctan 9 :='),
        ("path_rioboo_of's value changed", '      Real.arctan 5 + Real.arctan 8 := by', '      Real.arctan 5 + Real.arctan 9 := by'),
        ("the #guard dropped", '#guard match integrateExpr eB with', '-- dropped'),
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
    f = d / "Adr69Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr69_statements-", dir=SCRATCH))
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
        print("Adr69Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr69Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 3 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
