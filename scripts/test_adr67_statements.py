"""Negative control for Test/Adr67Statements.lean, and the path-test statement check (run: python3 scripts/test_adr67_statements.py).

`Test/Adr67Statements.lean` restates ADR 0067's stage-A8-R statements (`X_mem_branch`, `Y_mem_branch`,
`isIntegral_branch`, `deriv_branch_mem`, `branch_closed`, `germReal_constants`, `germReal_gen`,
`curveEval_C3`, `Y3_branch`, A8-NV-R `realization_exists`, A8-NV-M1..M4 `sound_M1`..`sound_M4`, and the
control `no_branch_sq`), with body pins of D-Br (`curveEval`, `CurveBranch`), D-GR (`branchField`,
`branchDiff`, `germReal`'s data fields `x`, `y`) and the example data (`C3`, `inpN`, `inpI`, `Y3`, `Csq`),
each statement proved by the repository lemma of the same name, with `type_of%` `rfl` and
`#same_binders` comparisons. This script shows the check has teeth (CLAUDE.md rules 9, 9b): each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change)
must pass. Every statement perturbation is a false statement or a binder change, and every body
perturbation is type-correct with a different value (rule-9 item 12: no control fails only because
it does not elaborate). On the pattern of `scripts/test_adr66_statements.py`. Copies are compiled
from the repo root in a fresh per-run directory ~/scratch/test_adr67_statements-XXXXXXXX/ (rule 8),
removed when the run passes and kept when it fails.

**The path-test statement check.** The test file cannot be imported, so `path_check` asserts that the
path tests' statements, from `theorem` to `:=`, and the `#guard` lines occur verbatim in
`Test/Adr67.lean` (and A8-G's in `Test/Adr67G.lean`), exactly once. Its negative controls: `zero_not_branch`'s
germ changed, `inpN_not_elementary`'s answer changed, a `#guard` dropped, and `wrong_answer_fails`' negation
dropped, and `hyp_needed`'s negation dropped must each fail it.

**Stage A8-G** (ADR 0067 §15-§16) adds, in the same pattern: body pins of `germOf`, `gGerm`, D-LB
`AlgLogBranches`, `algAntiGerm` and D-GH `GermHolds` perturbed as the draft's mutants G1-G6 (and `gGerm`
reading `y`), and `germ_holds` without its hypothesis, `integrateM1_mu` with `μ = 1`, `germ_M3` claiming
`notElementary` (each false).

**Stage A8-B** (ADR 0067 §17) adds: the `polyFn` body pin (`z + 1`), `mk_polyFn` with `x` read as `0`,
`curveEval_superF` with `Yⁿ + T`, A8-B without `T(z₀) ≠ 0`, A8-B-all with `ωⁿ⁺¹ = 1` and with one branch,
`exists_polyFn_ne` without `T ≠ 0` (each false), and a binder kind; path pins for `Test/Adr67B.lean`.

**Stage A8-B′** (ADR 0067 §20.9) adds: the `fibreC` pin (`z + 1`) and the `BranchAlong` pin (without the root
equation); A8-B′-P without the simple-root hypothesis and with `Y z₀ = c + 1`; A8-B′-Pn with `Fin (n + 1)`, with
`Fin (n − 1)` and without separability; A8-B′-J without separability (each false); a binder kind; path pins for
`Test/Adr67Bp.lean`, and the path control `no_along_sq`'s negation dropped.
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
SRC = ROOT / "Test" / "Adr67Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
    ('curveEval pin: x read as 0', None,
     '(Polynomial.eval₂RingHom (algebraMap ℚ (M z₀)) (X z₀)) Y := rfl',
     '(Polynomial.eval₂RingHom (algebraMap ℚ (M z₀)) 0) Y := rfl', 'a different body'),
    ('CurveBranch pin: ≠ for =', None,
     'CurveBranch z₀ inp Y = (curveEval z₀ inp.C Y = 0) := rfl',
     'CurveBranch z₀ inp Y = (curveEval z₀ inp.C Y ≠ 0) := rfl', 'a different body'),
    ('branchField pin: ℂ(z) for ℂ(z, Y)', None,
     'branchField z₀ Y = IntermediateField.adjoin ℂ (Set.range ![X z₀, Y]) := rfl',
     'branchField z₀ Y = IntermediateField.adjoin ℂ (Set.range ![X z₀]) := rfl', 'a different body'),
    ('branchDiff pin: the zero derivation', None,
     'branchDiff z₀ hY = restrictDifferential _ (branch_closed z₀ hY) := rfl',
     'branchDiff z₀ hY = ⟨0⟩ := rfl', 'a different body'),
    ('germReal pin: x read as Y', None,
     '(germReal z₀ inp Y hY).x = ⟨X z₀, X_mem_branch z₀ Y⟩ := rfl',
     '(germReal z₀ inp Y hY).x = ⟨Y, Y_mem_branch z₀ Y⟩ := rfl', 'a different body'),
    ('germReal pin: y read as −Y', None,
     '(germReal z₀ inp Y hY).y = ⟨Y, Y_mem_branch z₀ Y⟩ := rfl',
     '(germReal z₀ inp Y hY).y = ⟨-Y, neg_mem (Y_mem_branch z₀ Y)⟩ := rfl', 'a different body'),
    ('C3 pin: y² = 1 − x³', None,
     'example : C3 = ⟨2, [ofList [-1, 0, 0, -1], 0]⟩ := rfl',
     'example : C3 = ⟨2, [ofList [-1, 0, 0, 1], 0]⟩ := rfl', 'a different body'),
    ('inpN pin: numerator 2', None,
     'example : inpN = ⟨C3, [0, 1], ofList [1, 0, 0, 1]⟩ := rfl',
     'example : inpN = ⟨C3, [0, 2], ofList [1, 0, 0, 1]⟩ := rfl', 'a different body'),
    ('Y3 pin: a cube root', None,
     'Complex.exp (Complex.log (1 + z ^ 3) / 2)) y3_analytic.meromorphicAt := rfl',
     'Complex.exp (Complex.log (1 + z ^ 3) / 3)) (by fun_prop) := rfl', 'a different body'),
    ('isIntegral_branch over ℂ (Y3 is transcendental over ℂ)', 'isIntegral_branch',
     'IsIntegral (ratZ z₀) Y', 'IsIntegral ℂ Y', 'a stronger, false statement'),
    ('deriv_branch_mem in ℂ(z) (Y3′ = 3z²Y3/(2(1 + z³)) ∉ ℂ(z))', 'deriv_branch_mem',
     '    Y′ ∈ branchField z₀ Y :=', '    Y′ ∈ ratZ z₀ :=', 'a stronger, false statement'),
    ('germReal_constants without w′ = 0 (Y3 is not a constant)', 'germReal_constants',
     '∀ w : branchField z₀ Y, w′ = 0 → w ∈', '∀ w : branchField z₀ Y, w ∈', 'a stronger, false statement'),
    ('germReal_gen: generated by x alone', 'germReal_gen',
     'IntermediateField.adjoin ℂ {(germReal z₀ inp Y hY).x, (germReal z₀ inp Y hY).y} = ⊤',
     'IntermediateField.adjoin ℂ {(germReal z₀ inp Y hY).x} = ⊤', 'a stronger, false statement'),
    ('curveEval_C3 with 1 − z³', 'curveEval_C3',
     'curveEval z₀ C3 Y = Y ^ 2 - (1 + X z₀ ^ 3)', 'curveEval z₀ C3 Y = Y ^ 2 - (1 - X z₀ ^ 3)',
     'a false statement'),
    ('Y3_branch on every curve (hypothesis dropped)', 'Y3_branch',
     '(inp : AlgInput) (hC : inp.C = C3) : CurveBranch', '(inp : AlgInput) : CurveBranch',
     'a false statement (no_branch_sq)'),
    ('realization_exists with inp implicit (binder kind)', 'realization_exists',
     ['theorem realization_exists (inp : AlgInput)', '@_root_.Risch.Analytic.A8.realization_exists inp hC'],
     ['theorem realization_exists {inp : AlgInput}', '@_root_.Risch.Analytic.A8.realization_exists inp hC'],
     'binders differ'),
    ('sound_M1 with inpN\'s answer read on every input (false on inpI)', 'sound_M1',
     '(Risch.AlgC.M1.integrateM1 inp).Holds', '(Risch.AlgC.M1.integrateM1 inpN).Holds',
     'a false statement (notElementary read on inpI, an integral)'),
    ('sound_M4 with milestone 1\'s run (a different statement)', 'sound_M4',
     '(Risch.AlgC.M4.P8.integrateM4 inp).Holds', '(Risch.AlgC.M1.integrateM1 inp).Holds',
     'a different statement'),
    ('no_branch_sq on C3 (Y3 is a branch)', 'no_branch_sq',
     '(hC : inp.C = Csq)', '(hC : inp.C = C3)', 'a false statement (Y3_branch)'),
    # stage A8-G (ADR 0067 §15-§16)
    ('GermHolds integral without the log-branch hypothesis (mutant G1)', None,
     'GermHolds hY (.integral a) = ∀ ℓ, AlgLogBranches hY a ℓ → (algAntiGerm hY a ℓ)′ = gGerm hY := rfl',
     'GermHolds hY (.integral a) = ∀ ℓ, (algAntiGerm hY a ℓ)′ = gGerm hY := rfl', 'a different body'),
    ('GermHolds notElementary over all germs (mutant G2)', None,
     '= ¬ ∃ G : M z₀, IsElementaryGerm z₀ G ∧ G′ = gGerm hY := rfl', '= ¬ ∃ G : M z₀, G′ = gGerm hY := rfl',
     'a different body'),
    ('GermHolds refused is False (mutant G6)', None,
     'GermHolds hY (.refused w : AlgResult2 inp) = True := rfl', 'GermHolds hY (.refused w : AlgResult2 inp) = False := rfl',
     'a different body'),
    ('algAntiGerm reads v at 1 (mutant G3)', None,
     'algAntiGerm hY a ℓ = germOf hY 0 a.v +', 'algAntiGerm hY a ℓ = germOf hY 1 a.v +', 'a different body'),
    ('algAntiGerm without the coefficients c(ρ) (mutant G4)', None,
     '(b.2.map fun cu => algebraMap ℂ (M z₀) (Risch.AlgC.cval ρ cu.1) * ℓ b ρ cu).sum).sum := rfl',
     '(b.2.map fun cu => ℓ b ρ cu).sum).sum := rfl', 'a different body'),
    ('AlgLogBranches without analyticity (mutant G5)', None,
     '      ℓ b ρ cu ∈ AnG z₀ ∧ expAn z₀ (ℓ b ρ cu) = germOf hY ρ cu.2 := rfl',
     '      expAn z₀ (ℓ b ρ cu) = germOf hY ρ cu.2 := rfl', 'a different body'),
    ('gGerm reads y for g', None,
     'gGerm hY = (letI := branchDiff z₀ hY; ((germReal z₀ inp Y hY).gVal : M z₀)) := rfl',
     'gGerm hY = (letI := branchDiff z₀ hY; ((germReal z₀ inp Y hY).y : M z₀)) := rfl', 'a different body'),
    ('germ_holds without the realization hypothesis', 'germ_holds',
     ['    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]\n      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), r.Holds R) :\n', ' r h\n'],
     ['    :\n', ' r\n'], 'a false statement (notElementary read on inpI)'),
    ('integrateM1_mu with μ = 1', 'integrateM1_mu',
     ': a.μ = pX :=', ': a.μ = 1 :=', 'a false statement (inpI\'s answer is an integral, μ = z)'),
    ('germ_M3 claiming notElementary on every input', 'germ_M3',
     'GermHolds hY (Risch.AlgC.M3.integrateM3 inp) :=', 'GermHolds hY (.notElementary : AlgResult2 inp) :=',
     'a false statement (inpI has an elementary integral)'),
    # stage A8-B (ADR 0067 §17)
    ('polyFn pin: evaluated at z + 1', None,
     'polyFn S z = ((CompPoly.CPolynomial.toPoly S).map (algebraMap ℚ ℂ)).eval z := rfl',
     'polyFn S z = ((CompPoly.CPolynomial.toPoly S).map (algebraMap ℚ ℂ)).eval (z + 1) := rfl', 'a different body'),
    ('mk_polyFn with x read as 0 (false for T = x)', 'mk_polyFn',
     '(CompPoly.CPolynomial.toPoly S).eval₂ (algebraMap ℚ (M z₀)) (X z₀)',
     '(CompPoly.CPolynomial.toPoly S).eval₂ (algebraMap ℚ (M z₀)) 0', 'a false statement'),
    ('curveEval_superF with Yⁿ + T', 'curveEval_superF',
     'curveEval z₀ C Y = Y ^ C.n - mk z₀', 'curveEval z₀ C Y = Y ^ C.n + mk z₀', 'a false statement'),
    ('A8-B without T(z₀) ≠ 0', 'superF_branch',
     '(hT : Risch.G5.superF inp.C = some T) (hT0 : polyFn T z₀ ≠ 0) :\n    ∃ Y : M z₀, CurveBranch z₀ inp Y',
     '(hT : Risch.G5.superF inp.C = some T) :\n    ∃ Y : M z₀, CurveBranch z₀ inp Y', 'a false statement (hyp_needed)'),
    ('A8-B-all with ωⁿ⁺¹ = 1', 'superF_branches',
     '∃ ω : ℂ, ω ^ inp.C.n = 1 ∧', '∃ ω : ℂ, ω ^ (inp.C.n + 1) = 1 ∧', 'a false statement (−Y3 is a branch of y² = 1 + x³, but (−1)³ ≠ 1)'),
    ('A8-B-all with one branch (ω = 1)', 'superF_branches',
     '∃ ω : ℂ, ω ^ inp.C.n = 1 ∧', '∃ ω : ℂ, ω = 1 ∧', 'a false statement (two_branches)'),
    ('exists_polyFn_ne without T ≠ 0', 'exists_polyFn_ne',
     '(T : PQ) (hT : CompPoly.CPolynomial.toPoly T ≠ 0) : ∃ z₀', '(T : PQ) : ∃ z₀', 'a false statement (T = 0)'),
    ('realization_superM1 with inp implicit (binder kind)', 'realization_superM1',
     'theorem realization_superM1 (inp : AlgInput)', 'theorem realization_superM1 {inp : AlgInput}', 'binders differ'),
    # stage A8-B′ (ADR 0067 §20.9)
    ('fibreC pin: x read as z + 1', None,
     'Polynomial.eval₂RingHom (algebraMap ℚ ℂ) z) := rfl',
     'Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (z + 1)) := rfl', 'a different body'),
    ('BranchAlong pin: without the root equation', None,
     '∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in nhds (t : ℂ), (fibreC C z).eval (Y z) = 0 := rfl',
     '∀ t ∈ J, AnalyticAt ℂ Y t := rfl', 'a different body'),
    ('A8-B′-P without the simple-root hypothesis', 'branch_of_simple_root',
     ['(hc : (fibreC inp.C z₀).IsRoot c)\n    (hs : (derivative (fibreC inp.C z₀)).eval c ≠ 0) :', ' c hc hs\n'],
     ['(hc : (fibreC inp.C z₀).IsRoot c) :', ' c hc\n'], 'a false statement (no_branch_simple: y² = x at 0)'),
    ('A8-B′-P with Y z₀ = c + 1', 'branch_of_simple_root',
     '∃ hY : AnalyticAt ℂ Y z₀, Y z₀ = c ∧', '∃ hY : AnalyticAt ℂ Y z₀, Y z₀ = c + 1 ∧',
     'a false statement (the equation near z₀ and continuity force Y z₀ to be a root; c + 1 is not one for y³ − 3y + x at 0, c = 0)'),
    ('A8-B′-Pn with Fin (n + 1)', 'branches_of_separable',
     '∃ Ys : Fin inp.C.n → M z₀,', '∃ Ys : Fin (inp.C.n + 1) → M z₀,',
     'a false statement (n + 1 distinct branches, but every branch is one of the n of path_three_branches)'),
    ('A8-B′-Pn with Fin (n − 1)', 'branches_of_separable',
     '∃ Ys : Fin inp.C.n → M z₀,', '∃ Ys : Fin (inp.C.n - 1) → M z₀,',
     'a false statement (n distinct branches exist, so n − 1 values cannot list them all)'),
    ('A8-B′-Pn without separability', 'branches_of_separable',
     ['(hv : inp.C.Valid = true)\n    (hsep : (fibreC inp.C z₀).Separable) :', ' hv hsep\n'],
     ['(hv : inp.C.Valid = true) :', ' hv\n'], 'a false statement (y² = x at 0 has no branch, no_branch_sq, but n = 2)'),
    ('A8-B′-J without separability', 'branch_along',
     ['(hJc : IsPreconnected J) (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable) {t₀', ' hJc hsep t₀'],
     ['(hJc : IsPreconnected J) {t₀', ' hJc t₀'], 'a false statement (no_along_sq: y² = x on (−1, 1))'),
    ('curveBranch_of_along with t explicit (binder kind)', 'curveBranch_of_along',
     '(hY : BranchAlong inp.C J Y) {t : ℝ}', '(hY : BranchAlong inp.C J Y) (t : ℝ)', 'binders differ'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem branch_closed (z₀', 'theorem  branch_closed (z₀')]

# (file, a statement from `theorem` to `:=`, or a `#guard` line)
T = 'Test/Adr67.lean'
G = 'Test/Adr67G.lean'
B = 'Test/Adr67B.lean'
BP = 'Test/Adr67Bp.lean'
PATHS = [
    (T, 'theorem zero_not_branch : ¬ CurveBranch (0 : ℂ) inpN 0 := by'),
    (T, 'theorem neg_Y3_branch : CurveBranch (0 : ℂ) inpN (-Y3) := by'),
    (T, 'theorem germReal_xy :\n    letI := branchDiff (0 : ℂ) (Y3_branch inpN rfl)\n'
        '    ((germReal (0 : ℂ) inpN Y3 (Y3_branch inpN rfl)).x : M (0 : ℂ)) = X 0 ∧\n'
        '      ((germReal (0 : ℂ) inpN Y3 (Y3_branch inpN rfl)).y : M (0 : ℂ)) = Y3 :='),
    (T, 'theorem Y3_not_const : Y3′ ≠ 0 := by'),
    (T, 'theorem inpN_not_elementary (h : Risch.AlgC.M1.integrateM1 inpN = .notElementary) :\n'
        '    letI := branchDiff (0 : ℂ) (Y3_branch inpN rfl)\n'
        '    ¬ HasElementaryIntegralAnyConstants (branchField (0 : ℂ) Y3)\n'
        '      (germReal (0 : ℂ) inpN Y3 (Y3_branch inpN rfl)).gVal := by'),
    (T, '#guard Risch.AlgC.M1.superM1 C3'),
    (T, '#guard (Risch.AlgC.M1.basePt C3).isSome'),
    (T, '#guard Risch.AlgC.M3.kumIn C3'),
    (T, '#guard match Risch.AlgC.M1.integrateM1 inpN with | .notElementary => true | _ => false'),
    (T, '#guard match Risch.AlgC.M1.integrateM1 inpI with | .integral _ => true | _ => false'),
    (G, 'theorem gGerm_inpN : gGerm (Y3_branch inpN rfl) = Y3 / (1 + X 0 ^ 3) := by'),
    (G, 'theorem wrong_answer_fails :\n    ¬ GermHolds (Y3_branch inpN rfl) (.integral ⟨⟨[], [1]⟩, []⟩ : AlgResult2 inpN) := by'),
    (G, 'theorem path_M1_notElementary (h : Risch.AlgC.M1.integrateM1 inpN = .notElementary) :\n'
        '    ¬ ∃ G : M (0 : ℂ), IsElementaryGerm (0 : ℂ) G ∧ G′ = Y3 / (1 + X 0 ^ 3) := by'),
    (G, 'theorem path_M1_integral (a : AlgAntider) (h : Risch.AlgC.M1.integrateM1 inpI = .integral a) :\n'
        '    ∀ ℓ, AlgLogBranches (Y3_branch inpI rfl) ⟨a.v, [(a.μ, a.logs)]⟩ ℓ →\n'
        '      (algAntiGerm (Y3_branch inpI rfl) ⟨a.v, [(a.μ, a.logs)]⟩ ℓ)′ = gGerm (Y3_branch inpI rfl) := by'),
    (G, 'theorem path_M234 :\n    GermHolds (Y3_branch inpN rfl) (integrateM2 inpN) ∧\n'
        '    GermHolds (Y3_branch inpN rfl) (Risch.AlgC.M3.integrateM3 inpN) ∧\n'
        '    GermHolds (Y3_branch inpN rfl) (Risch.AlgC.M4.P8.integrateM4 inpN) :='),
    (B, 'theorem C3_branch_exists : ∃ Y : M (0 : ℂ), CurveBranch (0 : ℂ) inpN Y :='),
    (B, 'theorem hyp_needed : ¬ ∀ (inp : AlgInput) (T : PQ) (z₀ : ℂ), Risch.G5.superF inp.C = some T →\n'
        '    ∃ Y : M z₀, CurveBranch z₀ inp Y := by'),
    (B, 'theorem two_branches : CurveBranch (0 : ℂ) inpN Y3 ∧ CurveBranch (0 : ℂ) inpN (-Y3) ∧ Y3 ≠ -Y3 := by'),
    (B, 'theorem I_mul_not_branch : ¬ CurveBranch (0 : ℂ) inpN (algebraMap ℂ (M (0 : ℂ)) Complex.I * Y3) := by'),
    (B, 'theorem inpN_realization (h : Risch.AlgC.M1.superM1 inpN.C = true) :\n'
        '    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),\n'
        '      Nonempty (AlgReal inpN ℂ L) :='),
    (B, '#guard Risch.AlgC.M1.superM1 C3'),
    (B, '#guard Risch.AlgC.M3.kumIn C3'),
    (BP, 'theorem Ccub_sep {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2) : (fibreC Ccub t).Separable := by'),
    (BP, 'theorem Ccub_not_sep : ¬ (fibreC Ccub 2).Separable := by'),
    (BP, 'theorem path_along : ∃ Y : ℂ → ℂ, BranchAlong inpCub.C (Set.Ioo (-2) 2) Y ∧ Y (0 : ℝ) = 0 :='),
    (BP, '#guard Risch.AlgC.M4.classPB inpFer.C && inpFer.den != 0'),
    (BP, 'theorem path_realization :\n    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),\n'
         '      Nonempty (AlgReal inpFer ℂ L) :='),
    (BP, 'theorem path_three_branches :\n    ∃ Ys : Fin 3 → M (0 : ℂ), Function.Injective Ys ∧ (∀ i, CurveBranch (0 : ℂ) inpFer (Ys i)) ∧\n'
         '      ∀ W : M (0 : ℂ), CurveBranch (0 : ℂ) inpFer W → ∃ i, W = Ys i :='),
    (BP, 'theorem no_branch_simple : ¬ ∀ (z₀ : ℂ) (inp : AlgInput) (c : ℂ), (fibreC inp.C z₀).IsRoot c →\n'
         '    ∃ Y : ℂ → ℂ, ∃ hY : AnalyticAt ℂ Y z₀, Y z₀ = c ∧ CurveBranch z₀ inp (mk z₀ Y hY.meromorphicAt) := by'),
    (BP, 'theorem no_along_sq : ¬ ∀ (inp : AlgInput) (J : Set ℝ), IsOpen J → IsPreconnected J → ∀ {t₀ : ℝ}, t₀ ∈ J →\n'
         '    ∀ {c : ℂ}, (fibreC inp.C t₀).IsRoot c → ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c := by'),
]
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
        ("zero_not_branch's germ changed", 'theorem zero_not_branch : ¬ CurveBranch (0 : ℂ) inpN 0 := by',
         'theorem zero_not_branch : ¬ CurveBranch (0 : ℂ) inpN 1 := by'),
        ("inpN_not_elementary's answer changed", 'integrateM1 inpN = .notElementary) :',
         'integrateM1 inpN = .notElementary ∨ True) :'),
        ("a #guard dropped", '#guard Risch.AlgC.M3.kumIn C3\n', ''),
    ]
    for name, old, new in controls:
        bad = t.replace(old, new, 1)
        if bad == t or not path_check({**texts, T: bad}):
            fails.append(f"path control ({name}) was not rejected")
    g = texts[G]
    # A8-G: wrong_answer_fails' wrong answer replaced by the empty antiderivative's negation
    old = '¬ GermHolds (Y3_branch inpN rfl) (.integral ⟨⟨[], [1]⟩, []⟩ : AlgResult2 inpN) := by'
    bad = g.replace(old, 'GermHolds (Y3_branch inpN rfl) (.integral ⟨⟨[], [1]⟩, []⟩ : AlgResult2 inpN) := by', 1)
    if bad == g or not path_check({**texts, G: bad}):
        fails.append("path control (wrong_answer_fails' negation dropped) was not rejected")
    b = texts[B]
    # A8-B: hyp_needed's negation dropped (the false statement A8-B without T(z₀) ≠ 0)
    old = 'theorem hyp_needed : ¬ ∀ (inp : AlgInput)'
    bad = b.replace(old, 'theorem hyp_needed : ∀ (inp : AlgInput)', 1)
    if bad == b or not path_check({**texts, B: bad}):
        fails.append("path control (hyp_needed's negation dropped) was not rejected")
    bp = texts[BP]
    # A8-B′: no_along_sq's negation dropped (the false statement A8-B′-J without separability)
    old = 'theorem no_along_sq : ¬ ∀ (inp : AlgInput)'
    bad = bp.replace(old, 'theorem no_along_sq : ∀ (inp : AlgInput)', 1)
    if bad == bp or not path_check({**texts, BP: bad}):
        fails.append("path control (no_along_sq's negation dropped) was not rejected")
    return fails


def block(src, name):
    """The span of the statement `name` in the check file: its `-- ` comment to the next one."""
    i = src.index(f"\ntheorem {name} ") + 1
    j = src.find("\n-- ", i)
    return i, (len(src) if j < 0 else j)


def compile_copy(work, name, text):
    d = work / "".join(c if c.isalnum() else "_" for c in name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr67Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr67_statements-", dir=SCRATCH))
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
        rc, out = compile_copy(work, name, sorry_for(src[:i] + part + src[j:], src, olds))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    fails += path_controls({f: (ROOT / f).read_text(encoding="utf-8") for f in FILES})
    if fails:
        print("Adr67Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr67Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 6 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
