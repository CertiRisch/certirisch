"""Negative control for Test/Adr68cStatements.lean, and its path-test statement check (run: python3 scripts/test_adr68c_statements.py).

Part c of ADR 0068's statement check, split from `scripts/test_adr68_statements.py` (the lead, 2026-12-21: every part
well under 70% of the 900 s self-test limit); the rows, pins and path entries moved unchanged, and the code is
`scripts/test_adr68b_statements.py`'s. `Test/Adr68cStatements.lean` restates the signed statements of AC-3 (§13.6) and
AC-4 parts 1 and 2 (§17.3, §17.6), each in `∀`-form proved by the repository theorem of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons, and body pins. Each perturbed copy below must **fail** to compile,
and the unmodified copy (and a whitespace-only change) must pass (CLAUDE.md rules 9, 9b). Copies are compiled from the
repo root in a fresh per-run directory ~/scratch/test_adr68c_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept when it fails.

**The path-test statement check.** `path_check` asserts that the AC-3 and AC-4 path tests' statements (from `theorem`
to `:=`) and their `#guard` lines occur verbatim, exactly once, in `Test/Adr68.lean`. Its negative controls (each must
fail it, moved from `scripts/test_adr68_statements.py` unchanged): `path_ac3a_li`'s germ changed, and `path_C5_gap`'s
and `path_C5_real`'s answer hypotheses changed.

**Stage AC-3** adds rows in the same pattern: body pins of `UnitScales`, `isNotEl` (`ranRel`), `antiGermK`, `CertGerm`,
`IntGerm` (`ranGen`'s `κ'`), `realFormK` perturbed; AC-3a-S without `hyp` and for any answer; AC-3b-S without `hyp`;
AC-3c-S with `Z = ∅` and with `2·Re Fc`; a binder change of AC-3a-U; the AC-3 path tests in `Test/Adr68.lean`, and
one path control (`path_ac3a_li`'s germ changed).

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

"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr68cStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail); a list of olds/news is a multi-site perturbation
PERTURB = [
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
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem checkSep_sound :', 'theorem  checkSep_sound :')]

# (file, a statement from `theorem` to `:=`, or a `#guard` line)
PATHS = []
T = 'Test/Adr68.lean'
PATHS += [(T, s) for s in ['theorem path_ac3a_li\n    (hne : (runE (towerBuilderFQ 0) repT true eLi).isNotEl = true)\n    (hcase : match runE (towerBuilderFQ 0) repT true eLi with\n      | .viaP .. | .ranAbs .. => True\n      | _ => False)\n    (κ : FQ 0 →+* ℂ) (hκ : RealK κ) :\n    ¬ ∃ g : M ((3 : ℝ) : ℂ), IsElementaryGerm ((3 : ℝ) : ℂ) g ∧\n      g′ = mk ((3 : ℝ) : ℂ) (fun z => (Complex.log z)⁻¹) (log_an3.inv log3_ne).meromorphicAt := by', 'theorem path_ac3b_log\n    (hcase : match runE (towerBuilderFQ 0) repT true eLog with\n      | .viaP .. | .ranAbs .. => True\n      | _ => False)\n    (κ : FQ 0 →+* ℂ) (hκ : RealK κ) :\n    (runE (towerBuilderFQ 0) repT true eLog).IntGerm κ ((3 : ℝ) : ℂ) (cS 3) :=', 'theorem eLi_S2bIn : S2bIn eLi := by', 'theorem eLi_germ (κ : FQ 0 →+* ℂ) :\n    eLi.eval ((algebraMap ℂ (M ((3 : ℝ) : ℂ))).comp κ) (cS 3) (X ((3 : ℝ) : ℂ)) =\n      mk ((3 : ℝ) : ℂ) (fun z => (Complex.log z)⁻¹) (log_an3.inv log3_ne).meromorphicAt := by', '#guard runEKind eLi == "viaP notElementary"', '#guard (runE (towerBuilderFQ 0) repT true eLi).isNotEl', '#guard runEKind eLog == "viaP integral"', '#guard runEKind eGen == "gen integral"', '#guard ansUnitB eGen', '#guard unitScalesB cert1', '#guard !unitScalesB cert2']]
PATHS += [(T, s) for s in ['theorem path_C5_gap (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps inpY5 w5 = some (E, gs)) (hg : (⟨none, none⟩ : Gap) ∈ gs) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧\n      ∃ F : ℝ → ℂ, ∀ t : ℝ, HasDerivAt F (gFn inpY5 Y t) t := by', 'theorem path_ell_gap (h3 : Risch.AlgC.M3.integrateM3 inpEll = .notElementary) {E : PQ} {gs : List Gap}\n    (hw : ac4Gaps inpEll wEll = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ}\n    (hY : BranchAlong inpEll.C (g.set E) Y) :\n    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inpEll Y z :=', 'theorem path_cub_gap (a : AlgAntider2) (h0 : Risch.GC.C6c.integrateMC0 inpCub = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps inpCub wCub = some (E, gs)) {g : Gap} (hg : g ∈ gs) {r : ℂ}\n    (hr : (fibreC inpCub.C (((g.sample : ℚ) : ℝ) : ℂ)).IsRoot r) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpCub.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = r ∧\n      ∃ F : ℝ → ℂ, ∀ t ∈ g.set E, HasDerivAt F (gFn inpCub Y t) t := by', 'def wEll : SepWit := ⟨[c (-4)], [0, c 2]⟩', 'def wCub : SepWit := ⟨[c (-3)], [0, 1]⟩', 'def inpEll : AlgInput := ⟨Cell2, [0, 1], pX⟩', 'def inpCub : AlgInput := ⟨Ccub, [0, pX], 1⟩', '#guard checkSep C5 w5 = some D5', '#guard checkSep C5 ⟨[0], []⟩ = none', '#guard match Risch.AlgC.M3.integrateM3 inpEll with | .notElementary => true | _ => false', '#guard match Risch.GC.C6c.integrateMC0 inpCub with | .integral _ => true | _ => false', '#guard (ac4Gaps inpY5 w5).map (·.2) = some [⟨none, none⟩]', '#guard sepWitOf Crep = none']]
PATHS += [(T, s) for s in ['theorem path_C5_real (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps inpY5 w5 = some (E, gs)) (hg : (⟨none, none⟩ : Gap) ∈ gs) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpY5.C Set.univ Y ∧ Y (0 : ℝ) = 1 ∧ (∀ t : ℝ, (Y t).im = 0) ∧\n      ∃ F : ℝ → ℝ, ∀ t : ℝ, HasDerivAt F (gFn inpY5 Y t).re t ∧ (gFn inpY5 Y t).im = 0 := by', 'theorem path_cub_real (a : AlgAntider2) (h0 : Risch.GC.C6c.integrateMC0 inpCub = .integral a) {E : PQ}\n    {gs : List Gap} (hw : ac4Gaps inpCub wCub = some (E, gs)) {g : Gap} (hg : g ∈ gs) {r : ℝ}\n    (hr : (fibreC inpCub.C (((g.sample : ℚ) : ℝ) : ℂ)).IsRoot (r : ℂ)) :\n    ∃ Y : ℂ → ℂ, BranchAlong inpCub.C (g.set E) Y ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧\n      ∃ F : ℝ → ℝ, ∀ t ∈ g.set E, HasDerivAt F (gFn inpCub Y t).re t ∧ (gFn inpCub Y t).im = 0 := by']]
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
        (T, "path_ac3a_li's germ changed (log z for 1/log z)",
         '      g′ = mk ((3 : ℝ) : ℂ) (fun z => (Complex.log z)⁻¹) (log_an3.inv log3_ne).meromorphicAt := by',
         '      g′ = mk ((3 : ℝ) : ℂ) (fun z => Complex.log z) log_an3.meromorphicAt := by'),
        (T, "path_C5_gap's answer hypothesis changed (integrateM3 for integrateM4)",
         'theorem path_C5_gap (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a)',
         'theorem path_C5_gap (a : AlgAntider2) (h4 : Risch.AlgC.M3.integrateM3 inpY5 = .integral a)'),
        (T, "path_C5_real's answer hypothesis changed (integrateM3 for integrateM4)",
         'theorem path_C5_real (a : AlgAntider2) (h4 : Risch.AlgC.M4.P8.integrateM4 inpY5 = .integral a)',
         'theorem path_C5_real (a : AlgAntider2) (h4 : Risch.AlgC.M3.integrateM3 inpY5 = .integral a)'),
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
    f = d / "Adr68cStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr68c_statements-", dir=SCRATCH))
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
        print("Adr68cStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr68cStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 3 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
