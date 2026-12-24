"""Negative control for Test/Adr76Statements.lean, and its path-test statement check (run: python3 scripts/test_adr76_statements.py).

ADR 0076 (the ℚ(i) transcendental path). The check file pins QI-D0 (mi, Pi, KI, ιI, PE), QI-D1 (InQI), QI-D2 (sinQ,
cosQ, lowerQ), QI-D6 (cvalκ, cvalP, LprinK, KHypsκ) and QI-D7 (realFormK, RealReadOn), and pins QI-D3–D5 (v2) and QI-D8 (val0, AdmQ; option (a)), and copies
19 statements in `∀`-form (Q1: cvalκ_σC, kbridgeκ, lowerQ_isSome, lowerQ_none, lowerQ_real, cvalκ_conj,
realFormK_conj; Q2: rebase_germ, runQ_ne_unknown, runQ_ne_invalid, runQ_ne_buildFailed, runQ_integral_germ,
runQ_notElementary_germ, runQ_real_on, runQ_refused; option (a): runQ_khyps_exist, runQ_notElementary_on,
runQ_real_nonvacuous, each with hadm; Q3b, §11: pins diffQ, CheckQW, checkQ and copies
checkQ_antiderivOn; §13: pins arctan's cases in InQI, lowerQ, atanQ, val0, AdmQ; §17: pins segCheck and copies segCheck_sound; §15: pins QI-D9 and copies the anchored
statements, with Q3b-W/D2/S amended). Each
perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr76_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails. The code is
`scripts/test_adr73_statements.py`'s.

**The path-test statement check.** `path_check` asserts that each pinned test, probe and `#guard` occurs verbatim,
exactly once, in `Test/Adr76Lower.lean`. Its negative controls: `sin_σC'` renamed, and a T0-agree guard's argument
changed, must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr76Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail)
PERTURB = [
    ('QI-L without κ ι² = −1 (false: ι = 1 reads sinQ as sinh, Test/Adr76Lower.lean sinQ_one_ne)', 'lowerQ_real',
     '(hκ : κ ι * κ ι = -1) ', '', 'a different statement'),
    ('QI-L without the input defined at s (false at a pole: 1/x at 0)', 'lowerQ_real',
     '\n      (hs : e.DefinedAt (fun _ => 0) s)', '', 'a different statement'),
    ('QI-L with hκ implicit', 'lowerQ_real', '(hκ : κ ι * κ ι = -1)', '{hκ : κ ι * κ ι = -1}', 'a binder change'),
    ('QI-KB with hk implicit', 'kbridgeκ', '(hk : KHypsκ κ e z₀ L D)', '{hk : KHypsκ κ e z₀ L D}', 'a binder change'),
    ('QI-L1 lowerQ_none on the fragment (false: lowerQ ι .x = some .x)', 'lowerQ_none', '(h : InQI e = false)',
     '(h : InQI e = true)', 'a different statement'),
    ('QI-CJ without conjugating the branches', 'cvalκ_conj',
     '(fun a z => (starRingEnd ℂ) (L a ((starRingEnd ℂ) z)))', 'L', 'a different statement'),
    ('QI-CJ (real form) without negating the log arguments', 'realFormK_conj', '(fun u t => -θU u t)', 'θU',
     'a different statement'),
    ('QI-D0 with z² − 1 for z² + 1', None, 'example : mi = ofList [1, 0, 1] := rfl',
     'example : mi = ofList [-1, 0, 1] := rfl', 'a different definition'),
    ('QI-D1 InQI accepting π', None, 'example : InQI .pi = false := rfl', 'example : InQI .pi = true := rfl',
     'a different definition'),
    ('QI-D2 sinQ without the minus sign', None, '(.add (.exp (.mul (.cst ι) a)) (.neg (.exp (.neg (.mul (.cst ι) a)))))',
     '(.add (.exp (.mul (.cst ι) a)) (.exp (.neg (.mul (.cst ι) a))))', 'a different definition'),
    ('QI-D2 cosQ with 1 for 1/2', None, '(.cst ((1 / 2 : ℚ) : K))', '(.cst ((1 : ℚ) : K))', 'a different definition'),
    ('QI-D2 tan without the inverse', None, 'pure (.mul (sinQ ι b) (.inv (cosQ ι b)))',
     'pure (.mul (sinQ ι b) (cosQ ι b))', 'a different definition'),
    ('QI-D6 cvalP with a shifted log branch', None,
     'cvalP κ (.log a) = fun z => Complex.log (cvalP κ a z) := rfl',
     'cvalP κ (.log a) = fun z => Complex.log (cvalP κ a z) + 1 := rfl', 'a different definition'),
    ('QI-D6 KHypsκ without the nonzero conditions', None,
     '    (∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalκ κ L a z₀ ≠ 0) →\n', '', 'a different definition'),
    ('QI-D7 realFormK with the argument term\'s sign flipped', None, '- (κ cu.1).im * θU cu.2 t',
     '+ (κ cu.1).im * θU cu.2 t', 'a different definition'),
    ('QI-D7 RealReadOn without ContArg for log terms (the lead\'s required condition)', None,
     ' ∧\n    ContArg J (U cu.2) (θU cu.2))', ')', 'a different definition'),
    ('QI-RB without the identity check (false: a forged witness, ADR 0076 §4 wBad1)', 'rebase_germ',
     '(hz : idsZero w (chkQ w) o = true) ', '', 'a different statement'),
    ('QI-RB without coordsIn (false as frozen v1: a listed 1/(x − 5), §4)', 'rebase_germ',
     '(hco : coordsIn w k = true) ', '', 'a different statement'),
    ('QI-R with a chosen cited expression (rule 9c)', 'runQ_refused',
     "(k' = k ∨ k' = rebase (pr k) k) ∧", '', 'a different statement'),
    ('QI-I without KHypsκ for the input', 'runQ_integral_germ', ' (hkh : KHypsκ κ k z₀ L D)', '',
     'a different statement'),
    ('QI-D3 idsZero checking only the sum (the lead\'s M18: identities cancel, wBad6)', None,
     '(idsW w).all fun d => (o.vals.lookup', '[chkQ w].all fun d => (o.vals.lookup', 'a different definition'),
    ('QI-D5 runQ with chkQ containing k (the lead\'s required mutant M17)', None,
     '          let c := chkQ w\n', '          let c := ExprK.add k (chkQ w)\n', 'a different definition'),
    ('QI-D5 runQ without coordsIn (M19, wBad7)', None, 'if w.coords.isEmpty || !coordsIn w k then runOn P k',
     'if w.coords.isEmpty then runOn P k', 'a different definition'),
    ('QI-D4 runOn reporting buildFailed for a report', None, '    | .report rw => .refused (.report rw.rep)\n',
     '    | .report rw => .refused .buildFailed\n', 'a different definition'),
    ('QI-NV without hadm (option (a))', 'runQ_khyps_exist', ' (hadm : AdmQ e = true)', '', 'a different statement'),
    ('QI-NE without hadm (option (a))', 'runQ_notElementary_on', ' (hadm : AdmQ e = true)', '', 'a different statement'),
    ('QI-NV (real reading) without hadm (option (a))', 'runQ_real_nonvacuous', ' (hadm : AdmQ e = true)', '',
     'a different statement'),
    ('QI-NE with hadm implicit', 'runQ_notElementary_on', '(hadm : AdmQ e = true)', '{hadm : AdmQ e = true}',
     'a binder change'),
    ('QI-D8 AdmQ not checking a sin argument', None,
     'example (a : DExpr) : AdmQ (.sin a) = ((val0 a).isSome && AdmQ a) := rfl',
     'example (a : DExpr) : AdmQ (.sin a) = AdmQ a := rfl', 'a different definition'),
    ('QI-D8 val0 reading log as 0 (admits sin(log x), singular at 0)', None,
     'example (a : DExpr) : val0 (.log a) = none := rfl', 'example (a : DExpr) : val0 (.log a) = some 0 := rfl',
     'a different definition'),
    ('QI-D8 val0 accepting exp of a nonzero value (e^(x+1) is e at 0, not rational)', None,
     'example (a : DExpr) : val0 (.exp a) = if val0 a = some 0 then some 1 else none := rfl',
     'example (a : DExpr) : val0 (.exp a) = if (val0 a).isSome then some 1 else none := rfl', 'a different definition'),
    ('QI-D8 val0 inverting 0', None, 'if q ≠ 0 then some q⁻¹ else none', 'some q⁻¹', 'a different definition'),
    ('Q3b-S without the integrand\'s conditions (false: display 0, integrand (x−1)·(x−1)⁻¹ − 1, accepted (Test/Adr76Display.lean); at 1 it reads −1)',
     'checkQ_antiderivOn', ' ∧ CondsAt env t (defCond fD)', '', 'a different statement'),
    ('Q3b-S with h implicit', 'checkQ_antiderivOn', '(h : checkQ d fD w = true)', '{h : checkQ d fD w = true}',
     'a binder change'),
    ('Q3b-D1 diffQ (integrand first) without the minus sign', None,
     'diffQ d fD true = .add (.neg fD) (derivD d.main)', 'diffQ d fD true = .add fD (derivD d.main)',
     'a different definition'),
    ('Q3b-D2 checkQ without the root-sum guard (sums would be dropped unchecked)', None,
     '    (d.sums.isEmpty && AdmQAt w.c (diffQ d fD w.intFirst) &&', '    (AdmQAt w.c (diffQ d fD w.intFirst) &&',
     'a different definition'),
    ('Q3b-D2 checkQ without AdmQ (option (a): cos(log x) has no reading at 0)', None,
     '    (d.sums.isEmpty && AdmQAt w.c (diffQ d fD w.intFirst) &&', '    (d.sums.isEmpty &&', 'a different definition'),
    ('Q3b-D2 checkQ accepting any represented value', None, '        | .ok o => decide (o.top = 0)',
     '        | .ok _ => true', 'a different definition'),
    ('§13 atanQ with −ι/2 for ι/2 (the sign flipped: −arctan)', None, '.mul (.cst (ι / 2)) (.add (.log',
     '.mul (.cst (-ι / 2)) (.add (.log', 'a different definition'),
    ('§13 atanQ without the second log (half of arctan)', None,
     '''                              (.neg (.log (.add (.cst 1) (.mul (.cst ι) b))))) := rfl''',
     '''                              (.cst 0)) := rfl''', 'a different definition'),
    ('§13 AdmQ admitting arctan without the val0 condition (false: arctan(x + 1), Test/Adr76Arctan.lean)', None,
     'AdmQ (.arctan a) = (AdmQ a && val0 a == some 0) := rfl', 'AdmQ (.arctan a) = AdmQ a := rfl',
     'a different definition'),
    ('§13 val0 giving arctan the value 1 at 0', None, 'then some 0 else none := rfl  -- §13',
     'then some 1 else none := rfl  -- §13', 'a different definition'),
    ('§13 InQI refusing arctan', None, 'InQI (.arctan a) = InQI a := rfl', 'InQI (.arctan a) = false := rfl',
     'a different definition'),
    ('§15 Q3b-D2 checkQ ignoring the anchor (AdmQAt 0)', None,
     '    (d.sums.isEmpty && AdmQAt w.c (diffQ d fD w.intFirst) &&', '    (d.sums.isEmpty && AdmQAt 0 (diffQ d fD w.intFirst) &&',
     'a different definition'),
    ('§15 Q3b-S without the segment hypothesis (false: arctan(x + 1)-type displays at points not reachable from c)',
     'checkQ_antiderivOn', ' ∧ SegOK w.c t (diffQ d fD w.intFirst)', '', 'a different statement'),
    ('§15 QI-NE′ without the segment hypothesis', 'runQ_notElementary_on_at', ' (hseg : SegOK c s e)', '',
     'a different statement'),
    ('§15 AdmQAt accepting arctan at any rational value (false: arctan(x + 1) at c = 1, π/4)', None,
     'AdmQAt c (.arctan a) = (AdmQAt c a && valAt c a == some 0) := rfl',
     'AdmQAt c (.arctan a) = (AdmQAt c a && (valAt c a).isSome) := rfl', 'a different definition'),
    ('§15 valAt giving log the value 1', None, 'valAt c (.log a) = if valAt c a = some 1 then some 0 else none := rfl',
     'valAt c (.log a) = if valAt c a = some 1 then some 1 else none := rfl', 'a different definition'),
    ('§17 segCheck without the anchor inside (false: sin(log x) from c = -1)', None,
     '     (match lo with | some a => decide (a < c) | none => true) &&', '     true &&', 'a different definition'),
    ('§17 segCheck outside the fragment (a bare arccos x would pass unread)', None, '    (InQI e &&\n', '    (true &&\n',
     'a different definition'),
    ('§17 segCheck_sound without the interval (false: sin(log x) at s = -1)', 'segCheck_sound', ' (hs : InIv lo hi s)', '',
     'a different statement'),
    ('§17 defOn letting a log have a nonzero argument (false: sin(log x) for x < 0)', None,
     '(match linD a with | some l => posOn lo hi l | none => false)) := rfl\nexample (lo hi : Option ℚ) (a : DExpr) : defOn lo hi (.tan a)',
     '(match linD a with | some l => nzOn lo hi l | none => false)) := rfl\nexample (lo hi : Option ℚ) (a : DExpr) : defOn lo hi (.tan a)',
     'a different definition'),
    ('§17 defOn accepting an unread argument (false: sin(log(x²)) at 0)', None,
     '(defOn lo hi a && (match linD a with | some l => posOn lo hi l | none => false)) := rfl',
     '(defOn lo hi a && (match linD a with | some l => posOn lo hi l | none => true)) := rfl', 'a different definition'),
    ('§17 posOn reading the wrong end', None, '(match lo with | some a => decide (0 ≤ l.1 * a + l.2) | none => false)',
     '(match hi with | some a => decide (0 ≤ l.1 * a + l.2) | none => false)', 'a different definition'),
    ('§16 checkParam without the inverse check (false: Test/Adr76Arcsin.lean wOne)', None,
     '(checkCurve u w && checkLeft w && checkRight u w)', '(checkCurve u w && checkLeft w)', 'a different definition'),
    ('§16 fwd ignoring the exponent\'s denominator (false: (1 − x²)^(1/3))', None,
     'if sameV a (circ u) && q.den == 2 then', 'if sameV a (circ u) then', 'a different definition'),
    ('§16 fwd reading arccos as arcsin', None, '.mul (.rat 2) (.arctan (Tac u w)) else', '.mul (.rat 2) (.arctan (Tof u w)) else',
     'a different definition'),
    ('§16 ParamAt without S defined (false: the pole at 4/5, Test/Adr76Arcsin.lean pole_not_usable)', None,
     ' ∧ (w.S).DefinedAt (envY u x) x ∧\n    (w.X)', ' ∧\n    (w.X)', 'a different definition'),
    ('§16 AS-S1′ without S defined', 'compose_sound', ' (hS : (w.S).DefinedAt (envY u x) x)', '', 'a different statement'),
    ('§16 AS-S3 without the formula defined', 'arc_printed', ' (hPd : P.DefinedAt e0 x)', '', 'a different statement'),
    ('§16 AS-S2 without a usable point', 'arc_notElementary_on', '(hx : ParamAt u w x) (hed : e.DefinedAt e0 x) (hseg : SegOK c (sig u w x) (gOf u w e))\n    (f :',
     '(hed : e.DefinedAt e0 x) (hseg : SegOK c (sig u w x) (gOf u w e))\n    (f :', 'a different statement'),
    ('§16 affine printed claimed on |αx + β| ≤ 1', 'affine_printed_on', '+ β| < 1 ∧', '+ β| ≤ 1 ∧', 'a different statement'),
    ('§16 affine notElementary without its check', 'affine_notElementary_on', '(hc : checkArcNE α β cos e c = true)', '',
     'a different statement'),
    ('§16 checkArc without Plain P (false: the review F1, log|x|)', None, '&& Plain e && Plain P &&', '&& Plain e &&',
     'a different definition'),
    ('§16 checkArc without segAll (false: the review F2)', None,
     'q &&\n    segAll (diffQ ⟨fwd (uAff α β) (wAff α β cos) P, []⟩ (gOf (uAff α β) (wAff α β cos) e) q.intFirst)) := rfl',
     'q) := rfl', 'a different definition'),
    ('§16.5 a divisor with a parameter (false: 1/(1 + a) at a = −1)', None, '(Plain a && nz a) ∧', '(nz a) ∧', 'a different definition'),
    ('§16.5 definedEverywhere for the formula without its check', 'definedEverywhere_sound', ' (_ : definedEverywhere d = true)', '',
     'a different statement'),
    ('§16 segAll outside the fragment', None, 'segAll e = (InQI e &&', 'segAll e = (true &&', 'a different definition'),
    ('§18 checkRoots without the arc pairs (false: 1 − a² must be q·r²)', None, ' && rs.arc.all (fun p => sameV (circ p.1) (.mul q (.mul p.2 p.2)))', '',
     'a different definition'),
    ('§18 checkConic without the inverse check', None, '(checkCurveC q w && checkLeft w && checkRightC q w)', '(checkCurveC q w && checkLeft w)',
     'a different definition'),
    ('§18 checkRoots reading the reduced forms by syntax only (1/0 passes: Test/Adr76Conic.lean)', None, 'fun t => (evalR sVar 0 t).isSome', 'RatY',
     'a different definition'),
    ('§18 argT writing a form unchecked', None, '(rs.red.find? fun t => sameV raw t).getD raw', '(rs.red.head?).getD raw', 'a different definition'),
    ('§18 fwdC ignoring the exponent\'s denominator', None, '(if p.den == 2 then findR rs.rad a else none)', '(findR rs.rad a)',
     'a different definition'),
    ('§18 ConicAt with r ≠ 0 for 0 < r (false: r = x at −1, Test/Adr76Conic.lean)', None, '0 < p.2.val e0 x', 'p.2.val e0 x ≠ 0',
     'a different definition'),
    ('§18 ConicAt without the reduced forms defined', None, ' ∧\n    ∀ t ∈ rs.red, t.DefinedAt e0 (sigC q w x)', '', 'a different definition'),
    ('§18 CQ-S1 without S defined', 'conic_compose', ' (hS : (w.S).DefinedAt (envQ q x) x)', '', 'a different statement'),
    ('§18 CQ-S3 without the formula defined', 'conic_printed_on', ' ∧ P.DefinedAt e0 x', '', 'a different statement'),
    ('§18 CQ-S2 without a usable point', 'conic_notElementary_on', '(hx : ConicAt q w rs x) ', '', 'a different statement'),
    ('§18 CQ-S5 without the limit', 'conic_segOK', '(hlim : (c : ℝ) ∈ closure (sigC q w \'\' insert x (openSegment ℝ x₀ x)))', '',
     'a different statement'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem lowerQ_real :', 'theorem  lowerQ_real :')]

T = 'Test/Adr76Lower.lean'
PATHS = [(T, s) for s in [
    "theorem sin_σC' (z : ℂ) : cvalP σC' (sinQ ι .x) z = Complex.sin z := cvalP_sinQ σC' ι hσ' .x z",
    "theorem cos_σC' (z : ℂ) : cvalP σC' (cosQ ι .x) z = Complex.cos z := cvalP_cosQ σC' ι hσ' .x z",
    'theorem σC_ne : σC ι ≠ σC\' ι := by',
    'theorem sinQ_one_ne : cvalP (Rat.castHom ℂ) (sinQ (1 : ℚ) .x) 1 ≠ Complex.sin 1 := by',
    '#guard lowerQ (K := QI) ι (embT0 (.tan 3)) == some (Risch.Trig.T0.T0Expr.toK (.tan 3))',
    '#guard (lowerQ ιI (.sin .pi)).isNone',
]]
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
        ("sin_σC' renamed", "theorem sin_σC' (z", "theorem sin_σC'' (z"),
        ("a T0-agree guard at another argument", '#guard lowerQ (K := QI) ι (embT0 (.tan 3))', '#guard lowerQ (K := QI) ι (embT0 (.tan 4))'),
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
    f = d / "Adr76Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr76_statements-", dir=SCRATCH))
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
        print("Adr76Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr76Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 2 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
