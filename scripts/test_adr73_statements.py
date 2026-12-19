"""Negative control for Test/Adr73Statements.lean, and its path-test statement check (run: python3 scripts/test_adr73_statements.py).

ADR 0073 (the localization route for parametric answers). The check file pins layer E (evPoly, P, LocRing, evLoc, ι,
RegAt, evalAt), layers L/C (IsPHom, evalF, fracReg, fracSp, specT, GensOK, specPoly, rootsAt, rootArgAt, AllReg,
antiGermAt), layer T (DMon, DRegQ, DNZQ, fracD, fracDNZ, DRegT0, DMono, DOne, DRegT, DTower, DAll) and its checker
(DWit, prodD, find, chkRegQ, chkNZQ, asFrac, asFrac0, downZ, allCoeffs, chkT0, chkMono, chkDown, chkOne, chkT,
chkTower, checkDAll, DR, polyFQ), and layer R (realFormG, antiGermG, realFormAt), and copies 19 statements in
`∀`-form. Each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change)
must pass (CLAUDE.md rules 9, 9b). Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr73_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it fails. The code is
`scripts/test_adr73_statements.py`'s.

**The path-test statement check.** `path_check` asserts that each pinned worked example, probe and `#guard` occurs
verbatim, exactly once, in `Test/LocReal.lean`. Its negative controls: `ex_exp` renamed, and the `e^{a x}` link's
parameter value changed, must each fail it.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr73Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, in_stmt or None, old, new, why it must fail)
PERTURB = [
    ('LOC-R without a₀ real (false: the real form reads Re of complex coefficients)', 'loc_real',
     '(hreal : ∀ i, (a₀ i).im = 0)', '', 'a different statement'),
    ('LOC-R without D(a₀) ≠ 0 (false at a zero of D: e^{ax} at a = 0)', 'loc_real',
     '(hD : ∀ d ∈ D, evPoly a₀ d ≠ 0)', '', 'a different statement'),
    ('LOC-R with hreal implicit', 'loc_real', '(hreal : ∀ i, (a₀ i).im = 0)', '{hreal : ∀ i, (a₀ i).im = 0}',
     'a binder change'),
    ('LOC-C without GensOK', 'loc_sound', '(hg : GensOK a₀ z₀ T g)', '', 'a different statement'),
    ('LOC-T4 without the nonzero-factor conclusion', 'checkDAll_sound', ' ∧ ∀ d ∈ w.D, denK k d.val ≠ 0', '',
     'a different statement'),
    ('LOC-T3 with hD implicit', 'dAll_sound', '(hD : ∀ d ∈ D, evPoly a₀ d ≠ 0)', '{hD : ∀ d ∈ D, evPoly a₀ d ≠ 0}',
     'a binder change'),
    ('R4a without nonzero factors (false: D = [0])', 'exists_real_avoid', '(hD : ∀ d ∈ D, d ≠ 0)', '',
     'a different statement'),
    ('R4 without nonzero factors (false: D = [0])', 'loc_real_nonvacuous', '(hD0 : ∀ d ∈ D, d ≠ 0)', '',
     'a different statement'),
    ('D-T class 3 exp without P0.1 b₀ (the approved b₀ clause)', None,
     '∃ b₀, b = Risch.TB.AI.upZ n b₀ ∧ P0.1 b₀ ∧ P0.2 (D0 b₀)', '∃ b₀, b = Risch.TB.AI.upZ n b₀ ∧ P0.2 (D0 b₀)',
     'a different definition'),
    ('DMon without the nonzero-integer constants', None, ' ∪ {d | ∃ z : ℤ, z ≠ 0 ∧ d = MvPolynomial.C z}', '',
     'a different definition'),
    ('checkDAll without the zero-factor test', None, 'w.D.all (fun d => !d.val.isZero) && ', '',
     'a different definition'),
    ('chkRegQ without zd ≠ 0', None, 'decide (zd ≠ 0) && decide ((zd : FQ k) * x * w.prodD ds = polyFQ p)',
     'decide ((zd : FQ k) * x * w.prodD ds = polyFQ p)', 'a different definition'),
    ('GensOK exp without the generator nonzero', None, '      g (Fin.last _) ≠ 0 ∧ (g (Fin.last _))′ =',
     '      (g (Fin.last _))′ =', 'a different definition'),
    ('D-R realFormG reading the imaginary part of the coefficients', None, '(κ cu.1).re * Real.log',
     '(κ cu.1).im * Real.log', 'a different definition'),
    ('AllReg without R\'s leading coefficient nonzero at a₀', None,
     '    evalAt a₀ (CompPoly.CPolynomial.toPoly rs.R).leadingCoeff ≠ 0 ∧\n', '', 'a different definition'),
    ('evalAt reading 1 off RegAt', None, 'evLoc a₀ h.choose else 0 : ℂ', 'evLoc a₀ h.choose else 1 : ℂ',
     'a different definition'),
]
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem loc_real :', 'theorem  loc_real :')]

T = 'Test/LocReal.lean'
PATHS = [(T, s) for s in [
    'theorem ex_exp (c : TowerIntegralCertK TExp fExp) (hc : checkTowerIntegralK TExp fExp c = true)',
    'theorem ex_atan (c : TowerIntegralCertK .base fAtan) (hc : checkTowerIntegralK .base fAtan c = true)',
    'theorem gensOK_exp (s : ℝ) : GensOK a1 (s : ℂ) TExp (gExp s) := by',
    '#guard linkOK eExp Risch.Loc.Ex.TExp Risch.Loc.Ex.fExp 1',
    '#guard linkOK eAtan .base Risch.Loc.Ex.fAtan 2',
    '#guard withRun eExp (fun w => dropFactor w 0) == some false',
    '#guard withRun eExp (fun w => ⟨w.D.set 0 FQpair.pzero, w.tbl⟩) == some false',
    '#guard !chkDown (k := 0) (fun b₀ => (chkT0 wB).1 b₀ && (chkT0 wB).2 ((TowerK.base (K := FQ 0)).D b₀)) (n := 0) b0',
    '#guard claimOf eA21 == "Proved for all parameter values with a ≠ 0; values with a = 0 are not covered by this proof."',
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
        ("ex_exp renamed", 'theorem ex_exp (c', 'theorem ex_exp\' (c'),
        ("the e^{ax} link at a = 0", '#guard linkOK eExp Risch.Loc.Ex.TExp Risch.Loc.Ex.fExp 1', '#guard linkOK eExp Risch.Loc.Ex.TExp Risch.Loc.Ex.fExp 0'),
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
    f = d / "Adr73Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr73_statements-", dir=SCRATCH))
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
        print("Adr73Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr73Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; path-test statement check passed ({len(PATHS)} statements and "
          f"#guards), 2 negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
