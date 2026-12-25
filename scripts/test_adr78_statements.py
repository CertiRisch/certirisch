"""Negative control for Test/Adr78Statements.lean, and its path-test statement check (run: python3 scripts/test_adr78_statements.py).

ADR 0078 (one display checker, `checkA`). The check file pins the definitions that decide what is refused (same, domC,
condsA, constV, gives, known, okE, run, parLt, pointAt, fracPow, W, checkA; §16's facs, terms, mulN, invN, expN, nf,
looseSame, sameY; §17-18's AntiderivLim, checkFloor, condLine and their parts) and copies 8 statements in `∀`-form (run_sound,
checkA_sound, checkA_antiderivOn, looseSame_sound, negPow_agree, sameY_eq, looseSame_limit, looseSame_antiderivLim, checkFloor_sound). Each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass (CLAUDE.md rules 9, 9b). Copies are compiled, four at a time, from the repo root in a
fresh per-run directory ~/scratch/test_adr78_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept when it
fails. `path_check` asserts that each pinned test occurs verbatim, exactly once, in Test/Adr78Atoms.lean; two altered
copies must each fail it.
"""

import os
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr78Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))
DEF, STMT, BIND = 'a different definition', 'a different statement', 'a binder change'

# (name, in_stmt or None, old, new, why it must fail)
PERTURB = [
    ('A-S1 without the formula defined (false: 1/x at 0)', 'checkA_sound', 'd.main.DefinedAt env t → f', 'f', STMT),
    ('A-S1 without the integrand defined', 'checkA_sound', ' → f.DefinedAt env t →', ' →', STMT),
    ('A-S1 without the point', 'checkA_sound', ' ∧\n    ∀ᶠ t in nhds (x₀ : ℝ), d.main.DefinedAt (penv pv) t ∧ f.DefinedAt (penv pv) t', '', STMT),
    ('A-S1 with h implicit', 'checkA_sound', '(h : checkA A B d f c x₀ pv = true)', '{h : checkA A B d f c x₀ pv = true}', BIND),
    ('A-S2 without the integrand defined', 'checkA_antiderivOn', ' ∧ f.DefinedAt env t', '', STMT),
    ('A-S2 with env implicit', 'checkA_antiderivOn', '(env : ℕ → ℝ)', '{env : ℕ → ℝ}', BIND),
    ('A-S0 without the atoms defined', 'run_sound', '(hA : AOk A env t) ', '', STMT),
    ('A-S0 without the rules true', 'run_sound', 'ROk (pt A env t) B Rs → ', '', STMT),
    ('checkA without the refusal of integer exponents (the review of v3: x² + |x|)', None,
     ' && fracPow d.main && fracPow f &&', ' &&', DEF),
    ('checkA without the refusal of y', None, '!d.main.hasY && !f.hasY && ', '', DEF),
    ('checkA without the refusal of root sums', None, 'd.sums.isEmpty && !d', '!d', DEF),
    ('checkA without the point', None, ' && pointAt x₀ pv d.main f && A', ' && A', DEF),
    ('checkA without known (|x| at 0)', None, '(defCond d.main ++ defCond f).all (known (domC d.main ++ domC f)) && ', '', DEF),
    ('checkA with atoms not checked', None, ' && A.all (okE cs) &&', ' &&', DEF),
    ('checkA with the integrand added', None, '(.add (derivD d.main) (.neg f)) [] c W', '(.add (derivD d.main) f) [] c W', DEF),
    ('fracPow accepting x² as a real power', None, '(q.den != 1 && fracPow a)', '(fracPow a)', DEF),
    ('gives: x⁰ ≠ 0 gives x ≠ 0', None, '(k != 0 && same e a)', '(same e a)', DEF),
    ('known: a floor allowed', None, 'dom.any (sameC (.nonInt a)) || false', 'dom.any (sameC (.nonInt a)) || true', DEF),
    ('constV: every number positive', None, 'fun q => decide (0 < q)', 'fun _ => true', DEF),
    ('run: the split checks one branch', None, '⟨i, 1, v⟩ :: Rs) kp; run A B cs g (⟨i, 1, v.neg⟩ :: Rs) kq', '⟨i, 1, v⟩ :: Rs) kp', DEF),
    ('pointAt without a value for each parameter', None, 'parLt pv.length d && parLt pv.length f && ', '', DEF),
    ('domC: |a| needs a ≠ 0', None, 'domC (.abs a) = domC a', 'domC (.abs a) = .ne0 a :: domC a', DEF),
    ('looseSame without the same domain', 'looseSame_sound', '(a.DefinedAt env t ↔ b.DefinedAt env t) ∧ ', '', STMT),
    ('looseSame: only one direction of the domain', 'looseSame_sound', 'a.DefinedAt env t ↔ b', 'a.DefinedAt env t → b', STMT),
    ('looseSame: equal also where undefined (false: exp((1/2)·log x) and √x at 0)', 'looseSame_sound',
     '(a.DefinedAt env t → a.val env t = b.val env t)', '(a.val env t = b.val env t)', STMT),
    ('looseSame with env implicit', 'looseSame_sound', '(env : ℕ → ℝ)', '{env : ℕ → ℝ}', BIND),
    ('sameY with h implicit', 'sameY_eq', '(h : sameY a b = true)', '{h : sameY a b = true}', BIND),
    ('negPow: u^(−2) as 1/u', None, 'else if k < 0 then .inv (.zpow (negPow a) (-k))', 'else if k < 0 then .inv (negPow a)', DEF),
    ('negPow: u^(−1) as u', None, 'if k = -1 then .inv (negPow a) else', 'if k = -1 then negPow a else', DEF),
    ('negPow without the same domain', 'negPow_agree', '((negPow e).DefinedAt env t ↔ e.DefinedAt env t) ∧ ', '', STMT),
    ('negPow: only one direction of the domain', 'negPow_agree', '(negPow e).DefinedAt env t ↔ e', '(negPow e).DefinedAt env t → e', STMT),
    ('negPow: equal also where undefined', 'negPow_agree', '(e.DefinedAt env t → (negPow e).val env t = e.val env t)',
     '((negPow e).val env t = e.val env t)', STMT),
    ('negPow with env implicit', 'negPow_agree', '(env : ℕ → ℝ)', '{env : ℕ → ℝ}', BIND),
    ('invN: 1/0 a number', None, 'if q = 0 then .inv (.rat q) else .rat q⁻¹', '.rat q⁻¹', DEF),
    ('invN: a cube root as a square root', None, 'if q = 1/2 ∧ 0 < r then', 'if 0 < r then', DEF),
    ('invN: a negative radicand', None, 'if q = 1/2 ∧ 0 < r then', 'if q = 1/2 then', DEF),
    ('expN: exp(log u) = u', None, 'expN (.log u) = .exp (.log u)', 'expN (.log u) = u', DEF),
    ('nf: |a| dropped', None, 'nf (.abs a) = .abs (nf a)', 'nf (.abs a) = nf a', DEF),
    ('nf: the sign dropped', None, 'mulN (.mul (.rat (-1)) (nf a))', 'mulN (nf a)', DEF),
    ('sameY: y equal to x', None, 'sameY .y .x = false', 'sameY .y .x = true', DEF),
    ('AntiderivLim without the limit', None, """ ∧
      Filter.Tendsto (fun s => a.val env s) (nhdsWithin t {t}ᶜ) (nhds (F t)) := rfl""", ' := rfl', DEF),
    ('AntiderivLim without the value where defined', None, '(a.DefinedAt env t → F t = a.val env t) ∧\n', '\n', DEF),
    ('looseSame_limit: one direction', 'looseSame_limit', ' ↔\n', ' →\n', STMT),
    ('looseSame_antiderivLim with ha implicit', 'looseSame_antiderivLim', '(ha : AntiderivLim env a f I)', '{ha : AntiderivLim env a f I}', BIND),
    ('looseSame_antiderivLim without h', 'looseSame_antiderivLim', '(h : looseSame a b = true) ', '', STMT),
    ('checkFloor_sound: values, not limits (false: the formula is undefined at x = π)', 'checkFloor_sound',
     'AntiderivLim env a (fun t => f.val env t) Set.univ', '∀ t, HasDerivAt (fun s => a.val env s) (f.val env t) t', STMT),
    ('checkFloor_sound without the integrand defined', 'checkFloor_sound', '(∀ t, f.DefinedAt env t) ∧ ', '', STMT),
    ('checkFloor without the jump', None, 'checkA A\' B\' ⟨.mul .x (.add u (.neg v)), []⟩ P c\' x₀\' pv\'', 'true', DEF),
    ('checkFloor with an integrand undefined somewhere', None, '(defCond f).all condLine && ', '', DEF),
    ('checkFloor without the shown formula', None, 'looseSame (floorTree S P q) a &&', 'true &&', DEF),
    ('condLine: cos ≠ 0 assumed', None, 'condLine (.cosNe0 a) = false', 'condLine (.cosNe0 a) = true', DEF),
    ('ratLine: the sign not checked (−x² + x − 1 > 0)', None, ' && (!pos || decide (0 < v.num.eval 0 * v.den.eval 0))', '', DEF),
    ('ratLine: a parameter read as 0', None, 'Risch.Analytic.ArcG0.Plain a &&', 'true &&', DEF),
    ('noZero: the zero polynomial', None, 'p != 0 && ', '', DEF),
    ('endL: arctan at −∞ is π/2', None, 'if p then 1/2 else -1/2', 'if p then 1/2 else 1/2', DEF),
]
HONEST = [('unchanged', None, None), ('whitespace only', 'theorem checkA_sound :', 'theorem  checkA_sound :')]

T = ROOT / 'Test' / 'Adr78Atoms.lean'
PATHS = ['#guard steps A27 B27 d27 (.add (.rpow x 2) (.abs x)) c27', '#guard no A27 B27 d27 (.add (.rpow x 2) (.abs x)) c27']


def path_check(text):
    return [f"path: {s!r} occurs {text.count(s)} times" for s in PATHS if text.count(s) != 1]


def block(src, name):
    """The span of the statement `name`: to the next `-- ` comment."""
    i = src.index(f"\ntheorem {name} ") + 1
    j = src.find("\n-- ", i)
    return i, (len(src) if j < 0 else j)


def compile_copy(work, k, text):
    d = work / str(k)
    d.mkdir()
    f = d / "Adr78Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", "-DautoImplicit=false", str(f)], cwd=ROOT, timeout=300)
    return r.returncode, r.stdout + r.stderr


def main():
    work = Path(tempfile.mkdtemp(prefix="test_adr78_statements-", dir=SCRATCH))
    src, fails, jobs = SRC.read_text(encoding="utf-8"), [], []
    for name, stmt, old, new, why in [(n, None, o, w, None) for n, o, w in HONEST] + PERTURB:
        i, j = block(src, stmt) if stmt else (0, len(src))
        if old is not None and src[i:j].count(old) != 1:
            fails.append(f"{name}: the pattern occurs {src[i:j].count(old)} times (the file changed?)")
            continue
        jobs.append((name, why, src if old is None else src[:i] + src[i:j].replace(old, new) + src[j:]))
    with ThreadPoolExecutor(4) as ex:
        res = list(ex.map(lambda k: compile_copy(work, k, jobs[k][2]), range(len(jobs))))
    for (name, why, _), (rc, out) in zip(jobs, res):
        if why is None and (rc != 0 or "error" in out or "sorry" in out):
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
        # a perturbed copy must fail on its own mismatch, not on a crash or a missing import
        if why is not None and (rc != 1 or "error" not in out or "unknown module" in out):
            fails.append(f"{name}: not rejected as {why} (rc={rc}): {out[:200]}")
    text = T.read_text(encoding="utf-8")
    fails += path_check(text)
    for s in PATHS:
        if not path_check(text.replace(s, s.replace("(.rpow x 2)", "(.rpow x 3)"))):
            fails.append(f"path control ({s!r} altered) was not rejected")
    if fails:
        print("Adr78Statements negative control FAILED:\n" + "\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr78Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} negative controls; "
          f"path-test statement check passed ({len(PATHS)} #guards), {len(PATHS)} negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
