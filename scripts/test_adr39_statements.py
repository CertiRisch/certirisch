"""Negative control for Test/Adr39Statements.lean (run: python3 scripts/test_adr39_statements.py).

`Test/Adr39Statements.lean` restates ADR 0039's signed-off statements merged at M0 (S1′–S5, S8,
S8b, S8c, S12, `toRatLawful_iff`) and at M1 (`lvlToConst_lawful`, `logStageK_ofQ`,
`logStageK_dyn_ok`, `logStageK0_dyn_ok`, S9a, `exists_realizationK`) and at M2 (S10a–S10c,
`run_int_or_no_of`, `run_int_or_no`, `ofQ_sound`, `ofQ_total`, `polyIntK_deriv`, `ippLoop_ne_err_chk`,
`Total.ippLoop_ne_err`, `ofFP_dyn_total`, `RischResult.toK_holds`, `runXK_exp`) verbatim, pins
`RunParamsK.Sound`/`Total` by their fields' types and `RischResult.toK` by a body copy, and pins D5–D6's
definitions (copies of the bodies, constructor types, constructor sets; M1), each proved by the repository theorem of the same name,
with `type_of%` `rfl` and `#same_binders` comparisons; it pins D1's and D4's class fields by their
types, and D2–D4's definitions by copies of the signed-off bodies equal to the repository's (by
`rfl`, and `cvar` by induction). This script shows the check has teeth (CLAUDE.md rules 9, 9b):
each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only
change) must pass. On the pattern of `scripts/test_adr38_statements.py`; the perturbations include
true statements that differ from the signed-off text (S8 at another value, a binder kind), and a
change to each pinned definition body. Copies are compiled from the repo root in a fresh per-run
directory ~/scratch/test_adr39_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
for inspection when it fails.

It also checks **the M1 mutation spec's test body for drift** (the lead, 2026-11-18): harness rule
10 needs test files without `import` lines, so `notes/decisions/0039-m1-mutants.json` names
`Test/Bodies/Adr39M1.lean`, a copy of `Test/Adr39M1.lean` without its header `import`
lines. The copy must equal that text exactly; the check runs first, with its own controls (an
honest pair accepted; an edited body, a body keeping the import, a truncated body, a trailing
newline, a test file changed under an unchanged body, and an empty body rejected).
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr39Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))
M1_TESTS = ROOT / "Test" / "Adr39M1.lean"
M1_BODY = ROOT / "Test" / "Bodies" / "Adr39M1.lean"


def test_body(text):
    """`text` without its header `import` lines (Lean allows `import` only before any other
    command, so later lines starting `import` are inside comments and are kept)."""
    lines = text.split("\n")
    i = 0
    while i < len(lines) and (re.match(r"import\s", lines[i]) or not lines[i].strip()):
        i += 1
    header = [l for l in lines[:i] if not re.match(r"import\s", l)]
    return "\n".join(header + lines[i:])


def body_drift(test_text, body_text):
    """None if `body_text` is `test_text` without its header imports, else the reason."""
    want = test_body(test_text)
    if body_text == want:
        return None
    a, b = want.split("\n"), body_text.split("\n")
    for k, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return f"line {k + 1} differs: {y[:80]!r} (expected {x[:80]!r})"
    return f"length differs: {len(b)} lines (expected {len(a)})"


def drift_check():
    """The real check and its controls; returns the list of failures."""
    t, b = M1_TESTS.read_text(encoding="utf-8"), M1_BODY.read_text(encoding="utf-8")
    fails = []
    r = body_drift(t, b)
    if r is not None:
        fails.append(f"drift: {M1_BODY.relative_to(ROOT)} is not {M1_TESTS.relative_to(ROOT)} "
                     f"without its import line: {r}")
        return fails
    guard = "#guard "
    if guard not in b or not t.startswith("import "):
        return fails + ["drift controls: no #guard in the body, or no import line in the test file"]
    i = b.index(guard)
    controls = [
        ("an edited body", t, b[:i] + "#guard true -- " + b[i + len(guard):]),
        ("a body keeping the import line", t, t),
        ("a truncated body", t, b.rsplit("\n", 2)[0]),
        ("a trailing newline added", t, b + "\n"),
        ("the test file changed under an unchanged body", t.replace(guard, "-- " + guard, 1), b),
        ("an empty body", t, ""),
    ]
    for name, tt, bb in controls:
        if body_drift(tt, bb) is None:
            fails.append(f"drift control not rejected: {name}")
    return fails

# (name, old, new, why it must fail)
PERTURB = [
    ("S2 with c i + 1",
     "= ∑ i, c i • fracFrame F (F.get i) := by",
     "= ∑ i, (c i + 1) • fracFrame F (F.get i) := by",
     "a different, false statement"),
    ("S3 concluding the frame is zero",
     "(h : fracFrame F (∑ i, (c i : Frac K) * F.get i) = 0) : ∑ i, (c i : Frac K) * F.get i = 0 := by",
     "(h : fracFrame F (∑ i, (c i : Frac K) * F.get i) = 0) : fracFrame F (∑ i, (c i : Frac K) * F.get i) = 0 := by",
     "a different (trivial) statement than signed off"),
    ("S5 with the lawful instance explicit",
     "    [hK : ToRatLawful K] : ToRatLawful (Frac K) := by",
     "    (hK : ToRatLawful K) : ToRatLawful (Frac K) := by",
     "a binder kind (only #same_binders catches it)"),
    ("S8 at the value 2",
     "theorem evalQT_zero_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 0 := by",
     "theorem evalQT_zero_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 2 := by",
     "a true statement that differs from the signed-off text"),
    ("S12 one direction only",
     "(a : Risch.NumField.NF P) (q : ℚ) : nfToRat a = some q ↔ a = (q : Risch.NumField.NF P) := by",
     "(a : Risch.NumField.NF P) (q : ℚ) : nfToRat a = some q → a = (q : Risch.NumField.NF P) := by",
     "a weaker statement than signed off (soundness without completeness)"),
    ("D1 frame_inj concluding a single member is zero",
     "    ConstSpan.frame F (∑ i, (c i : K) * F.get i) = 0 → ∑ i, (c i : K) * F.get i = 0 := rfl",
     "    ConstSpan.frame F (∑ i, (c i : K) * F.get i) = 0 → F.length = 0 := rfl",
     "a different class field"),
    ("D4 ratCast dropped to True",
     "    [inst_2 : ToRat K] [self : ToRatLawful K] (q : ℚ), ToRat.toRat? (q : K) = some q := rfl",
     "    [inst_2 : ToRat K] [self : ToRatLawful K] (q : ℚ), True := rfl",
     "the completeness law removed (review M-2's mutant CP7)"),
    ("D2 clearP without the denominator test",
     "  if b.1.den = 1 then b.1.num else 0",
     "  b.1.num",
     "a different definition body"),
    ("D2 lowFam to degree degB - 1",
     "  (F.map fun f => (List.range (C_degB F + 1)).map fun j => (C_clearP F f).coeff j).flatten",
     "  (F.map fun f => (List.range (C_degB F)).map fun j => (C_clearP F f).coeff j).flatten",
     "a different definition body"),
    ("D2 fracFrame with the indices swapped",
     "((C_clearP F a).coeff (i.val / w)) ⟨i.val % w, Nat.mod_lt _ h⟩",
     "((C_clearP F a).coeff (i.val % w)) ⟨i.val % w, Nat.mod_lt _ h⟩",
     "a different definition body"),
    ("D3 QT one level higher",
     "def C_QT (k : ℕ) : Type := LvlK ℚ k",
     "def C_QT (k : ℕ) : Type := LvlK ℚ (k + 1)",
     "a different definition body"),
    ("D3 cvar's new indeterminate the old one",
     "  | k + 1, i => Fin.lastCases (LvlK.t k) (fun j => LvlK.up (C_cvar k j)) i",
     "  | k + 1, i => Fin.lastCases (LvlK.up (C_cvar k 0)) (fun j => LvlK.up (C_cvar k j)) i",
     "a different definition body (only the induction catches it)"),
    ("D4 nfToRat testing coordinate 1",
     "    if ∀ i : Fin P.d, i.val ≠ 0 → Risch.NumField.NF.coord a i = 0 then",
     "    if ∀ i : Fin P.d, i.val ≠ 1 → Risch.NumField.NF.coord a i = 0 then",
     "a different definition body"),
    # M1 (ADR 0039 Part 2, Appendix C v3.2; the lead, 2026-11-18: pinned in M1's merge)
    ("M1 lvlToConst_lawful one level up",
     "theorem lvlToConst_lawful [CharZero K₀] (n : ℕ) : ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n) := by",
     "theorem lvlToConst_lawful [CharZero K₀] (n : ℕ) : ToConstLawful K₀ (LvlK K₀ (n + 1)) (LvlK.cst (n + 1)) := by",
     "a true statement that differs from the signed-off text"),
    ("M1 logStageK_ofQ with eta0 implicit",
     "    [FastResultant K] (η₀ : K) (f : Frac K) :",
     "    [FastResultant K] {η₀ : K} (f : Frac K) :",
     "a binder kind (only #same_binders catches it)"),
    ("M1 logStageK_dyn_ok without the nonzero-logs conjunct (XP11)",
     "        .ok v₀ logs roots ∧ checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p ∧\n        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by",
     "        .ok v₀ logs roots ∧ checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p := by",
     "a weaker statement than signed off (re-review L-1)"),
    ("M1 logStageK_dyn_ok with hT implicit",
     "    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))\n    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :",
     "    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))\n    {hT : (T.snoc (.log u hu)).IsLogTower} (hreg : IsRegularTowerK (T.snoc (.log u hu))) :",
     "a binder kind (only #same_binders catches it)"),
    ("M1 logStageK0_dyn_ok allowing no",
     "    ∃ v₀ logs roots p, logStageK (RingHom.id K₀) (FactorProducer.dyn0 K₀) 1 f = .ok v₀ logs roots ∧",
     "    logStageK (RingHom.id K₀) (FactorProducer.dyn0 K₀) 1 f = .no ∨\n    ∃ v₀ logs roots p, logStageK (RingHom.id K₀) (FactorProducer.dyn0 K₀) 1 f = .ok v₀ logs roots ∧",
     "a weaker statement than signed off (the base never answers no)"),
    ("M1 S9a over any C (IsAlgClosed dropped)",
     "theorem integralK_holds {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]",
     "theorem integralK_holds {C L : Type u} [Field C] [CharZero C] [Field L]",
     "a different statement than signed off"),
    ("M1 exists_realizationK without the constant map",
     "    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),\n      ρ.κ = κ := by",
     "    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),\n      True := by",
     "a weaker statement than signed off (v2 M-4: the realization's constant map is the given κ)"),
    # M2 (ADR 0039 Part 2, Appendix C v3.2; checklist item 14: pinned in M2's merge). Each altered
    # copy keeps its proof and fails only at its own comparison (checked one by one)
    ("M2 S10a with an extra Total hypothesis",
     "    (hP : RunParamsK.Sound.{u} P check) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]",
     "    (hP : RunParamsK.Sound.{u} P check) (hP' : P.Total check) {C L : Type u} [Field C]\n    [IsAlgClosed C] [CharZero C]",
     "a stronger hypothesis than signed off"),
    ("M2 polyIntK_deriv with p implicit",
     "theorem polyIntK_deriv (p : Poly K₀) :",
     "theorem polyIntK_deriv {p : Poly K₀} :",
     "a binder kind (only #same_binders catches it)"),
    ("M2 ippLoop_ne_err_chk with eta0 implicit",
     "    (η₀ : K) (LI : K → LIAnswer K) (hLI : ∀ a, LI a ≠ .fail)",
     "    {η₀ : K} (LI : K → LIAnswer K) (hLI : ∀ a, LI a ≠ .fail)",
     "a binder kind (only #same_binders catches it)"),
    ("M2 Total.ippLoop_ne_err for nonconstant p only",
     "    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :\n    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;\n      ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err := by",
     "    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu)))\n    (hp : 0 < p.natDegree) :\n    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;\n      ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err := by",
     "a stronger hypothesis than signed off"),
    ("M2 run_int_or_no_of for nonzero f only",
     "    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T) :\n    (∃ v logs roots, runXK P T f = .int v logs roots ∧\n      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no := by\n  apply _root_.Risch.S2.RunParamsK.Total.run_int_or_no_of",
     "    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T)\n    (hf : f ≠ 0) :\n    (∃ v logs roots, runXK P T f = .int v logs roots ∧\n      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no := by\n  apply _root_.Risch.S2.RunParamsK.Total.run_int_or_no_of",
     "a stronger hypothesis than signed off"),
    ("M2 run_int_or_no for nonzero f only",
     "    (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T) :\n    (∃ v logs roots, runXK P T f = .int v logs roots ∧\n      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no := by\n  apply _root_.Risch.S2.RunParamsK.Total.run_int_or_no <;>",
     "    (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T)\n    (hf : f ≠ 0) :\n    (∃ v logs roots, runXK P T f = .int v logs roots ∧\n      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no := by\n  apply _root_.Risch.S2.RunParamsK.Total.run_int_or_no <;>",
     "a stronger hypothesis than signed off"),
    ("M2 ofFP_dyn_total with hQ implicit",
     "    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hQ : Q.Total check) :",
     "    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} {hQ : Q.Total check} :",
     "a binder kind (only #same_binders catches it)"),
    ("M2 S10b for nonzero f only",
     "    {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) :\n    rischK₀ P check T f ≠ .unknown := by",
     "    {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) (hf : f ≠ 0) :\n    rischK₀ P check T f ≠ .unknown := by",
     "a stronger hypothesis than signed off"),
    ("M2 ofQ_sound at universe 0 only",
     "theorem RunParamsK.ofQ_sound : RunParamsK.Sound.{u} RunParamsK.ofQ checkQ := by",
     "theorem RunParamsK.ofQ_sound : RunParamsK.Sound.{0} RunParamsK.ofQ checkQ := by",
     "a weaker statement than signed off (realizations in one universe only)"),
    ("M2 ofQ_total with an extra hypothesis",
     "theorem RunParamsK.ofQ_total : RunParamsK.ofQ.Total checkQ := by",
     "theorem RunParamsK.ofQ_total (h : (0 : ℕ) = 0) : RunParamsK.ofQ.Total checkQ := by",
     "a different statement than signed off"),
    ("M2 RischResult.toK_holds with rho implicit",
     "    [Differential L] [Algebra C L] {n : ℕ} {T : Tower n} {f : Lvl n} (ρ : Realization T C L)",
     "    [Differential L] [Algebra C L] {n : ℕ} {T : Tower n} {f : Lvl n} {ρ : Realization T C L}",
     "a binder kind (only #same_binders catches it)"),
    ("M2 S10c for nonzero f only",
     "theorem rischK₀_ofQ {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n) :",
     "theorem rischK₀_ofQ {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n) (hf : f ≠ 0) :",
     "a stronger hypothesis than signed off"),
    ("M2 runXK_exp with P implicit",
     "    (P : RunParamsK K₀') {n : ℕ} (T : TowerK K₀' n) (b : LvlK K₀' n)",
     "    {P : RunParamsK K₀'} {n : ℕ} (T : TowerK K₀' n) (b : LvlK K₀' n)",
     "a binder kind (only #same_binders catches it)"),
    ("M2 Sound.stage_no about err",
     "      P.stage T u f = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]\n        [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.log u hu)) C L),\n        ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := rfl",
     "      P.stage T u f = .err → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]\n        [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.log u hu)) C L),\n        ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := rfl",
     "a different field"),
    ("M2 Sound.LI_no without the constant coefficient",
     "        ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w := rfl",
     "        ¬ ∃ b c : L, ρ.ρ lc = b′ + c * ρ.ρ w := rfl",
     "a different field"),
    ("M2 Sound.check_relation claiming regularity",
     "    ∀ {n} (T : TowerK K₀ n) (w : TowerRelationK T), check T = .relation w →\n      ¬ IsRegularTowerK T := rfl",
     "    ∀ {n} (T : TowerK K₀ n) (w : TowerRelationK T), check T = .relation w →\n      IsRegularTowerK T := rfl",
     "a different field"),
    ("M2 Sound.check_regular claiming nothing",
     "    ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T := rfl",
     "    ∀ {n} (T : TowerK K₀ n), check T = .regular → True := rfl",
     "a different field"),
    ("M2 Total.stage_ok without the nonzero-logs conjunct",
     "          checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧\n        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := rfl",
     "          checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p := rfl",
     "a different field (re-review L-1)"),
    ("M2 Total.stage0_ok without the nonzero-logs conjunct",
     "      (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧\n      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := rfl",
     "      (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p := rfl",
     "a different field (re-review L-1)"),
    ("M2 Total.LI_ne_fail about no",
     "    P.LI T lc (T.D u / u) ≠ .fail := rfl",
     "    P.LI T lc (T.D u / u) ≠ .no := rfl",
     "a different field"),
    ("M2 Total.LI_sol_ok failing the check",
     "    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true := rfl",
     "    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = false := rfl",
     "a different field (re-review L-2)"),
    ("M2 Total.check_ne_failed about regular",
     "    ∀ {n} (T : TowerK K₀ n), check T ≠ .failed := rfl",
     "    ∀ {n} (T : TowerK K₀ n), check T ≠ .regular := rfl",
     "a different field"),
    ("M2 RischResult.toK: unknown read as notElementary",
     "  | .unknown _ => .unknown\n  | .invalidTower w => .invalidTower w.toK",
     "  | .unknown _ => .notElementary\n  | .invalidTower w => .invalidTower w.toK",
     "a different definition body"),
    # D5–D6 definition bodies (the lead, 2026-11-18: pinned in M1's merge); each altered body is
    # type-correct and fails only at its comparison (rfl, induction, constructor type, match)
    ('D5 rootOkC without the B check',
     'decide (rs.B ≠ 0) && decide (rs.e ≠ 0) &&',
     'decide (rs.e ≠ 0) &&',
     'a different definition body'),
    ('D6a psNextK at k = 0 off by one',
     '  if k = 0 then (n : K₀) else',
     '  if k = 0 then (n + 1 : K₀) else',
     'a different definition body'),
    ('D6a psListK starting non-empty',
     '  | 0 => []\n  | k + 1 => C_psListK',
     '  | 0 => [0]\n  | k + 1 => C_psListK',
     'a different definition body'),
    ('D6a esymmK sign',
     'if i ≤ r.natDegree then (-1) ^ i * r.coeff',
     'if i ≤ r.natDegree then (-1) ^ (i + 1) * r.coeff',
     'a different definition body'),
    ('D6a powerSumsK one too many',
     'psListK (esymmK r) r.natDegree r.natDegree',
     'psListK (esymmK r) r.natDegree (r.natDegree + 1)',
     'a different definition body'),
    ('D6a contribK scaled',
     '    (ι rs.e * rs.B)',
     '    (ι rs.e * rs.B * 2)',
     'a different definition body'),
    ('D6a RootSumC.map Q replaced by A',
     'CompPoly.CPolynomial.mapRingHom φ rs.Q, rs.e,',
     'CompPoly.CPolynomial.mapRingHom φ rs.A, rs.e,',
     'a different definition body'),
    ('D6b checkTowerIntegralK accepting every root sum (XP3)',
     '  c.roots.all (rootOkC (LvlK.cst n)) &&',
     '  true &&',
     'a different definition body'),
    ('D6b TowerIntegralCert.toK dropping the logs',
     '⟨c.v, c.logs, c.roots.map RootSumC.ofQ⟩',
     '⟨c.v, [], c.roots.map RootSumC.ofQ⟩',
     'a different definition body'),
    ('D6c fracToConst ignoring the denominator',
     'r (f.1.num.coeff 0 / f.1.den.coeff 0)',
     'r (f.1.num.coeff 0)',
     'a different definition body'),
    ('D6c lvlToConst reading nothing at the base',
     '  | 0 => fracToConst (K := K₀) some',
     '  | 0 => fracToConst (K := K₀) (fun _ => none)',
     'a different definition body'),
    ('D6c lvlToConstInst reading nothing',
     'ToConst K₀ (LvlK K₀ n) := ⟨lvlToConst n⟩',
     'ToConst K₀ (LvlK K₀ n) := ⟨fun _ => none⟩',
     'a different definition body'),
    ('D6c readMonicK failing only if all fail',
     '  if cs.any Option.isNone then none else',
     '  if cs.all Option.isNone then none else',
     'a different definition body'),
    ('D6c FactorProducer.ofQ proposing no roots (XP2)',
     '⟨readMonic, sqfreeQ, Poly.fastRationalRoots, fun rest => [rest]⟩',
     '⟨readMonic, sqfreeQ, fun _ => [], fun rest => [rest]⟩',
     'a different definition body'),
    ('D6c FactorProducer.dyn proposing no factors',
     '    fun _ => [], fun rest => [rest]⟩',
     '    fun _ => [], fun _ => []⟩',
     'a different definition body'),
    ('D6c selfConst reading nothing',
     'def C_selfConst (K₀ : Type) : ToConst K₀ K₀ := ⟨some⟩',
     'def C_selfConst (K₀ : Type) : ToConst K₀ K₀ := ⟨fun _ => none⟩',
     'a different definition body'),
    ('D6c dyn0 with a reader that reads nothing',
     '@FactorProducer.dyn K₀ _ _ K₀ _ _ (selfConst K₀)',
     '@FactorProducer.dyn K₀ _ _ K₀ _ _ ⟨fun _ => none⟩',
     'a different definition body'),
    ('D6d RunResG.toC no as an internal error',
     '  | .int v logs roots => .int v logs (roots.map RootSumC.ofQ)\n  | .no => .no',
     '  | .int v logs roots => .int v logs (roots.map RootSumC.ofQ)\n  | .no => .internalError',
     'a different definition body'),
    ('D6d LogRes.toC no as err',
     '  | .ok v₀ logs roots _ => .ok v₀ logs (roots.map RootSumC.ofQ)\n  | .no => .no',
     '  | .ok v₀ logs roots _ => .ok v₀ logs (roots.map RootSumC.ofQ)\n  | .no => .err',
     'a different definition body'),
    ('D6d remK dropping Dv0 (XM15)',
     '  f - v₀′ - (logs.map fun cu =>',
     '  f - (logs.map fun cu =>',
     'a different definition body'),
    ('D6d checkOkK dropping the root-sum check (XM9)',
     '  if roots.all (rootOkC (Frac.C.comp ι)) then ippEntryX',
     '  if true then ippEntryX',
     'a different definition body'),
    ('D6d stepRunK reading a failed check as no (XM10)',
     '    | none => .internalError\n    | some p =>\n    match ippLoop',
     '    | none => .no\n    | some p =>\n    match ippLoop',
     'a different definition body'),
    ('D6d baseRunK forgetting the polynomial part (XM6)',
     '| some p => .int (v₀ + Frac.mk (RatFn.ofPoly (polyIntK p))) logs roots',
     '| some p => .int v₀ logs roots',
     'a different definition body'),
    ('D6d polyIntK without the division',
     'if i = 0 then 0 else p.coeff (i - 1) / i',
     'if i = 0 then 0 else p.coeff (i - 1)',
     'a different definition body'),
    ('D6d runXK answering no on an exp step (XM8)',
     '  | _, .snoc _ (.exp _), _ => .notYetImplemented',
     '  | _, .snoc _ (.exp _), _ => .no',
     'a different definition body'),
    ("D6d RunParamsK.ofQ's LI with its arguments swapped (XP6)",
     '  LI T lc w := limitedIntegrateX T lc w',
     '  LI T lc w := limitedIntegrateX T w lc',
     'a different definition body'),
    ("D6d RunParamsK.ofFP's base with Dx = 0 (XP9's form)",
     'logStageK (RingHom.id K₀) fp0 1 f',
     'logStageK (RingHom.id K₀) fp0 0 f',
     'a different definition body'),
    ('D6e RischResultK.Holds: notElementary claims nothing (XP5)',
     '  | .notElementary => ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)',
     '  | .notElementary => True',
     'a different definition body'),
    ('D6e rischK0 reading no as unknown',
     '    | .no => .notElementary',
     '    | .no => .unknown',
     'a different definition body'),
    ('D6e TowerCheck.toK dropping relations (XM13)',
     '  | .relation w => .relation w.toK',
     '  | .relation _ => .failed',
     'a different definition body'),
    ('D6e checkQ always regular',
     'def C_checkQ {n : ℕ} (T : Tower n) : TowerCheckK T := (checkTower T).toK',
     'def C_checkQ {n : ℕ} (T : Tower n) : TowerCheckK T := .regular',
     'a different definition body'),
    ('M1 body unitTestK with a constant inverse',
     'if eRed RK (c * inv) = 1 then .unit inv else .fail',
     'if eRed RK (c * inv) = 1 then .unit 1 else .fail',
     'a different definition body'),
    ('M1 body dynRemK returning the divisor',
     '    if p.length < q.length then .gcd p else',
     '    if p.length < q.length then .gcd q else',
     'a different definition body'),
    ('M1 body dynGcdK not making the gcd monic',
     '| .unit li => .gcd (p.map fun x => eRed (CPolynomial.mapRingHom ι R) (x * li))',
     '| .unit li => .gcd p',
     'a different definition body'),
    ('M1 body monicK the identity',
     'def C_monicK (R : Poly K₀) : Poly K₀ := CPolynomial.C R.leadingCoeff⁻¹ * R',
     'def C_monicK (R : Poly K₀) : Poly K₀ := R',
     'a different definition body'),
    ('M1 body factorWitnessOkK accepting an empty list',
     '  decide (Rs ≠ []) && Rs.all',
     '  Rs.all',
     'a different definition body'),
    ('M1 body factorsOfK not making factors monic',
     'if factorWitnessOkK rest Rs then Rs.map monicK else [rest]',
     'if factorWitnessOkK rest Rs then Rs else [rest]',
     'a different definition body'),
    ('M1 body linK with the wrong sign',
     'rts.foldr (fun c acc => acc * (CPolynomial.X - CPolynomial.C c)) 1',
     'rts.foldr (fun c acc => acc * (CPolynomial.X + CPolynomial.C c)) 1',
     'a different definition body'),
    ('M1 body logOfRootK without B',
     '(c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (ι c) * B))))',
     '(c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (ι c)))))',
     'a different definition body'),
    ('M1 body rootSumOfSK with the Bezout sign flipped',
     'x.2.1, x.1.coeff 0, -x.2.2, 1, CPolynomial.modU P RF',
     'x.2.1, x.1.coeff 0, x.2.2, 1, CPolynomial.modU P RF',
     'a different definition body'),
    ("M1 body rootSumsBK dropping a split's second factor",
     '      | some l₁, some l₂ => some (l₁ ++ l₂)',
     '      | some l₁, some l₂ => some l₁',
     'a different definition body'),
    ('M1 body logPartBodyBK dropping the root sums',
     '    fun rss => (logs, rss.flatten)',
     '    fun rss => (logs, [])',
     'a different definition body'),
    ('M1 body logPartBK with eta0 = 0',
     '(fp.read R).bind (logPartBodyBK ι fp η₀ a B d)',
     '(fp.read R).bind (logPartBodyBK ι fp 0 a B d)',
     'a different definition body'),
    ('M1 body rootSumFK at the wrong subresultant',
     'match prs.find? (fun r => r.length == m + 1) with',
     'match prs.find? (fun r => r.length == m) with',
     'a different definition body'),
    ('M1 body logPartBodyFK dropping the root sums',
     '    fun rss => (logs, rss)\n',
     '    fun rss => (logs, [])\n',
     'a different definition body'),
    ('M1 body logPartFK with R = 0',
     '(fp.read R).bind (logPartBodyFK ι fp η₀ a B d R)',
     '(fp.read R).bind (logPartBodyFK ι fp η₀ a B d 0)',
     'a different definition body'),
    ("M1 body logInputsK's resultant without B",
     '(qad.2.1, B, qad.2.2, rtResultantM qad.2.1 B qad.2.2)',
     '(qad.2.1, B, qad.2.2, rtResultantM qad.2.1 0 qad.2.2)',
     'a different definition body'),
    ('M1 body logStageTailK dropping the logs',
     '    | some _ => .ok v₀ logs roots\n',
     '    | some _ => .ok v₀ [] roots\n',
     'a different definition body'),
    ('M1 body logStageFastK with v0 = 0',
     '    | some _ => some (.ok v₀ logs roots)',
     '    | some _ => some (.ok 0 logs roots)',
     'a different definition body'),
    ("M1 body logStageK's residue exit without the degree test",
     'if 0 < I.2.2.1.natDegree ∧ monicConstB I.2.2.2 = false then .no else',
     'if monicConstB I.2.2.2 = false then .no else',
     'a different definition body'),
    ('D5 RootSumC.mk missing a field',
     'Poly K₀ → Poly K → Poly K₀ → Poly K₀ → Poly K → K → Poly K → K₀ → Poly K → Poly K →\n      RootSumC K₀ K)',
     'Poly K₀ → Poly K → Poly K₀ → Poly K₀ → Poly K → K → Poly K → K₀ → Poly K →\n      RootSumC K₀ K)',
     'a different constructor type'),
    ('D6b TowerIntegralCertK logs without coefficients',
     '      LvlK K₀ n → List (K₀ × LvlK K₀ n) → List (RootSumC K₀ (LvlK K₀ n)) →',
     '      LvlK K₀ n → List (LvlK K₀ n) → List (RootSumC K₀ (LvlK K₀ n)) →',
     'a different definition body'),
    ('D6c ToConst total',
     '({K₀ K : Type} → (K → Option K₀) → ToConst K₀ K)',
     '({K₀ K : Type} → (K → K₀) → ToConst K₀ K)',
     'a different constructor type'),
    ('D6c ToConstLawful without completeness (XP1)',
     '      (∀ (c : K₀), ToConst.toConst? (ι c) = some c) → ToConstLawful K₀ K ι := rfl',
     '      ToConstLawful K₀ K ι := rfl',
     'a different constructor type'),
    ('D6c FactorProducer without roots',
     '(Poly K → Option (Poly K₀)) → (Poly K₀ → Poly K₀) → (Poly K₀ → List K₀) →',
     '(Poly K → Option (Poly K₀)) → (Poly K₀ → Poly K₀) →',
     'a different constructor type'),
    ('D6d RunResC.int logs without coefficients',
     '    F → List (K₀ × F) → List (RootSumC K₀ F) → RunResC K₀ F) := rfl',
     '    F → List F → List (RootSumC K₀ F) → RunResC K₀ F) := rfl',
     'a different constructor type'),
    ("D6d LogResC.ok with a remainder (v1's form, H-1)",
     '    Frac K → List (K₀ × Frac K) → List (RootSumC K₀ (Frac K)) → LogResC K₀ K) := rfl',
     '    Frac K → List (K₀ × Frac K) → List (RootSumC K₀ (Frac K)) → Poly K → LogResC K₀ K) := rfl',
     'a different constructor type'),
    ('D6d RunParamsK stage on level n',
     '      ({n : ℕ} → TowerK K₀ n → LvlK K₀ n → LvlK K₀ (n + 1) → LogResC K₀ (LvlK K₀ n)) →',
     '      ({n : ℕ} → TowerK K₀ n → LvlK K₀ n → LvlK K₀ n → LogResC K₀ (LvlK K₀ n)) →',
     'a different constructor type'),
    ("D6e RealizationK without the constant map's compatibility (XP4)",
     '        (∀ (c : K₀), ρ ((LvlK.cst n) c) = (algebraMap C L) (κ c)) →\n',
     '',
     'a different constructor type'),
    ('D6e RischResultK.integral unchecked',
     '      (c : TowerIntegralCertK T f) → checkTowerIntegralK T f c = true → RischResultK T f) := rfl',
     '      (c : TowerIntegralCertK T f) → RischResultK T f) := rfl',
     'a different constructor type'),
    ('D6e RischResultK.invalidTower without a witness',
     '      TowerRelationK T → RischResultK T f) := rfl',
     '      RischResultK T f) := rfl',
     'a different constructor type'),
    ('M1 UnitTestC.unit over K0',
     '    Poly K → UnitTestC K₀ K) := rfl',
     '    Poly K₀ → UnitTestC K₀ K) := rfl',
     'a different constructor type'),
    ('M1 UnitTestC.split one factor',
     '    Poly K₀ → Poly K₀ → UnitTestC K₀ K) := rfl',
     '    Poly K₀ → UnitTestC K₀ K) := rfl',
     'a different constructor type'),
    ('M1 DynGcdC.gcd one entry',
     '    List (Poly K) → DynGcdC K₀ K) := rfl',
     '    Poly K → DynGcdC K₀ K) := rfl',
     'a different constructor type'),
    ('M1 DynGcdC.split one factor',
     '    Poly K₀ → Poly K₀ → DynGcdC K₀ K) := rfl',
     '    Poly K₀ → DynGcdC K₀ K) := rfl',
     'a different constructor type'),
    ("D6d RunResC's constructor set (an arm removed)",
     '  | .int .. => 0 | .no => 1 | .internalError => 2 | .notYetImplemented => 3',
     '  | .int .. => 0 | .no => 1 | .internalError => 2',
     'a different constructor set'),
    ("D6d LogResC's constructor set",
     '  | .ok .. => 0 | .no => 1 | .err => 2',
     '  | .ok .. => 0 | .no => 1',
     'a different constructor set'),
    ("D6e RischResultK's constructor set",
     '  | .integral .. => 0 | .notElementary => 1 | .unknown => 2 | .invalidTower _ => 3',
     '  | .integral .. => 0 | .notElementary => 1 | .unknown => 2',
     'a different constructor set'),
    ("M1 UnitTestC's constructor set",
     '  | .unit _ => 0 | .split .. => 1 | .fail => 2',
     '  | .unit _ => 0 | .split .. => 1',
     'a different constructor set'),
    ("M1 DynGcdC's constructor set",
     '  | .gcd _ => 0 | .split .. => 1 | .fail => 2',
     '  | .gcd _ => 0 | .split .. => 1',
     'a different constructor set'),
]
# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem evalQT_one_none :', 'theorem  evalQT_one_none :')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr39Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                       timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr39_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = drift_check()
    for name, old, new in HONEST:
        text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        rc, out = compile_copy(work, name, src.replace(old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr39Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr39Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls); M1 test body matches Test/Adr39M1.lean (1 positive, 6 negative "
          f"drift controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
