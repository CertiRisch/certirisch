"""Negative control for Test/Adr44Statements.lean (run: python3 scripts/test_adr44_statements.py).

`Test/Adr44Statements.lean` restates ADR 0044's signed-off statements (P-S0–P-S9: `logTowerB_iff`,
`regularS_iff`, `repOfS_ok`, `exists_baseS`, `walk_repS`, `repOfS_sound`, `towerModelS`,
`adjoin_range_of_isRepS`, `integrateP_sound`, `integrateP_nonvacuous`, `PD_total`,
`integrateP_ne_unknown`, `integrateP_sound_indep`, and amendment A's `integrateP_sound_indepFQ`) verbatim, each proved by the repository theorem
of the same name, with `type_of%` `rfl` and `#same_binders` comparisons, and pins the definitions
P-D1–P-D7 (`regularS`, `repOfS`, `logTowerB`, `PD`, `ParamResult`, `integrateP`,
`ParamResult.Holds`) by copies of the signed-off bodies (`rfl`, `logTowerB` by induction, `Holds`
by cases), `ParamResult` by its constructors' types and an exhaustive `match`. This script shows the
check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile, and the
unmodified copy (and a whitespace-only change) must pass. On the pattern of
`scripts/test_adr39_statements.py` (its harness, unchanged); the perturbations include a true
statement that differs from the signed-off text (P-S8 as `Sound` instead of `Total`), a binder kind,
and a change to each pinned definition body. Copies are compiled from the repo root in a fresh
per-run directory ~/scratch/test_adr44_statements-XXXXXXXX/ (rule 8), removed when the run passes
and kept for inspection when it fails. At most `--jobs N` compiles at once (default 2).
"""

import argparse
import os
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr44Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("P-S0 logTowerB_iff one direction",
     "(logTowerB T = true ↔ T.IsLogTower) := by",
     "(logTowerB T = true → T.IsLogTower) := by",
     "a weaker statement than signed off"),
    ("P-S0 regularS_iff one direction",
     "regularS T = true ↔ IsRegularTowerK T := by",
     "regularS T = true → IsRegularTowerK T := by",
     "a weaker statement than signed off"),
    ("P-S1 repOfS_ok with o explicit",
     "theorem repOfS_ok {e : ExprK K} {c : RepCertK} {o : RepOutK K} (h",
     "theorem repOfS_ok {e : ExprK K} {c : RepCertK} (o : RepOutK K) (h",
     "a binder kind (only #same_binders catches it)"),
    ("P-S2 exists_baseS without hσ",
     "(σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (X : L) (hX : X′ = 1) :",
     "(σ : K →+* L) (X : L) (hX : X′ = 1) :",
     "a hypothesis dropped (false: K9 needs constant constants)"),
    ("P-S3 walk_repS at X′ = 0",
     "    {X : L} (hX : X′ = 1) (hdef : e.Defined σ S X) {vs : List (ℕ × Ann)} {s : St K}",
     "    {X : L} (hX : X′ = 0) (hdef : e.Defined σ S X) {vs : List (ℕ × Ann)} {s : St K}",
     "a different hypothesis"),
    ("P-S4 repOfS_sound concluding φ o.top = X",
     "      ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval σ S X := by",
     "      ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧ φ o.top = X := by",
     "a different conclusion"),
    ("P-S6 towerModelS without Defined",
     "    ∃ S : ExpLog (LvlK K o.n), e.Defined (LvlK.cst o.n) S (LvlK.x o.n) ∧\n      e.eval (LvlK.cst o.n) S (LvlK.x o.n) = o.top := by",
     "    ∃ S : ExpLog (LvlK K o.n), e.eval (LvlK.cst o.n) S (LvlK.x o.n) = o.top := by",
     "a weaker statement than signed off"),
    ("P-S5 adjoin_range_of_isRepS concluding ⊥",
     "    IntermediateField.adjoin C (Set.range φ) = ⊤ := by",
     "    IntermediateField.adjoin C (Set.range φ) = ⊥ := by",
     "a different conclusion"),
    ("P-S5 integrateP_sound without X′ = 1",
     "(hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)\n    (hgen : IntermediateField.adjoin C\n      (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)\n    (hdef : e.Defined ((algebraMap C L).comp κ) S X) :\n    (integrateP prod e).Holds κ S X := by",
     "(hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L)\n    (hgen : IntermediateField.adjoin C\n      (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)\n    (hdef : e.Defined ((algebraMap C L).comp κ) S X) :\n    (integrateP prod e).Holds κ S X := by",
     "a hypothesis dropped"),
    ("P-S7 integrateP_nonvacuous with e undefined",
     "      e.Defined ((algebraMap C L).comp κ) S X := by\n  apply _root_.Risch.PF.integrateP_nonvacuous",
     "      ¬ e.Defined ((algebraMap C L).comp κ) S X := by\n  apply _root_.Risch.PF.integrateP_nonvacuous",
     "a different conclusion"),
    ("P-S8 PD stated Sound instead of Total",
     "theorem PD_total : (PD : RunParamsK K).Total checkTowerS := by",
     "theorem PD_total : RunParamsK.Sound.{0} (PD : RunParamsK K) checkTowerS := by",
     "a true statement that differs from the signed-off text (dyn_sound)"),
    ("P-S8 integrateP_ne_unknown without IsLogTower",
     "theorem integrateP_ne_unknown {n : ℕ} (T : TowerK K n) (hT : T.IsLogTower) (f : LvlK K n) :",
     "theorem integrateP_ne_unknown {n : ℕ} (T : TowerK K n) (f : LvlK K n) :",
     "a hypothesis dropped"),
    ("P-S9 integrateP_sound_indep without independence",
     "    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :\n    ∃ κ : QT k →+* C,",
     "    (γ : Fin (k + 1) → C) :\n    ∃ κ : QT k →+* C,",
     "a hypothesis dropped (false: dependent values have no field hom)"),
    ("P-D1 regularS accepts every tower",
     "  | .regular => true\n  | _ => false\n\nexample : @regularS_C = @Risch.PF.regularS := rfl",
     "  | _ => true\n\nexample : @regularS_C = @Risch.PF.regularS := rfl",
     "a different definition body"),
    ("P-D2 repOfS without the length check",
     '  if s.val.length ≠ sub.length then throw "not every subterm is visited"\n  if !Risch.PF.regularS s.T',
     '  if !Risch.PF.regularS s.T',
     "a different definition body (equivalent in effect, review M2; the pin is textual)"),
    ("P-D3 logTowerB accepts exp steps",
     "  | _, .snoc _ (.exp _) => false\n\nexample : ∀ {n : ℕ} (T : TowerK K n), logTowerB_C T",
     "  | _, .snoc _ (.exp _) => true\n\nexample : ∀ {n : ℕ} (T : TowerK K n), logTowerB_C T",
     "a different definition body"),
    ("P-D4 PD with the stage `no`",
     "def PD_C : RunParamsK K :=\n  RunParamsK.ofFP (FactorProducer.dyn0 K) (fun n => FactorProducer.dyn K (LvlK K n))\n    (fun T lc w => limitedIntegrateXK T lc w)\n",
     "def PD_C : RunParamsK K :=\n  { RunParamsK.ofFP (FactorProducer.dyn0 K) (fun n => FactorProducer.dyn K (LvlK K n))\n    (fun T lc w => limitedIntegrateXK T lc w) with stage := fun _ _ _ => .no }\n",
     "a different definition body (the review's M5)"),
    ("P-D5 ParamResult.ran without the log-tower proof",
     "      Risch.PF.logTowerB o.T = true → RischResultK o.T o.top → Risch.PF.ParamResult e := rfl",
     "      RischResultK o.T o.top → Risch.PF.ParamResult e := rfl",
     "a different constructor type"),
    ("P-D5 ParamResult constructor set, refused missing",
     "  | .ran .. => 0\n  | .refused _ => 1",
     "  | .ran .. => 0",
     "a non-exhaustive match: the constructor set differs"),
    ("P-D6 integrateP with another refusal text",
     '      else .refused "an exp step (S2b)"',
     '      else .refused "an exp step"',
     "a different definition body"),
    ("P-D7 Holds: integral read as its negation",
     "    | .integral _ _ => HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) S X)",
     "    | .integral _ _ => ¬ HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) S X)",
     "a different meaning"),
]
PERTURB += [
    ("P-S9A integrateP_sound_indepFQ without independence",
     "    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :\n    ∃ κ : FQ k →+* C,",
     "    (γ : Fin (k + 1) → C) :\n    ∃ κ : FQ k →+* C,",
     "a hypothesis dropped (false: γ = 0)"),
    ("P-S9A over QT k's reading",
     "    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k i) = γ i) ∧",
     "    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k 0) = γ i) ∧",
     "a different reading of the parameters (false)"),
]

# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem regularS_iff {n', 'theorem  regularS_iff {n')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr44Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=2, help="compiles at once (default 2)")
    jobs = ap.parse_args().jobs
    if jobs < 1:
        ap.error("--jobs must be at least 1")
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr44_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    # every control as (kind, name, text, why); a pattern that does not occur once is a failure
    # found before any compile
    fails, todo = [], []
    for name, old, new in HONEST:
        if old is not None and src.count(old) != 1:
            fails.append((len(todo), f"{name}: pattern occurs {src.count(old)} times"))
            continue
        todo.append(("honest", name, src if old is None else src.replace(old, new), None))
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append((len(todo), f"{name}: pattern occurs {src.count(old)} times (the file changed?)"))
            continue
        todo.append(("perturb", name, src.replace(old, new), why))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda c: compile_copy(work, c[1], c[2]), todo))
    for i, ((kind, name, _, why), (rc, out)) in enumerate(zip(todo, results)):
        if kind == "honest" and (rc != 0 or "error" in out):
            fails.append((i, f"{name}: expected to compile, got rc={rc}: {out[:300]}"))
        elif kind == "perturb" and rc == 0 and "error" not in out:
            fails.append((i, f"{name}: perturbed copy compiled ({why})"))
    fails = [f for _, f in sorted(fails, key=lambda x: x[0])]
    if fails:
        print("Adr44Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr44Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; {len(todo)} compiles, {jobs} at a time)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
