"""Negative control for Test/Adr53Statements.lean (run: python3 scripts/test_adr53_statements.py).

`Test/Adr53Statements.lean` restates ADR 0053's signed-off statements (TP-S0a–TP-S10, v3) verbatim,
each proved by the repository theorem of the same name, with `type_of%` `rfl` and `#same_binders`
comparisons, and pins the signed-off definitions TD1–TD9: bodies by copies (`rfl`), the recursive
ones by their defining equations, the inductive and structure types by their constructors' types
(and exhaustive matches or case splits). This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a
whitespace-only change) must pass. The harness is ADR 0047's (`scripts/test_adr47_statements.py`,
unchanged but for the file names). The perturbations include true statements that differ from the
signed-off text, weaker statements, dropped hypotheses (false statements), a binder kind, a change
to each kind of definition pin, the meaning `TanRefuse.Meaning` perturbed twice (v2's
`undefined ↦ S e ∧ ¬ TanValid e`, re-review L-1, and `undefined ↦ True`, the re-review's
suggestion) and `TanCompleteOn` with a field dropped. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr53_statements-XXXXXXXX/ (rule 8), removed when the run
passes and kept for inspection when it fails. At most `--jobs N` compiles at once (default 2).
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
from statement_perturb import perturb, sorry_for  # noqa: E402  (T5: only the pins judge a perturbed statement)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr53Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    # theorems
    ("TP-S0a C 0 = 0",
     "    T.S 0 = 0 ∧ T.C 0 = 1 ∧ T.S (-a) = -T.S a ∧ T.C (-a) = T.C a := by",
     "    T.S 0 = 0 ∧ T.C 0 = 0 ∧ T.S (-a) = -T.S a ∧ T.C (-a) = T.C a := by",
     "a different conclusion (false)"),
    ("TP-S0b without ha'",
     "theorem TrigFns.half_angle (a : L) (ha : a ∈ T.A) (ha' : a′ ≠ 0) :",
     "theorem TrigFns.half_angle (a : L) (ha : a ∈ T.A) :",
     "a hypothesis dropped (false)"),
    ("TP-S0c sign",
     "theorem TrigFns.deriv_C (a : L) (ha : a ∈ T.A) : (T.C a)′ = -(a′ * T.S a) := by",
     "theorem TrigFns.deriv_C (a : L) (ha : a ∈ T.A) : (T.C a)′ = a′ * T.S a := by",
     "a different conclusion (false)"),
    ("TP-S1a one direction",
     "theorem ratOf?_spec (c : K) (r : ℚ) : ratOf? c = some r ↔ c = (r : K) := by",
     "theorem ratOf?_spec (c : K) (r : ℚ) : ratOf? c = some r → c = (r : K) := by",
     "a weaker statement than signed off"),
    ("TP-S1b one direction",
     "theorem linT_iff (e : ExprT K) (α β : K) : linT e = some (α, β) ↔ Affine e α β := by",
     "theorem linT_iff (e : ExprT K) (α β : K) : linT e = some (α, β) → Affine e α β := by",
     "a weaker statement than signed off"),
    ("TP-S1c without h0",
     "theorem qgcd_spec (rs : List ℚ) (hne : rs ≠ []) (h0 : ∀ r ∈ rs, r ≠ 0) :",
     "theorem qgcd_spec (rs : List ℚ) (hne : rs ≠ []) :",
     "a hypothesis dropped (false: rs = [0])"),
    ("TP-S2 without hdef",
     "    (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1) (hdef : e.Defined σ T X) :\n    let θ₀",
     "    (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1) :\n    let θ₀",
     "a hypothesis dropped (false)"),
    ("TP-S3 κ implicit",
     "    [Field L] [Differential L] [Algebra C L] (κ : K →+* C)\n    (hconst",
     "    [Field L] [Differential L] [Algebra C L] {κ : K →+* C}\n    (hconst",
     "a binder kind (only #same_binders catches it)"),
    ("TP-S3 without hdef",
     "    (hdef : e.Defined ((algebraMap C L).comp κ) T X) : (tanRun e).Holds κ T X := by",
     "    : (tanRun e).Holds κ T X := by",
     "a hypothesis dropped (false)"),
    ("TP-S3A without hγ",
     "    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :\n    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k i) = γ i) ∧",
     "    (γ : Fin (k + 1) → C) :\n    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k i) = γ i) ∧",
     "a hypothesis dropped (false: γ = 0)"),
    ("TP-S4 notElementary",
     "    ∃ c h, tanRun e = .ran p hp (.integral c h) := by",
     "    tanRun e = .ran p hp .notElementary := by",
     "a different conclusion (false)"),
    ("TP-S5 negated",
     "theorem inTanClass_of_toTan (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) :\n    InTanClass e := by",
     "theorem inTanClass_of_toTan (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) :\n    ¬ InTanClass e := by",
     "a different conclusion (false)"),
    ("TP-S6 without hdef",
     "    (hdef : e.Defined σ T X) : ∃ p, toTan e = .ok p := by",
     "    : ∃ p, toTan e = .ok p := by",
     "a hypothesis dropped (false)"),
    ("TP-S7 without X′ = 1",
     "      (Risch.Analytic.X z₀)′ = 1 ∧\n",
     "",
     "a true statement weaker than signed off"),
    ("TP-S7b k + 2",
     "theorem exists_indep_complex (k : ℕ) : ∃ γ : Fin (k + 1) → ℂ, AlgebraicIndependent ℚ γ := by",
     "theorem exists_indep_complex (k : ℕ) : ∃ γ : Fin (k + 2) → ℂ, AlgebraicIndependent ℚ γ := by",
     "a true statement that differs from the signed-off text"),
    ("TP-S8a one direction",
     "    toTan e = .error .outOfClass ↔ ¬ InTanClass e := by",
     "    toTan e = .error .outOfClass → ¬ InTanClass e := by",
     "a weaker statement than signed off"),
    ("TP-S8b without hK",
     "theorem toTan_undefined_iff (e : ExprT K) (hK : Nonempty (K →+* ℂ)) :",
     "theorem toTan_undefined_iff (e : ExprT K) :",
     "a hypothesis dropped (false)"),
    ("TP-S9 one direction",
     "theorem inTanClass?_iff (e : ExprT K) : inTanClass? e = true ↔ InTanClass e := by",
     "theorem inTanClass?_iff (e : ExprT K) : inTanClass? e = true → InTanClass e := by",
     "a weaker statement than signed off"),
    ("TP-S10 without hK",
     "theorem tanRun_completeOn (hK : Nonempty (K →+* ℂ)) :",
     "theorem tanRun_completeOn :",
     "a hypothesis dropped (false)"),
    # definitions
    ("TD1 ExprT one constructor fewer",
     "  | .zpow _ _ => 6 | .sin _ => 7 | .cos _ => 8",
     "  | .zpow _ _ => 6 | .sin _ => 7",
     "a match no longer exhaustive"),
    ("TD1 trigArgs sin",
     "example : (ExprT.sin a).trigArgs = a :: a.trigArgs := by rw [ExprT.trigArgs]",
     "example : (ExprT.sin a).trigArgs = a.trigArgs := by rw [ExprT.trigArgs]",
     "a changed equation (M17's kind)"),
    ("TD2 TrigFns pyth",
     "    (∀ a ∈ A, S a ^ 2 + C a ^ 2 = 1) → TrigFns L := rfl",
     "    (∀ a ∈ A, S a ^ 2 + C a ^ 2 = 2) → TrigFns L := rfl",
     "a changed structure"),
    ("TD2 eval cos",
     "example : (ExprT.cos a).eval σ T X = T.C (a.eval σ T X) := by rw [ExprT.eval]",
     "example : (ExprT.cos a).eval σ T X = T.S (a.eval σ T X) := by rw [ExprT.eval]",
     "a changed equation"),
    ("TD2 Defined inv",
     "example : (ExprT.inv a).Defined σ T X = (a.Defined σ T X ∧ a.eval σ T X ≠ 0) := by",
     "example : (ExprT.inv a).Defined σ T X = a.Defined σ T X := by",
     "a changed equation"),
    ("TD3 linT mul",
     "      if a₁ = 0 then pure (b₁ * a₂, b₁ * b₂)",
     "      if a₁ = 0 then pure (b₁ * a₂, b₂)",
     "a changed equation (M14's kind)"),
    ("TD3 ratOf? frame index",
     "  match (List.finRange (ConstSpan.width [(1 : K)])).find? (fun j => w j ≠ 0) with",
     "  match (List.finRange (ConstSpan.width [(1 : K)])).find? (fun j => w j = 0) with",
     "a changed body"),
    ("TD3 qgcd lcm of numerators",
     "  ((rs.foldl (fun (g : ℕ) r => Nat.gcd g r.num.natAbs) 0 : ℕ) : ℚ) /",
     "  ((rs.foldl (fun (g : ℕ) r => Nat.lcm g r.num.natAbs) 0 : ℕ) : ℚ) /",
     "a changed body (M12)"),
    ("TD3 ratioTo without r ≠ 0",
     "  if r ≠ 0 ∧ ab.1 = (r : K) * a₀ ∧ ab.2 = (r : K) * b₀ then pure r else none\nexample : @ratioTo_C",
     "  if ab.1 = (r : K) * a₀ ∧ ab.2 = (r : K) * b₀ then pure r else none\nexample : @ratioTo_C",
     "a changed body (M19, review H-1)"),
    ("TD4 s1 without the 2",
     "example : (s1 : LvlK K 0) = 2 * tT / (1 + tT ^ 2) := rfl",
     "example : (s1 : LvlK K 0) = tT / (1 + tT ^ 2) := rfl",
     "a changed body (M1)"),
    ("TD4 scNat cos law",
     "    (let p := scNat n; (p.1 * c1 + p.2 * s1, p.2 * c1 - p.1 * s1)) := by rw [scNat]",
     "    (let p := scNat n; (p.1 * c1 + p.2 * s1, p.2 * c1 + p.1 * s1)) := by rw [scNat]",
     "a changed equation (M3)"),
    ("TD4 scn without parity",
     "  if 0 ≤ n then scNat n.toNat else let p := scNat (-n).toNat; (-p.1, p.2)",
     "  if 0 ≤ n then scNat n.toNat else let p := scNat (-n).toNat; (p.1, p.2)",
     "a changed body (M4)"),
    ("TD4 mult without den = 1",
     "  if m.den = 1 then pure m.num else none\nexample : @mult_C",
     "  pure m.num\nexample : @mult_C",
     "a changed body (M6)"),
    ("TD4 pull inverts zero",
     "    (do let v ← pull q a₀ b₀ a; if v = 0 then none else pure v⁻¹) := by rw [pull]",
     "    (do let v ← pull q a₀ b₀ a; pure v⁻¹) := by rw [pull]",
     "a changed equation (M7)"),
    ("TD5 front without a₀ = 0",
     "  let (a₀, b₀) ← forms.head?\n  if a₀ = 0 then none\n",
     "  let (a₀, b₀) ← forms.head?\n",
     "a changed body (M11)"),
    ("TD5 bareX x",
     "example : bareX (ExprT.x : ExprT K) = true := by rw [bareX]",
     "example : bareX (ExprT.x : ExprT K) = false := by rw [bareX]",
     "a changed equation (M9)"),
    ("TD5 inTanClass? without bareX",
     "def inTanClass?_C (e : ExprT K) : Bool := (front e).isSome && !bareX e",
     "def inTanClass?_C (e : ExprT K) : Bool := (front e).isSome",
     "a changed body (M21)"),
    ("TD5 TanRefuse one constructor fewer",
     "  | .outOfClass => 0 | .undefined => 1",
     "  | .outOfClass => 0",
     "a match no longer exhaustive"),
    ("TD5 TanProblem.mk",
     "    [inst_2 : CharZero K], ℚ → K → K → LvlK K 0 → TanProblem K := rfl",
     "    [inst_2 : CharZero K], ℚ → K → LvlK K 0 → TanProblem K := rfl",
     "a changed structure"),
    ("TD5 toTan undefined as outOfClass",
     "      | none => .error .undefined\n      | some f => .ok",
     "      | none => .error .outOfClass\n      | some f => .ok",
     "a changed body (M20)"),
    ("TD5 toTan without the scale",
     "      | some f => .ok ⟨q, a₀, b₀, f * (2 / (LvlK.const ((q : K) * a₀) * (1 + tT ^ 2)))⟩\nexample : @toTan_C",
     "      | some f => .ok ⟨q, a₀, b₀, f * (2 / (1 + tT ^ 2))⟩\nexample : @toTan_C",
     "a changed body (M10)"),
    ("TD6 TanResult.refused without its reason",
     "    [inst_2 : CharZero K] [inst_3 : ConstSpan K] {e : ExprT K}, TanRefuse → TanResult e := rfl",
     "    [inst_2 : CharZero K] [inst_3 : ConstSpan K] {e : ExprT K}, TanResult e := rfl",
     "a changed constructor"),
    ("TD6 tanRun on another integrand",
     "  | .ok p => .ran p h (rischK₀ PD checkTowerS TowerK.base p.g)\nexample : @tanRun_C",
     "  | .ok p => .ran p h (rischK₀ PD checkTowerS TowerK.base 0)\nexample : @tanRun_C",
     "a changed body"),
    ("TD7 Holds integral negated",
     "      HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) T X) := by\n  rw [TanResult.Holds]",
     "      ¬ HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) T X) := by\n  rw [TanResult.Holds]",
     "a changed equation"),
    ("TD7 TanValid at another point",
     "    e.Defined ((algebraMap ℂ (Risch.Analytic.M z₀)).comp κ) T (Risch.Analytic.X z₀)\nexample : @TanValid_C",
     "    e.Defined ((algebraMap ℂ (Risch.Analytic.M z₀)).comp κ) T 0\nexample : @TanValid_C",
     "a changed body"),
    ("TD7 Meaning undefined with the scope (v2)",
     "example : TanRefuse.Meaning S e .undefined = ¬ TanValid e := by rw [TanRefuse.Meaning]",
     "example : TanRefuse.Meaning S e .undefined = (S e ∧ ¬ TanValid e) := by rw [TanRefuse.Meaning]",
     "v2's meaning (re-review L-1)"),
    ("TD7 Meaning undefined True",
     "example : TanRefuse.Meaning S e .undefined = ¬ TanValid e := by rw [TanRefuse.Meaning]",
     "example : TanRefuse.Meaning S e .undefined = True := by rw [TanRefuse.Meaning]",
     "a vacuous meaning (the re-review's control)"),
    ("TD8 Affine.mulR without α₁ ≠ 0",
     "    Affine a α₁ β₁ → α₁ ≠ 0 → Affine b 0 β₂ → Affine (.mul a b) (α₁ * β₂) (β₁ * β₂) := rfl",
     "    Affine a α₁ β₁ → Affine b 0 β₂ → Affine (.mul a b) (α₁ * β₂) (β₁ * β₂) := rfl",
     "a changed constructor"),
    ("TD8 Affine one constructor fewer",
     "      (∃ u v, a = .mul u v) ∨ (∃ u, a = .inv u) := by",
     "      (∃ u v, a = .mul u v) := by",
     "a case split no longer exhaustive"),
    ("TD8 RatTrig.sin without r ≠ 0",
     "    r ≠ 0 → Affine a ((r : K) * α) ((r : K) * β) → RatTrig α β (.sin a) := rfl",
     "    Affine a ((r : K) * α) ((r : K) * β) → RatTrig α β (.sin a) := rfl",
     "a changed constructor (review H-1's kind)"),
    ("TD8 InTanClass without α ≠ 0",
     "  e.trigArgs ≠ [] ∧ ∃ α β : K, α ≠ 0 ∧ RatTrig α β e",
     "  e.trigArgs ≠ [] ∧ ∃ α β : K, RatTrig α β e",
     "a changed body"),
    ("TD9 TanCompleteOn without refused_of_invalid",
     "    (∀ e, ¬ TanValid e → ∃ why, run e = .refused why) →\n",
     "",
     "a field dropped (the re-review's control)"),
]

# must still pass
HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem inTanClass?_iff (e', 'theorem  inTanClass?_iff (e')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr53Statements.lean"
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
    work = Path(tempfile.mkdtemp(prefix="test_adr53_statements-", dir=SCRATCH))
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
        todo.append(("perturb", name, perturb(src, old, new), why))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda c: compile_copy(work, c[1], c[2]), todo))
    for i, ((kind, name, _, why), (rc, out)) in enumerate(zip(todo, results)):
        if kind == "honest" and (rc != 0 or "error" in out):
            fails.append((i, f"{name}: expected to compile, got rc={rc}: {out[:300]}"))
        elif kind == "perturb" and rc == 0 and "error" not in out:
            fails.append((i, f"{name}: perturbed copy compiled ({why})"))
    fails = [f for _, f in sorted(fails, key=lambda x: x[0])]
    if fails:
        print("Adr53Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr53Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; {len(todo)} compiles, {jobs} at a time)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
