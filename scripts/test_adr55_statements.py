"""Negative control for Test/Adr55Statements.lean (run: python3 scripts/test_adr55_statements.py).

`Test/Adr55Statements.lean` restates ADR 0055's signed-off stage-1 statements (TB-S0a, TB-S0b, TB-S1,
TB-S2a, TB-S2, TB-S3–TB-S5, TB-S10a, TB-S10, TB-S11 as restated, the guard), each proved by the
repository theorem of the same name with `#same_type` and `#same_binders`; pins stage 2's statements
(TB-S6, TB-S7, TB-S8, TB-S8a, TB-S12a–c, TB-S12) as stated propositions; and pins every definition,
structure and inductive of `Risch/TB/{Check,Builder,Interface}.lean` (copies equal to the
repository's: `rfl`, the equation lemmas, `#same_inductive`, the field defaults). This script shows the
check has teeth (CLAUDE.md rules 9, 9b), in four parts:

1. **Perturbed copies must fail to compile**: weaker or other statements, a dropped hypothesis, a
   binder kind (only `#same_binders` catches it), TB-S11 in its pre-restatement text, and a change to
   each kind of definition pin, among them the checks the stage-1 amendments added (the exact-flag
   check, the evenness of absolute coefficients, the ledger over `K₀`, the shift witnesses), the
   flag's meanings (TB-D7), a structure's field and default, an inductive's constructor.
2. **The text checks.** The theorem copies must be the signed-off draft's text
   (`notes/decisions/0055-draft/signed/Draft.lean`; TB-S11 the restated text frozen below), and each
   stage-2 proposition `<name>_P` must be `∀ binders, conclusion` of the draft's theorem, whitespace
   aside. A stated proposition compiles whatever its text, so its perturbations (below) must be
   caught here.
3. **The refuse-everything builder** (ADR 0055 v4, re-review H-A; `0055-draft/v4/negctl/`): appended
   to the file, a `TowerBuilderFQ` whose `build` refuses every input must be rejected at `complete`,
   and nowhere else.
4. The unmodified file and a whitespace-only change must compile and pass the text checks.

Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr55_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails. At most `--jobs N` compiles at once (default 2).
"""

import argparse
import os
import re
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr55Statements.lean"
DRAFT = ROOT / "notes" / "decisions" / "0055-draft" / "signed" / "Draft.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

STAGE1 = ["liftPair_resp", "liftFn_hom", "LvlK.mapF_hom", "npowBGo_eq", "npowB_eq", "zpowB_eq",
          "repOfC_sound", "walk_specialize", "repOfC_specialize", "integrateC_sound", "integrateC_viaP",
          "buildC_checked", "logIndepFQ_sound", "ledgerFreeB_sound", "ledgerFree_values", "cS_div",
          "cS_real", "exists_algIndep_reals", "exists_realK", "x_in_class", "builder_builds_x"]
STAGE2 = ["buildFQ_refused_meaning", "absorbed_nonvacuous", "buildFQ_complete", "sfIn_towerSF",
          "loopStep_fresh", "charged_le", "reached_charged_kinds", "fuelOf_sufficient"]
# TB-S11 as restated (the lead, 2026-11-26: `Lg (b²)` for every log entry), frozen
RESTATED = {"ledgerFree_values": """theorem ledgerFree_values (ιh : K₀ →+* K) (σ : List K) (Lg : List (LedgerE K))
    (hF : LedgerFree σ Lg) {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (κ : K₀ →+* C) (S : ExpLog L) (hLD : LedgerDefined ιh Lg κ S) :
    (∀ bs₀ : List K₀, bs₀.map ιh = logBs Lg → ∀ r : Fin bs₀.length → ℚ,
      ∑ i, (r i : L) * S.Lg (algebraMap C L (κ (bs₀.get i)) ^ 2) = 0 → r = 0) ∧
    (∀ as₀ : List K₀, as₀.map ιh = expAs Lg → ∀ r : Fin as₀.length → ℚ,
      ∑ i, (r i : C) * κ (as₀.get i) = 0 → r = 0)"""}

# (name, old, new, why it must fail): compiled, must not compile
PERTURB = [
    ("TB-S1 repOfC_sound without hd (the descent's soundness is not TB-S1's)",
     "    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)\n",
     "    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o)\n",
     "a hypothesis dropped"),
    ("TB-S1 repOfC_sound with C L explicit",
     "    (hW : c.hasW = false) {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :\n"
     "    IsRegularTowerK o.T",
     "    (hW : c.hasW = false) (C L : Type u) [Field C] [Field L] [Differential L] [Algebra C L] :\n"
     "    IsRegularTowerK o.T",
     "a binder kind (only #same_binders catches it)"),
    ("TB-S5 buildC_checked concluding a descent",
     "    (h : buildC cf e₀ = .ok c) : ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o := by",
     "    (h : buildC cf e₀ = .ok c) : ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o ∧\n"
     "      o.descent.isSome := by",
     "another statement (false: gen certificates)"),
    ("TB-S11 ledgerFree_values in its pre-restatement text (Lg b)",
     "      ∑ i, (r i : L) * S.Lg (algebraMap C L (κ (bs₀.get i)) ^ 2) = 0 → r = 0) ∧",
     "      ∑ i, (r i : L) * S.Lg (algebraMap C L (κ (bs₀.get i))) = 0 → r = 0) ∧",
     "the signed-off text the restatement replaced (Lg b undefined for an absolute entry)"),
    ("TB-S10 ledgerFreeB_sound for any ledger",
     "    (h : ledgerFreeB (cfFQ rep k J) Lg = true) : LedgerFree (symsFQ k J) Lg := by",
     "    : LedgerFree (symsFQ k J) Lg := by",
     "a hypothesis dropped (false: the ledger [logK 0 1 2, logK 1 1 4])"),
    ("TB-D4 repOfC without the exact-flag check",
     '  if !exactOK c.ledger c.visit then throw "an exact log entry has no odd lone use"\n', "",
     "another definition (the flag decision's check)"),
    ("TB-D4 repOfC without the ledger over K₀",
     '      if c.ledger ≠ d.ledger₀.map (LedgerE.map ι) then throw "descent: the ledger is not over K₀"\n', "",
     "another definition (decision 1's check)"),
    ("TB-D4 repOfC without the shift witnesses",
     "      if !(shiftsOK ι J σ (c.visit.filterMap fun pa => match pa.2 with | .genL h => some h | _ => none)\n"
     '          d.shifts₀) then throw "descent: a shift is not over K₀"\n', "",
     "another definition (the shift check)"),
    ("TB-D4 exactOK accepting every exact entry",
     "    | some (.logK _ _ _ false) => oddLone L vs i\n", "    | some (.logK _ _ _ false) => true\n",
     "another definition (the probe exp x with [logK 0 1 σ₀] would pass)"),
    ("TB-D4 oddLone with any nonzero coefficient",
     "    let odd (m : List ℤ) : Bool := m.getD i 0 % 2 != 0 &&",
     "    let odd (m : List ℤ) : Bool := m.getD i 0 != 0 &&",
     "another definition (an even use fixes only b²)"),
    ("TB-D4 absOK accepting odd coefficients",
     "  | .logK _ _ _ true => z % 2 == 0\n", "  | .logK _ _ _ true => true\n",
     "another definition (an absolute entry used oddly)"),
    ("TB-D4 shiftsOK without the length check",
     "  hs.length == ws.length && (hs.zip ws).all fun hw => match hw.2.2 with",
     "  (hs.zip ws).all fun hw => match hw.2.2 with",
     "another definition (unwitnessed shifts beyond the witnesses)"),
    ("TB-D2 ledgerOK without c ≠ 0",
     "      | .logK j c b _ => j == i && c != 0 && b != 0", "      | .logK j c b _ => j == i && b != 0",
     "another definition (a zero coefficient)"),
    ("TB-D2 LedgerE without the flag",
     "  | logK (i : ℕ) (c b : K) (ab : Bool)\n", "  | logK (i : ℕ) (c b : K)\n",
     "another inductive (a constructor's type)"),
    ("TB-D3 AnnC's genE without its ledger vector",
     "  | genE (d : ℕ) (c : List ℤ) (q : K) (m : List ℤ)\n", "  | genE (d : ℕ) (c : List ℤ) (q : K)\n",
     "another inductive (a constructor's type)"),
    ("TB-D3 DescentC without the shift witnesses",
     "  ledger₀ : List (LedgerE K₀)\n  /-- (amendment, the lead 2026-11-26) For each `genL` visit in order, its shift's witness: `(h₀,\n"
     "  none)` for `ι h₀`, `(h₀, some i)` for `ι h₀ · σᵢ`. -/\n  shifts₀ : List (K₀ × Option ℕ)\n",
     "  ledger₀ : List (LedgerE K₀)\n",
     "another structure (a field dropped)"),
    ("TB-D7 LedgerDefined reading an absolute entry as b ∈ P",
     "(if ab then algebraMap C L (κ b₀) ^ 2 ∈ S.P else algebraMap C L (κ b₀) ∈ S.P)",
     "(algebraMap C L (κ b₀) ∈ S.P)",
     "another definition (the pre-flag meaning)"),
    ("TB-D7 LedgerValues reading an absolute entry as c·s = Lg(b²)",
     "        if ab then 2 * algebraMap C L (κ c₀) * algebraMap C L (s.getD i 0) =",
     "        if ab then algebraMap C L (κ c₀) * algebraMap C L (s.getD i 0) =",
     "another definition (a factor 2 lost)"),
    ("TB-D7 CertInA without the division clause (review H1)",
     " ∧\n    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)", "",
     "another definition"),
    ("TB-D5 setFlags marking every entry exact",
     "    | .logK j c b _ => .logK j c b (!(oddLone L vs ei.2))", "    | .logK j c b _ => .logK j c b false",
     "another definition (the builder's flag)"),
    ("TB-D5 BRun's passes default 0",
     "  passes : ℕ := 1\n", "  passes : ℕ := 0\n", "another field default"),
    ("TB-D5 ConstOps' logIndep default accepting everything",
     "  logIndep : List K → K → Bool := fun _ _ => false\n", "  logIndep : List K → K → Bool := fun _ _ => true\n",
     "another field default (freedom certified by default)"),
    ("TB-D5 ledgerFreeB without the log half",
     "  (List.range bs.length).all (fun i => cf.ops.logIndep (bs.take i) (bs.getD i 0)) &&\n", "",
     "another definition"),
    ("TB-D8 expVecs without the coprimality check",
     "  let cop := ps.all (· > 1) && decide (ps.Pairwise Nat.Coprime)\n", "  let cop := true\n",
     "another definition (decision 2's check)"),
    ("TB-D8 cfFQ with the symbols reversed",
     "  ⟨FQL.liftFn J, J, symsFQ k J, FQOps.opsFQ rep k J⟩", "  ⟨FQL.liftFn J, J, (symsFQ k J).reverse, FQOps.opsFQ rep k J⟩",
     "another definition"),
    ("TB-D8 RefuseC.Meaning: internal meaning anything",
     "  | .internal _ => False\n", "  | .internal _ => True\n", "another definition (TB-S6's internal clause)"),
    ("TB-D8 TowerBuilderFQ with an escape in complete",
     "    sfIn e₀ = true → ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "    sfIn e₀ = true → (∃ c, build rep e₀ = .ok c) ∨ True\n  refused_meaning",
     "another structure (re-review H-A's escape)"),
]

# (name, old, new): stated propositions and copies, must be rejected by the text check
TEXT_PERTURB = [
    ("TB-S7 absorbed_nonvacuous_P without LedgerDefined",
     "    LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ (cS r) ∧\n      ∃ s, LedgerValues",
     "    ∃ s, LedgerValues"),
    ("TB-S8 buildFQ_complete_P without hsf",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true),\n    ∃ c, buildFQ rep k e₀ = .ok c",
     "(X (r : ℂ)) e₀),\n    ∃ c, buildFQ rep k e₀ = .ok c"),
    ("TB-S12a loopStep_fresh_P without Nodup",
     "rn'.charged = rn.charged ++ new ∧ rn'.charged.Nodup", "rn'.charged = rn.charged ++ new"),
    ("TB-S6 buildFQ_refused_meaning_P removed", "def buildFQ_refused_meaning_P : Prop :=",
     "def buildFQ_refused_meaning_Q : Prop :="),
    ("TB-S1 repOfC_sound copy (also a compile failure) without X′ = 1",
     "∀ (S : ExpLog L) (X : L), X′ = 1 →\n      ∀ κ : K₀ →+* C, (∀ c₀, κ' (ι c₀) = κ c₀) → CertInA",
     "∀ (S : ExpLog L) (X : L),\n      ∀ κ : K₀ →+* C, (∀ c₀, κ' (ι c₀) = κ c₀) → CertInA"),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem repOfC_sound (ι', 'theorem  repOfC_sound (ι')]

TRIVIAL = '''
/-! # Negative control (ADR 0055 v4, re-review H-A): a builder that refuses every input is not a
`TowerBuilderFQ`. This file must FAIL to elaborate, at `complete`, and nowhere else. -/

namespace Risch.TB.NegCtl
open Risch.TB

def trivialTB (k : ℕ) : TowerBuilderFQ k where
  build := fun _ _ => .error (.outOfScope "fuel")
  checked := fun _ _ _ h => by cases h
  complete := fun _ _ _ _ _ _ _ _ => ⟨⟨[], [], none⟩, rfl⟩
  refused_meaning := fun _ _ _ h => by cases h; trivial
  ledger_free := fun _ _ _ h => by cases h

end Risch.TB.NegCtl
'''


def norm(t):
    return " ".join(t.split())


def decl_text(src, kind, name):
    """`kind name …` up to its proof (the first `:=` at bracket depth 0, or an equation arm)."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"[\s(:{\[]", src, re.M)
    if not m:
        return None
    depth = 0
    for i in range(m.start(), len(src)):
        ch = src[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0 and src[i + 1:i + 2] == "=":
            return src[m.start():i].rstrip()
        elif ch == "\n" and depth == 0 and src[i + 1:].lstrip(" ").startswith("| "):
            return src[m.start():i].rstrip()
    return None


def as_prop(thm):
    """`theorem name BINDERS : CONCL` → `∀ BINDERS, CONCL` (normalized)."""
    head = re.match(r"theorem\s+\S+", thm)
    rest = thm[head.end():]
    depth = 0
    for i, ch in enumerate(rest):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0 and rest[i + 1:i + 2] != "=":
            b, c = rest[:i].strip(), rest[i + 1:].strip()
            return norm(f"∀ {b}, {c}" if b else c)
    return None


def text_check(src, draft):
    """The theorem copies are the draft's text (TB-S11: the restated text); each stage-2 proposition
    is the draft's theorem as `∀ binders, conclusion`. Returns the list of failures."""
    fails = []
    for n in STAGE1:
        want = RESTATED.get(n) or decl_text(draft, "theorem", n)
        got = decl_text(src, "theorem", n)
        if want is None or got is None or norm(want) != norm(got):
            fails.append(f"text: theorem {n} is not the signed-off text")
    for n in STAGE2:
        want = decl_text(draft, "theorem", n)
        m = re.search(r"^def " + re.escape(n) + r"_P : Prop :=\n(.*?)(?=\n\n|\nopen |\n--)", src, re.M | re.S)
        if want is None or m is None or as_prop(want) != norm(m.group(1)):
            fails.append(f"text: stage-2 proposition {n}_P is not the signed-off statement")
    return fails


def compile_copy(work, name, text):
    d = work / re.sub(r"[^A-Za-z0-9_-]+", "_", name)
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr55Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr, f


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=2, help="compiles at once (default 2)")
    jobs = ap.parse_args().jobs
    if jobs < 1:
        ap.error("--jobs must be at least 1")
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr55_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    draft = DRAFT.read_text(encoding="utf-8")
    fails, todo = [], []
    for name, old, new in HONEST:
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        text = src if old is None else src.replace(old, new)
        tf = text_check(text, draft)
        if tf:
            fails.append(f"{name}: text check failed: {tf}")
        todo.append(("honest", name, text, None))
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        todo.append(("perturb", name, src.replace(old, new), why))
    for name, old, new in TEXT_PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        if not text_check(src.replace(old, new), draft):
            fails.append(f"{name}: perturbed text passed the text check")
    todo.append(("trivial", "refuse-everything builder", src + TRIVIAL, None))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda c: compile_copy(work, c[1], c[2]), todo))
    for (kind, name, text, why), (rc, out, f) in zip(todo, results):
        errs = [ln for ln in out.splitlines() if ": error" in ln]
        if kind == "honest" and (rc != 0 or errs):
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
        elif kind == "perturb" and rc == 0 and not errs:
            fails.append(f"{name}: perturbed copy compiled ({why})")
        elif kind == "trivial":
            line = text.split("\n").index("  complete := fun _ _ _ _ _ _ _ _ => ⟨⟨[], [], none⟩, rfl⟩") + 1
            if rc == 0 or len(errs) != 1 or not errs[0].startswith(f"{f}:{line}:"):
                fails.append(f"{name}: expected one error, at complete (line {line}); got rc={rc}, "
                             f"errors: {errs[:3]}")
    if fails:
        print("Adr55Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr55Statements negative control passed ({len(HONEST)} positive controls; "
          f"{len(PERTURB)} perturbed copies rejected by Lean; {len(TEXT_PERTURB)} perturbed texts rejected "
          f"by the text check; the refuse-everything builder rejected at complete only; "
          f"{len(todo)} compiles, {jobs} at a time)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
