"""ADR 0018 (signed off 2026-11-11; Appendix C's `gen_ck.py`, only paths and the output header's
imports and title changed): generate the checker and builder over K (Risch/BuildK/Check.lean) from
ADR 0008's signed-off definitions (Risch/Build/Check.lean lines of D3–D6, Risch/Build/Builder.lean) by the ADR's
substitution table, then the listed text changes. Prints every substitution count (the gate's
evidence: no other change)."""
import re, sys
from pathlib import Path
WT = Path(__file__).resolve().parent.parent
chk = (WT/"Risch/Build/Check.lean").read_text()
a = chk.index("inductive Ann where"); b = chk.index("/-! ## The walk: what a successful visit does")
bld = (WT/"Risch/Build/Builder.lean").read_text()
c = bld.index("/-! ## D7: the builder"); d = bld.index("end Risch.Build")
src = chk[a:b] + "\n" + bld[c:d]
# 1. the substitution table (types and names; Part R′)
TABLE = [
 (r"\bExpr\.(eval|exp|log|x|cst|add|mul|neg|inv|zpow|subterms|children|Defined)\b", r"ExprK.\1"), (r"\bExpr\b", "(ExprK K)"),
 (r"\brepOf\b", "repOfK"), (r"\bcheckReport\b", "checkReportK"), (r"\bbuild\b", "buildK"),
 (r"\bvisitOrder\b", "visitOrderK"), (r"\bdecide\b", "decideK"),
 (r"\bTower\.isLog\b", "TowerK.isLog"), (r"\bTower\b", "TowerK K"), (r"\bStep\b", "StepK K"),
 (r"\bLvl\.(x|up|t|gens)\b", r"LvlK.\1"), (r"\bLvl\b", "LvlK K"),
 (r"\bcombQ\b", "combQK"), (r"\bradProd\b", "radProdK"), (r"\bspanQ\b", "spanQK"),
 (r"\bcheckTower\b", "checkTowerK"), (r"\bratOf\b", "constOfK"),
 (r"\bReport\b", "ReportK"), (r"\bReportOut\b", "ReportOutK"), (r"\bReportCert\b", "ReportCertK"),
 (r"\bRepOut\b", "RepOutK"), (r"\bRepCert\b", "RepCertK"), (r"\bIsRep\b", "IsRepK"),
]
counts = []
for pat, rep in TABLE:
    src, n = re.subn(pat, rep, src); counts.append((pat, n))
# 2. the text changes (each listed in the ADR; counted)
CHANGES = [
 # constants: the leaf and its value
 ("| .rat q, .plain => pure (s.set p (q : LvlK K s.n))", "| .cst c, .plain => pure (s.set p (LvlK.cst s.n c))"),
 ("  | .rat q => some (q : LvlK K m)", "  | .cst c => some (LvlK.cst m c)"),
 # report constants in K
 ("  | logConst (N : ℕ) (k : List ℤ) (κ : ℚ)", "  | logConst (N : ℕ) (k : List ℤ) (κ : K)"),
 ("  | expConst (N : ℕ) (k : List ℤ) (q : ℚ)", "  | expConst (N : ℕ) (k : List ℤ) (q : K)"),
 ("  deriving DecidableEq, Repr\n\n/-- **D5.** A report certificate", "\n/-- **D5.** A report certificate"),
 ("if v ^ N ≠ (κ : LvlK K s.n) * radProdK", "if v ^ N ≠ LvlK.cst s.n κ * radProdK"),
 ("pure (out (if κ = -1 then .undefined else .logConst))", "pure (out (if isRootOfUnityB (rouBound K) κ then .undefined else .logConst))"),
 ("if (N : LvlK K s.n) * v ≠ (q : LvlK K s.n) + combZ", "if (N : LvlK K s.n) * v ≠ LvlK.cst s.n q + combZ"),
 # the meaning: constants through σ
 ("∃ c ∈ S.A, c′ = 0 ∧ S.E c = κ ∧", "∃ c ∈ S.A, c′ = 0 ∧ S.E c = σ κ ∧"),
 ("(q : L) ∈ S.A ∧ (S.E (b.eval S X)) ^ N = S.E q * φ", "σ q ∈ S.A ∧ (S.E (b.eval S X)) ^ N = S.E (σ q) * φ"),
 # Repr derivations need Repr K: dropped
 ("  deriving Repr\n", "\n"),
 ("def IsRepK (sub : List (ExprK K)) {n : ℕ} (T : TowerK K n) (vals : List (ℕ × LvlK K n)) (S : ExpLog L)\n    (X : L) (φ : LvlK K n →+* L) : Prop :=\n  (∀ a, φ (T.D a) = (φ a)′) ∧ φ (LvlK.x n) = X ∧",
  "def IsRepK (σ : K →+* L) (sub : List (ExprK K)) {n : ℕ} (T : TowerK K n)\n    (vals : List (ℕ × LvlK K n)) (S : ExpLog L) (X : L) (φ : LvlK K n →+* L) : Prop :=\n  (∀ a, φ (T.D a) = (φ a)′) ∧ φ (LvlK.x n) = X ∧ (∀ c, φ (LvlK.cst n c) = σ c) ∧"),
 ("def ReportOutK.Holds (e : (ExprK K)) (o : ReportOutK) (r : ReportK) (S : ExpLog L) (X : L) : Prop :=\n  ∃ φ : LvlK K o.n →+* L, IsRepK e.subterms o.T o.vals S X φ ∧",
  "def ReportOutK.Holds (σ : K →+* L) (e : (ExprK K)) (o : ReportOutK) (r : ReportK) (S : ExpLog L)\n    (X : L) : Prop :=\n  ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧"),
]

for old, new in CHANGES:
    k = src.count(old)
    if k == 0: print("CHANGE NOT FOUND:", old[:70]); sys.exit(1)
    src = src.replace(old, new); counts.append(("CHANGE " + old[:50], k))
# eval takes σ (v2, review L-5: counted, and the v1 no-op `.replace` with identical strings removed)
src, n = re.subn(r"\.eval S X", ".eval σ S X", src); counts.append((r"SUB \.eval S X -> .eval σ S X", n))

# docstrings only (v2, review L-5): constants are read in `K`, and the κ rule is the root-of-unity rule
DOCS = [
 ("`uᴺ = κ·∏ρⱼ^{kⱼ}`, `κ ∈ ℚ`, `κ ≠ 1` (a new constant `log κ`); kind\n  **`undefined`** when `κ = −1` (v3): then `−1 ∈ P` would follow, and no structure has that;",
  "`uᴺ = κ·∏ρⱼ^{kⱼ}`, `κ ∈ K`, `κ ≠ 1` (a new constant `log κ`); kind\n  **`undefined`** when `κ` is a root of unity (ADR 0018, E3): then `κ ∈ P` with `κᵐ = 1` would\n  follow, and no structure has that;"),
 ("`N·a = q + Σ kⱼθⱼ`, `q ∈ ℚ`, `q ≠ 0`", "`N·a = q + Σ kⱼθⱼ`, `q ∈ K`, `q ≠ 0`"),
 ("(`vᵇ = κ·hᵃ`, `κ ∈ ℚ`, `1 ≤ |a| ≤ 4`,", "(`vᵇ = κ·hᵃ`, `κ ∈ K`, `1 ≤ |a| ≤ 4`,"),
 ("related by `vᵇ = κ·uᵃ` (`κ ∈ ℚ`,", "related by `vᵇ = κ·uᵃ` (`κ ∈ K`,"),
]
for old, new in DOCS:
    k = src.count(old)
    if k == 0: print("DOC NOT FOUND:", old[:70]); sys.exit(1)
    src = src.replace(old, new); counts.append(("DOC " + old[:50], k))

# 3. K-dependent structures take K explicitly (Part R′: a type parameter, as `TowerK K`)
PARAM = "(K : Type) [Field K] [DecidableEq K] [CharZero K]"
for name in ["St", "RepOutK", "ReportK", "ReportCertK", "ReportOutK", "BuildOut"]:
    src, n1 = re.subn(rf"^(structure|inductive) {name} where", rf"\1 {name} {PARAM} where", src, flags=re.M)
    src, n2 = re.subn(rf"(?<![.\w]){name}(?![.\w])(?! {re.escape(PARAM)})", f"({name} K)", src)
    # undo inside declarations and namespace lines
    src = src.replace(f"structure ({name} K) {PARAM}", f"structure {name} {PARAM}")
    src = src.replace(f"inductive ({name} K) {PARAM}", f"inductive {name} {PARAM}")
    src = src.replace(f"namespace ({name} K)", f"namespace {name}").replace(f"end ({name} K)", f"end {name}")
    counts.append((f"PARAM {name}", n1 + n2))
# drop the renamed ratOf body (replaced by the header's constOfK)
i = src.index("/-- A rational constant of `LvlK K n`, if it is one")
j = src.index("/-- Lift an element `k` levels up. -/")
src = src[:i] + src[j:]; counts.append(("DROP ratOf body", 1))

for p, n in counts: print(f"{n:4d}  {p}".replace("\n", "⏎"))
hdr = '''import Risch.BuildK.Expr
import Risch.Build.Builder

/-! # ADR 0018, CK: ADR 0008's checker and builder (D3–D7) over `K` (signed off 2026-11-11),
generated by `scripts/gen_buildk.py` from the signed-off text (substitution table and listed
changes). Do not edit by hand: re-run the script, and compare its printed counts with ADR 0018's
"Commands run" (stop trigger T2). -/

universe u

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- **CK0 (new).** A constant of `K` inside level `n`, if `v` is one. Replaces `ratOf`; called by
the builder only (`decideK`, `powRatio`): the checker re-decides every `κ` and `q` it reads. The
re-checks `LvlK.cst n c = v` are redundant on reduced fractions (the ADR, M-2: mutants Q9, Q13 are
equivalent) and are kept as defensive code; nothing relies on them. -/
def constOfK : {n : ℕ} → LvlK K n → Option K
  | 0, v =>
    let f : Frac K := v
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then
      let c := f.1.num.coeff 0 / f.1.den.coeff 0
      if LvlK.cst 0 c = v then some c else none
    else none
  | n + 1, v =>
    let f : Frac (LvlK K n) := v
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then
      match constOfK (n := n) (f.1.num.coeff 0 / f.1.den.coeff 0) with
      | some c => if LvlK.cst (n + 1) c = v then some c else none
      | none => none
    else none

/-- **CK0 (new).** The root-of-unity search bound: `2·dim² + 2` (every root of unity in a
number field of degree `d` has order `m` with `φ(m) ≤ d`, so `m ≤ 2d²`). -/
def rouBound (K : Type) [Field K] [ConstCoords K] : ℕ := 2 * ConstCoords.dim K ^ 2 + 2

'''
out = WT/"Risch/BuildK/Check.lean"
out.parent.mkdir(exist_ok=True)
out.write_text(hdr + src + "\nend Risch.M2I\n")
print("wrote", out, len(src.splitlines()), "lines")
