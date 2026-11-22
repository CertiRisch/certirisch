"""Proofs-on mutation for Prop-valued definitions (ADR 0034 v2, review M5). Scratch; a proposed mode
for scripts/mutate_common.py (a trust-base script: needs the lead's sign-off before it changes).
Proofs are KEPT; a mutant is caught if the draft + tests fail to compile (proof breakage or #guard).
Each mutant in a fresh temporary file; the pattern must occur exactly once."""
import re, subprocess, sys, tempfile, os
from pathlib import Path
HERE = Path(__file__).parent
ROOT = Path(os.path.expanduser("~/scratch/wt-adr34"))
draft = (HERE / "Draft.lean").read_text(); tests = (HERE / "Tests.lean").read_text()
M = [
 ("P1 Checked := True", "def Checked (σ : Strategy P) : Prop := ∀ q a, σ q = some a → P.chk q a = true", "def Checked (σ : Strategy P) : Prop := True"),
 ("P2 AdmissibleOn := True", "def AdmissibleOn (σ : Strategy P) (qs : List P.Q) : Prop := ∀ q ∈ qs, σ q = none → P.Pess q", "def AdmissibleOn (σ : Strategy P) (qs : List P.Q) : Prop := True"),
 ("P3 SoundProg: negatives without admissibility", "  (∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → sp.Ok (p.eval σ))\n\n/-! ### The driver", "  (∀ σ : Strategy P, Checked σ → sp.Ok (p.eval σ))\n\n/-! ### The driver"),
 ("P4 Canonical := True", "def Canonical (P : Problems) : Prop := ∀ q (a b : P.A q), P.chk q a = true → P.chk q b = true → a = b", "def Canonical (P : Problems) : Prop := True"),
 ("P5 ImplSound without AdmissibleOn", "def ImplSound (impl : Impl P₀ P₁) : Prop :=\n  ∀ q (σ : Strategy P₀), Checked σ → AdmissibleOn σ ((impl q).path σ) →", "def ImplSound (impl : Impl P₀ P₁) : Prop :=\n  ∀ q (σ : Strategy P₀), Checked σ →"),
 ("P6 Refines without AdmissibleOn", "  ∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → p.eval σ = run σ", "  ∀ σ : Strategy P, Checked σ → p.eval σ = run σ"),
 ("P7 resSpec: neg := True", "    | .neg => NotElem\n\n/-- **D8d.**", "    | .neg => True\n\n/-- **D8d.**"),
 ("P8 resSpec: invalid := True", "    | .invalid w => Invalid w\n    | .neg => NotElem", "    | .invalid _ => True\n    | .neg => NotElem"),
 ("P9 Answer.Holds: unknown := True", "  | .unknown qs => (∀ q ∈ qs, Pess q) → NotElem", "  | .unknown _ => True"),
 ("P10 Answer.Holds: unknown without Pess", "  | .unknown qs => (∀ q ∈ qs, Pess q) → NotElem", "  | .unknown _ => NotElem"),
 ("P11 Answer.Holds: invalidTower := True", "  | .invalidTower w => Invalid w\n  | .unknown", "  | .invalidTower _ => True\n  | .unknown"),
 ("P12 PessFaithful := True", "def PessFaithful (P : Problems) (Holds : P.Q → Prop) : Prop := ∀ q, P.Pess q ↔ ¬ Holds q", "def PessFaithful (P : Problems) (Holds : P.Q → Prop) : Prop := True"),
 ("P13 Correct := True", "def Correct (σ : Strategy P) : Prop := ∀ q a, σ q = some a → P.Ok q a", "def Correct (σ : Strategy P) : Prop := True"),
 ("P14 DecisiveOn := True", "def DecisiveOn (σ : Strategy P) (p : Prog P R) : Prop := ∀ q ∈ p.path σ, σ q ≠ none", "def DecisiveOn (σ : Strategy P) (p : Prog P R) : Prop := True"),
 ("P15 CompleteProg without Correct", "  ∀ σ : Strategy P, Correct σ → DecisiveOn σ p → (Goal ↔ ∃ c, p.eval σ = .pos c)", "  ∀ σ : Strategy P, DecisiveOn σ p → (Goal ↔ ∃ c, p.eval σ = .pos c)"),
 ("P16 CompleteProg: one direction only", "  ∀ σ : Strategy P, Correct σ → DecisiveOn σ p → (Goal ↔ ∃ c, p.eval σ = .pos c)", "  ∀ σ : Strategy P, Correct σ → DecisiveOn σ p → (Goal → ∃ c, p.eval σ = .pos c)"),
 ("P17 OkComplete := True", "def OkComplete (P : Problems) : Prop := ∀ q, ∃ a, P.Ok q a", "def OkComplete (P : Problems) : Prop := True"),
 ("P18 ImplExact without Correct", "  ∀ q (σ : Strategy P₀), Correct σ → AdmissibleOn σ ((impl q).path σ) →\n    recheck q ((impl q).eval σ) = none → P₁.Pess q", "  ∀ q (σ : Strategy P₀), AdmissibleOn σ ((impl q).path σ) →\n    recheck q ((impl q).eval σ) = none → P₁.Pess q"),
 ("P19 CompleteProgE without AdmissibleOn", "  ∀ σ : Strategy P, Correct σ → AdmissibleOn σ (p.path σ) → (Goal ↔ ∃ c, p.eval σ = .pos c)", "  ∀ σ : Strategy P, Correct σ → (Goal ↔ ∃ c, p.eval σ = .pos c)"),
 ("P20 Real: constants dropped (D11, deferred)", "  constants : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L)\n  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤\n\nstructure DiffHom", "  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤\n\nstructure DiffHom"),
 ("P21 MonoStep.Regular := True (D11, deferred)", "  ∀ a : s.up.E, s.up.D a = 0 → ∃ b : k.E, k.D b = 0 ∧ a = s.emb b", "  True"),
 ("P22 DiffHom: deriv dropped (D11, deferred)", "  toAlgHom : L →ₐ[C] L'\n  deriv : ∀ a, toAlgHom (a′) = (toAlgHom a)′\n", "  toAlgHom : L →ₐ[C] L'\n"),
]
ERR = re.compile(r"\S+\.lean:\d+:\d+: error")
rows=[]; bad=0
base_ok=None
def compile_src(src):
    d = tempfile.mkdtemp(dir=os.path.expanduser("~/scratch/adr34/tmp"))
    f = Path(d) / "M.lean"; f.write_text(src)
    p = subprocess.run(["lake","env","lean",str(f)], cwd=ROOT, capture_output=True, text=True, timeout=1800)
    out = p.stdout + p.stderr
    blocks = re.split(r"\n(?=\S+\.lean:\d+:\d+: )", out)
    errs=[b for b in blocks if ERR.match(b)]
    return len(errs), sum("did not evaluate to `true`" in b for b in errs)
e,g = compile_src(draft + "\n" + tests)
print(f"BASE (proofs kept): {e} errors"); 
if e: sys.exit(2)
for name, old, new in M:
    c = draft.count(old)
    if c != 1:
        print(f"{name}: pattern occurs {c} times -> HARNESS ERROR"); bad=2; continue
    e,g = compile_src(draft.replace(old,new) + "\n" + tests)
    print(f"{name}: {e} errors ({g} #guard) -> {'caught' if e else 'SURVIVES'}")
sys.exit(bad)
