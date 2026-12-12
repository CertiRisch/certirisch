"""Generate Test/Adr59Statements.lean (ADR 0059 stage 59-T: the root finder's signed statements and definitions).
Theorem copies: the signed draft's text (notes/decisions/0059-draft/v2/Draft.lean), proved by the repository
theorem of the same name, pinned by type_of% rfl and #same_binders. Definition copies: the repository's text
renamed `<name>_C` (bodies referring to the repository's names, so each copy pins one body), pinned by rfl
(`pin_def` for the recursive `searchFrom`); structures by #same_inductive. On the pattern of
scripts/gen_s2b_statements.py (retired 2026-12-11, ADR 0064 §8); the machinery is copied from Test/Adr55Statements.lean."""
import re, sys
from pathlib import Path
W = str(Path(__file__).resolve().parent.parent)  # the repository root
DRAFT = W + "/notes/decisions/0059-draft/v2/Draft.lean"
draft = open(DRAFT).read()
src = {f: open(f"{W}/Risch/Roots/{f}.lean").read() for f in
       ["Interface", "OfFactor", "Producer", "FQ/Code", "FQ/Roots", "FQ/Complete"]}
a55 = open(W + "/Test/Adr55Statements.lean").read()


def block(text, kw, name):
    """the declaration `kw name ...` up to the first blank line"""
    m = re.search(r"^(?:noncomputable )?" + kw + r" " + re.escape(name) + r"\b.*?(?=\n\s*\n|\Z)", text,
                  re.M | re.S)
    if not m:
        sys.exit(f"not found: {kw} {name}")
    return m.group(0)


def stmt(text, name):
    b = block(text, "theorem", name)
    depth = 0
    for i in range(len(b) - 1):
        ch = b[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == ":" and b[i + 1] == "=" and depth == 0:
            return b[:i].rstrip()
    sys.exit(f"no := in {name}")


a = a55.index('open Lean Elab Command in\n/-- Fail unless two constants have the same leading binders')
b = a55.index('set_option autoImplicit false')
machinery = a55[a:b]

VK = "variable {K : Type} [Field K] [DecidableEq K]"
VQ = "variable {k : ℕ}"
VP = ("variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]\n"
      "variable {K : Type} [Field K] [DecidableEq K] [CharZero K]")
VP0 = ("variable {K₀ : Type} [Field K₀] [DecidableEq K₀]\n"
       "variable {K : Type} [Field K] [DecidableEq K]")
# (draft name, repository name, section variables)
THMS = [
    ("rootFinderQ_complete", "Risch.Roots.rootFinderQ_complete", ""),                       # R-S1
    ("_root_.Risch.AlgC.FactorSystem.linRoots_sound", "Risch.AlgC.FactorSystem.linRoots_sound", VK),  # R-S2
    ("_root_.Risch.AlgC.FactorSystem.toRootFinder_complete",
     "Risch.AlgC.FactorSystem.toRootFinder_complete", VK),                                # R-S3
    ("exists_lucky", "Risch.Roots.exists_lucky", VQ),                                      # R-S5
    ("rootsFQ_sound", "Risch.Roots.rootsFQ_sound", VQ),                                    # R-S6
    ("exists_repLawful", "Risch.Roots.exists_repLawful", ""),                              # R-S7
    ("lcRoot_poly", "Risch.Roots.lcRoot_poly", VQ),                                        # R-S8
    ("newton_spec", "Risch.Roots.newton_spec", VQ),                                        # R-S9
    ("hensel_unique", "Risch.Roots.hensel_unique", VQ),                                    # R-S10
    ("tr_shift_eq", "Risch.Roots.tr_shift_eq", VQ),                                        # R-S11
    ("ofMQ_toMQ", "Risch.Roots.ofMQ_toMQ", VQ),                                            # R-S12
    ("mem_liftAt", "Risch.Roots.mem_liftAt", VQ),                                          # R-S13′
    ("mem_rootsSq", "Risch.Roots.mem_rootsSq", VQ),                                        # R-S13
    ("rootFinderFQ_complete", "Risch.Roots.rootFinderFQ_complete", VQ),                    # R-S14
    ("fastPoint_isSome", "Risch.Roots.fastPoint_isSome", VQ),                              # R-S19
    ("RootFinder.perm_of_complete", "Risch.Roots.RootFinder.perm_of_complete", ""),        # R-S17
    ("rootsFQ_perm", "Risch.Roots.rootsFQ_perm", VQ),                                      # R-S17b
    ("RootFinder.empty_not_complete", "Risch.Roots.RootFinder.empty_not_complete", ""),    # R-S20
    ("dynR_empty", "Risch.Roots.dynR_empty", ""),                                          # R-S15
    ("DynLike.toR", "Risch.Roots.DynLike.toR", VP0),                                       # R-S16a
    ("divR_linK_perm", "Risch.Roots.divR_linK_perm", ""),                                  # R-S18
    # R-S16b and R-S16: the repository drops the draft's unused `CharZero` binders of R-S16b
    # (a more general statement; recorded in ADR 0059 §14), so its copy is checked in VP0
    ("dynLikeR_dynR", "Risch.Roots.dynLikeR_dynR", VP0),                                   # R-S16b
    ("logStageK_ok_genR", "Risch.Roots.logStageK_ok_genR", VP),                            # R-S16
]
PROOF = {
    "logStageK_ok_genR": "Risch.Roots.logStageK_ok_genR h hrat hreadM φ hD hC hιc η₀ hnc f",
    "hensel_unique": "Risch.Roots.hensel_unique N M P Q hPQ hs hP hQ",
    "newton_spec": "Risch.Roots.newton_spec N Su ρ₀ h0 h1",
    "tr_shift_eq": "Risch.Roots.tr_shift_eq N a p hp",
    "lcRoot_poly": "Risch.Roots.lcRoot_poly ps S hps hS ρ hρ",
    "mem_liftAt": "Risch.Roots.mem_liftAt S ps hps hS a ha ρ hρ",
    "fastPoint_isSome": "Risch.Roots.fastPoint_isSome g ps hps hg hsq",
    "exists_lucky": "Risch.Roots.exists_lucky S ps h",
}
# (file, kw, name, copy name, section variables, pin)
DEFS = [
    ("Interface", "structure", "RootFinder", "RootFinder_C", "", "ind"),
    ("Interface", "def", "RootFinder.Complete", "RootFinder_Complete_C", "", "rfl"),
    ("Interface", "structure", "RootSystem", "RootSystem_C", "", "ind"),
    ("Interface", "def", "RootFinder.empty", "RootFinder_empty_C", "", "rfl"),
    ("Interface", "def", "rootFinderQ", "rootFinderQ_C", "", "rfl"),
    ("OfFactor", "def", "_root_.Risch.AlgC.FactorSystem.linRoots", "linRoots_C", VK, "rfl"),
    ("OfFactor", "def", "rootSystemNF", "rootSystemNF_C", "", "rfl"),
    ("FQ/Code", "def", "luckyB", "luckyB_C", VQ, "rfl"),
    ("FQ/Code", "def", "specQ", "specQ_C", VQ, "rfl"),
    ("FQ/Code", "def", "clearQ", "clearQ_C", VQ, "rfl"),
    ("FQ/Code", "def", "repsOf", "repsOf_C", VQ, "rfl"),
    ("FQ/Code", "def", "repsOfSpec", "repsOfSpec_C", VQ, "rfl"),
    ("FQ/Code", "def", "GoodB", "GoodB_C", VQ, "rfl"),
    ("FQ/Code", "def", "liftAt", "liftAt_C", VQ, "rfl"),
    ("FQ/Code", "def", "searchFrom", "searchFrom_C", "", "pin"),
    ("FQ/Code", "def", "fastBound", "fastBound_C", VQ, "rfl"),
    ("FQ/Code", "def", "gridPt", "gridPt_C", "", "rfl"),
    ("FQ/Code", "def", "fastPoint", "fastPoint_C", VQ, "rfl"),
    ("FQ/Code", "def", "RepLawful", "RepLawful_C", "", "rfl"),
    ("FQ/Roots", "def", "rootsSq", "rootsSq_C", VQ, "rfl"),
    ("FQ/Roots", "def", "rootsFQ", "rootsFQ_C", VQ, "rfl"),
    ("FQ/Roots", "def", "rootFinderFQ", "rootFinderFQ_C", VQ, "rfl"),
    ("FQ/Complete", "def", "rootSystemFQ", "rootSystemFQ_C", VQ, "rfl"),
    ("Producer", "def", "FactorProducer.dynR", "dynR_C", "", "rfl"),
    ("Producer", "structure", "DynLikeR", "DynLikeR_C", VP, "ind"),
]


def orig(n):
    return n.replace("_root_.", "") if n.startswith("_root_.") else "Risch.Roots." + n


out = ['''import Risch.Roots.FQ.Complete
import Risch.Roots.TotalR
import Risch.Roots.OfFactor

/-!
# ADR 0059 (the root finder over `K₀`), stage 59-T: the signed statements and definitions, machine-checked

ADR 0059 v2 (signed off by the lead 2026-12-02; `notes/decisions/0059-draft/v2/Draft.lean`).
**Theorems** (R-S1–R-S3, R-S5–R-S14, R-S13′, R-S15, R-S16a, R-S16b, R-S16, R-S17, R-S17b, R-S18, R-S19,
R-S20): each copy is the signed draft's text, proved by the repository theorem of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders`. **Definitions** (R-D1–R-D18 and the fast
path's R-D14b′): each copy is the repository's body under a `_C` name, referring to the repository's
names, so each copy pins one body: by `rfl` (`pin_def` for the recursive `searchFrom`); the structures
by `#same_inductive`. Docstrings are not compared. If a repository statement or definition drifts from
its pinned text, this file stops compiling. Negative control: `scripts/test_adr59_statements.py`.
Generated by `scripts/gen_adr59_statements.py`.
-/

''', machinery, '''set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

universe u

namespace Adr59Statements

open CompPoly CPoly Risch Risch.FF Risch.FF.FQ Risch.Roots Risch.S2 Risch.Run
open scoped Differential

/-! ## The theorems (the signed draft's text) -/
''']
for name, repo, vars in THMS:
    s = stmt(draft, name)
    short = name.replace("_root_.Risch.AlgC.", "")
    s = s.replace(f"theorem {name}", f"theorem {short}", 1)
    pf = PROOF.get(name, f"by\n  first | (apply @_root_.{repo} <;> assumption) | exact @_root_.{repo}"
                         f" | exact _root_.{repo}")
    sec = "T_" + short.replace(".", "_")
    pf = pf.replace("Risch.Roots.", "_root_.Risch.Roots.") if name in PROOF else pf
    uv = ".{u}" if name == "logStageK_ok_genR" else ""
    out.append(f"\nsection {sec}\n{vars}\n{s} :=\n  {pf}\n"
               f"example : type_of% @Adr59Statements.{short}{uv} = type_of% @{repo}{uv} := rfl\n"
               f"#same_binders Adr59Statements.{short} {repo}\nend {sec}\n")
out.append("\n/-! ## The definitions (the repository's bodies, pinned) -/\n")
for f, kw, name, cname, vars, pin in DEFS:
    b = block(src[f], kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    sec = f"D_{cname}"
    o = orig(name)
    if pin == "ind":
        p = f"#same_inductive Adr59Statements.{cname} {o}"
    elif pin == "pin":
        p = f"example : @Adr59Statements.{cname} = @{o} := by pin_def Adr59Statements.{cname} {o}"
    else:
        p = f"example : @Adr59Statements.{cname} = @{o} := rfl"
    out.append(f"\nsection {sec}\n{vars}\n{b}\n{p}\nend {sec}\n")
out.append("\nend Adr59Statements\n")
open(W + "/Test/Adr59Statements.lean", "w").write("".join(out))
print("wrote Test/Adr59Statements.lean:", len(THMS), "theorems,", len(DEFS), "definitions")
