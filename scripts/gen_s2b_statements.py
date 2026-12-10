"""Generate Test/S2bStatements.lean (ADR 0051 stage S2b-F: Part B's signed statements and definitions).
Theorem copies: the signed draft's text (notes/decisions/0051-draft/v3.4/Draft.lean), proved by the
repository theorem of the same name, pinned by type_of% rfl and #same_binders. Definition copies: the
repository's text renamed `<name>_C` (bodies referring to the repository's names, so each copy pins one
body), pinned by rfl (`pin_def` for the recursive `runXE`); inductives and structures by #same_inductive."""
import re, sys
from pathlib import Path
W = str(Path(__file__).resolve().parent.parent)  # the repository root
AMEND = W + "/notes/decisions/0051-draft/v3.4/AmendD10.lean"  # B-D10's amendment (S2b-E)
DRAFT = W + "/notes/decisions/0051-draft/v3.4/Draft.lean"
draft = open(DRAFT).read()
# (S2b-C2, the lead 2026-12-03) Part B's theorems whose draft sections were replaced by "moved" comments
SKB = W + "/notes/decisions/0051-draft/v3.4/SignedB.lean"
skb = open(SKB).read()
amend = open(AMEND).read()
src = {f: open(f"{W}/Risch/S2b/{f}.lean").read() for f in ["Run", "OfQ", "Ops", "OpsCore", "Int",
                                                          "LiNonLog", "B1System"]}
src["Exec"] = open(f"{W}/Risch/P11b/Exec.lean").read()
E1 = W + "/notes/decisions/0051-draft/v3.4/E1.lean"  # stage S2b-E1's statements
e1 = open(E1).read()
# S2b-E1b decision 1 (the lead, 2026-12-02): `hco` restricted to the logs' coefficients in four of E1's
# theorems; their signed text is now the E1b draft's
E1B = W + "/notes/decisions/0051-draft/e1b/Draft.lean"
e1b = open(E1B).read()
E1B_AMENDED = {"sumLogsK_split", "b1_systemK_suff", "b1_systemK_m_unique", "b1_systemK"}
# stage S2b-E1b-K1 (the lead, 2026-12-02): the theorems' signed text (the draft dropped each when its proof
# landed), the definitions pinned from the repository
SK1 = W + "/notes/decisions/0051-draft/e1b/SignedK1.lean"
sk1 = open(SK1).read()
SK2 = W + "/notes/decisions/0051-draft/e1b/SignedK2.lean"  # stage S2b-E1b-K2 (the lead, 2026-12-02)
sk2 = open(SK2).read()
SKT2 = W + "/notes/decisions/0051-draft/e1b/SignedT2.lean"  # stage S2b-E1b-T2 (the lead, 2026-12-02)
skt2 = open(SKT2).read()
SKT3 = W + "/notes/decisions/0051-draft/e1b/SignedT3.lean"  # stage S2b-E1b-T3 (the lead, 2026-12-02)
skt3 = open(SKT3).read()
SKI1 = W + "/notes/decisions/0051-draft/e1b/SignedI1.lean"  # stage S2b-E1b-i′ (the lead, 2026-12-03)
ski1 = open(SKI1).read()
SKII = W + "/notes/decisions/0051-draft/e1b/SignedII.lean"  # stage S2b-E1b-ii′ (the lead, 2026-12-03)
skii = open(SKII).read()
SKE2 = W + "/notes/decisions/0051-draft/e1b/SignedE2.lean"  # stage E2 (the lead, 2026-12-03)
ske2 = open(SKE2).read()
SKR = W + "/notes/decisions/0051-draft/v3.4/SignedR.lean"  # stage S2b-R (C-S4, C-S5 signed in v3.4)
skr = open(SKR).read()
SKC1 = W + "/notes/decisions/0051-draft/v3.4/SignedC1.lean"  # stage S2b-C1 (the lead, 2026-12-03)
skc1 = open(SKC1).read()
SKC2 = W + "/notes/decisions/0051-draft/v3.4/SignedC2.lean"  # stage S2b-C2 (the lead, 2026-12-03)
skc2 = open(SKC2).read()
SKP1 = W + "/notes/decisions/0051-draft/v3.4/SignedP1.lean"  # stage S2b-P1 (the lead, 2026-12-07)
skp1 = open(SKP1).read()
SKP2 = W + "/notes/decisions/0051-draft/v3.4/SignedP2.lean"  # stage S2b-P2 (the lead, 2026-12-07)
skp2 = open(SKP2).read()
# known debt 27, steps 3–4 (the lead, 2026-12-09): buildFQ_ledgerFree without hn1/hn2
SKD27 = W + "/notes/decisions/0051-draft/v3.4/SignedD27.lean"
skd27 = open(SKD27).read()
SKP3 = W + "/notes/decisions/0051-draft/v3.4/SignedP3.lean"  # stage S2b-P3 (the lead, 2026-12-07)
skp3 = open(SKP3).read()
SKS = W + "/notes/decisions/0051-draft/v3.4/SignedS.lean"  # stage S2b-S (2026-12-08)
sks = open(SKS).read()
for f, path in [("B1K", "Risch/S2b/B1K.lean"), ("K1Spec", "Risch/S2b/K1/Spec.lean"),
                ("K1Drv", "Risch/S2b/K1/Drv.lean"), ("QLogBasic", "Risch/QLog/Basic.lean"),
                ("K1Total", "Risch/S2b/K1/Total.lean"), ("DynK", "Risch/S2b/DynK.lean"),
                ("OfQKind", "Risch/S2b/K1/OfQKind.lean"), ("Rel", "Risch/S2b/Rel.lean"),
                ("RelFree", "Risch/S2b/RelFree.lean"), ("Meaning", "Risch/S2b/Meaning.lean"),
                ("RelFreeC", "Risch/S2b/RelFreeC.lean"), ("IntegrateE", "Risch/S2b/IntegrateE.lean"),
                ("Conservative", "Risch/S2b/Conservative.lean"), ("PtDyn", "Risch/S2b/PtDyn.lean")]:
    src[f] = open(f"{W}/{path}").read()
a55 = open(W + "/Test/Adr55Statements.lean").read()

def block(text, kw, name):
    """the declaration `kw name ...` up to the first blank line"""
    m = re.search(r"^(?:@\[[^\]]*\] )?(?:noncomputable )?" + kw + r" " + re.escape(name) + r"\b.*?(?=\n\s*\n|\Z)", text, re.M | re.S)
    if not m: sys.exit(f"not found: {kw} {name}")
    return m.group(0)

def stmt(text, name):
    b = block(text, "theorem", name)
    arm = re.search(r"\n  \| ", b)  # a definition by pattern matching: the statement ends at its first arm
    if arm:
        b = b[:arm.start()]
        if ":=" not in b:
            return b.rstrip()
    depth = 0
    for i in range(len(b) - 1):
        ch = b[i]
        if ch in "([{⟨": depth += 1
        elif ch in ")]}⟩": depth -= 1
        elif ch == ":" and b[i + 1] == "=" and depth == 0:
            # a `letI … := …` in the conclusion (E1b-K2's S1, S6) is not the proof's `:=`
            if "letI " in b[b.rfind("\n", 0, i) + 1:i]:
                continue
            return b[:i].rstrip()
    sys.exit(f"no := in {name}")

# the machinery: #same_binders, #same_type, #same_inductive, pin_def (copied from Adr55Statements)
a = a55.index('open Lean Elab Command in\n/-- Fail unless two constants have the same leading binders')
b = a55.index('set_option autoImplicit false')
machinery = a55[a:b]

VARS = "variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]"
VSPAN = "open Polynomial\nvariable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]"
VL2 = "open Polynomial\nvariable {K : Type} [Field K] [CharZero K] [ConstSpan K]"
VWIT = "open Polynomial\nvariable {K₀ : Type} [Field K₀] [CharZero K₀]\nvariable {k : Type} [Field k] [Differential k]"
THMS = [  # (name, section variables)
    ("rischK₀E_sound", VARS), ("rischK₀E_total", VARS), ("runXE_log", VARS), ("rischK₀E_log", VARS),
    ("realizationK_exists_exp", VARS), ("ofQ_agree", ""), ("RunParamsE.ofQ_sound", ""),
    ("RunParamsE.ofQ_total", ""), ("rischK₀E_ofQ", ""),
    ("WeakNormEvXG.check_ofQ", "variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]"),
    # Part A (stage S2b-A)
    ("spanToRat_lawful", VSPAN), ("eval_eq_zero_iff", VL2), ("ne_zero_iff", VL2),
    ("noPosIntRoot_iff", VL2), ("noPosIntRootK_iff", VSPAN), ("noPosIntRootK_ofQ", VSPAN),
    ("NoPosIntRootEvK.sound", VWIT), ("NoPosIntRootEvK.ofQ", VWIT)]
DEFS = [  # (file, kw, name, copy name, section variables, pin)
    ("Run", "inductive", "ExpResC", "ExpResC_C", "", "ind"),
    ("Run", "inductive", "RdeAnsK", "RdeAnsK_C", "", "ind"),
    ("Run", "def", "remEK", "remEK_C", VARS + "\nvariable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]", "rfl"),
    ("Run", "def", "checkOkEK", "checkOkEK_C", VARS + "\nvariable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]", "rfl"),
    ("Run", "def", "rdeCheckK", "rdeCheckK_C", "variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]", "rfl"),
    ("Run", "def", "stepExpK", "stepExpK_C", VARS + "\nvariable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]", "rfl"),
    ("Run", "structure", "RunParamsE", "RunParamsE_C", "", "ind"),
    ("Run", "def", "runXE", "runXE_C", VARS, "pin"),
    ("Run", "def", "rischK₀E", "rischK₀E_C", VARS, "rfl"),
    ("Run", "structure", "RunParamsE.SoundE", "SoundE_C", VARS, "ind"),
    ("Run", "structure", "RunParamsE.TotalE", "TotalE_C", VARS, "ind"),
    ("Run", "def", "AgreeOnLog", "AgreeOnLog_C", VARS, "rfl"),
    ("OfQ", "def", "_root_.Risch.Exp.LogResE.toC", "LogResE_toC_C", "", "rfl"),
    ("OfQ", "def", "RunParamsE.ofQ", "RunParamsE_ofQ_C", "", "rfl"),
    ("OfQ", "def", "kindK", "kindK_C", "", "rfl"),
    ("OfQ", "def", "kindQ", "kindQ_C", "", "rfl"),
    ("OpsCore", "structure", "ExpOps", "ExpOps_C", "", "ind"),
    ("OpsCore", "def", "ExpOps.ofQ", "ExpOps_ofQ_C", "", "rfl"),
    ("OpsCore", "structure", "WeakNormEvXG", "WeakNormEvXG_C", "", "ind"),
    ("OpsCore", "def", "WeakNormEvXG.check", "WeakNormEvXG_check_C", "variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]", "rfl"),
    # Part A (stage S2b-A), and B-D10's `ExpOps.span`
    ("Int", "def", "spanToRat", "spanToRat_C", VSPAN, "rfl"),
    ("Int", "def", "fam", "fam_C", VL2, "rfl"),
    ("Int", "def", "coordPoly", "coordPoly_C", VL2, "rfl"),
    ("Int", "def", "coeffFam", "coeffFam_C", VSPAN, "rfl"),
    ("Int", "def", "coordPolys", "coordPolys_C", VSPAN, "rfl"),
    ("Int", "def", "noPosIntRootK", "noPosIntRootK_C", VSPAN, "rfl"),
    ("Int", "structure", "NoPosIntRootEvK", "NoPosIntRootEvK_C", "open Polynomial", "ind"),
    ("Int", "def", "NoPosIntRootEvK.Check", "NoPosIntRootEvK_Check_C", VWIT, "rfl"),
    ("Ops", "def", "ExpOps.span", "ExpOps_span_C", "", "rfl"),
]
# B-D10's amendment (the lead, 2026-12-01; stage S2b-E), emitted after DEFS: definitions pinned from the
# repository, theorems in the signed text of AMEND
AMEND_COMMENT = '''
/-! B-D10's amendment (the lead, 2026-12-01; stage S2b-E): `posIntRoots`, its two instances, its
lawfulness and the lawfulness of both instances. The amendment's text was signed off in the lead's
message, not in the v3.4 draft; these copies are the repository's text as signed. -/
'''
AMEND_DEFS = [
    ("OpsCore", "def", "posIntRootsQ", "posIntRootsQ_C", "", "rfl"),
    ("Ops", "def", "posIntRootsK", "posIntRootsK_C", "", "rfl"),
    ("OpsCore", "structure", "ExpOps.PosIntRootsLawful", "ExpOps_PosIntRootsLawful_C", "", "ind"),
]
AMEND_THMS = [
    ("ExpOps.ofQ_lawful", ""),
    ("ExpOps.span_lawful", VARS + " [ConstSpan K₀]"),
]
PROOF = {"NoPosIntRootEvK.sound": "_root_.Risch.S2b.NoPosIntRootEvK.sound ι e h n hn",
         # S2b-E1: data arguments of one type (`vη`, `vα`) that `apply` cannot infer
         "b1_systemK_r_unique": "_root_.Risch.S2b.b1_systemK_r_unique T hT γ hγ co vη vα Lη Lα m r r' "
                                "hA hA' hB hB'",
         "b1_systemK_m_unique": "_root_.Risch.S2b.b1_systemK_m_unique T γ hγ0 co η vη vα Lη Lα hco hLη "
                                "hη hηr m m' r r' hA hA' hB hB'"}
orig = lambda n: n.replace("_root_.", "") if n.startswith("_root_.") else "Risch.S2b." + n

out = ['''import Risch.S2b.Conservative
import Risch.S2b.PtDyn
import Risch.S2b.FreeRun
import Risch.S2b.CompleteOn
import Risch.S2b.Final
import Risch.S2b.HypReal
import Risch.S2b.IntegrateESound
import Risch.S2b.Conservative
import Risch.S2b.RanRelInt
import Risch.S2b.PointSound
import Risch.S2b.RanRel
import Risch.S2b.Irr
import Risch.S2b.ConstExt
import Risch.S2b.RelFreeC
import Risch.S2b.Kummer
import Risch.S2b.RelSound
import Risch.S2b.RelFree
import Risch.S2b.E2.DynOrcSound
import Risch.S2b.E2.WeakNormN4
import Risch.S2b.K1.OfQKind
import Risch.S2b.K1.TargetOfQ
import Risch.S2b.K1.NotC1
import Risch.S2b.DynK
import Risch.S2b.K1.Joint
import Risch.S2b.K1.Total
import Risch.S2b.K1.B1Correct
import Risch.S2b.K1.Drv
import Risch.S2b.K1.Target
import Risch.S2b.K1.B1Spec
import Risch.S2b.OfQSound
import Risch.S2b.Ops
import Risch.S2b.Int
import Risch.S2b.PosIntRoots
import Risch.S2b.LiNonLog
import Risch.S2b.B1System

/-!
# ADR 0051 (S2b), stages S2b-F and S2b-A: Parts B and A's signed statements and definitions, machine-checked

Parts B and A of ADR 0051 v3.4 (signed off by the lead 2026-12-01; `notes/decisions/0051-draft/v3.4/Draft.lean`).
**Theorems** (B-S2 `rischK₀E_sound`, B-S3 `rischK₀E_total`, B-S4 `runXE_log`, B-S4′ `rischK₀E_log`, B-S9
`realizationK_exists_exp`, `ofQ_agree`, B-S5a `RunParamsE.ofQ_sound`, B-S5b `RunParamsE.ofQ_total`, B-S5
`rischK₀E_ofQ`, B-S5c `WeakNormEvXG.check_ofQ`; Part A: A-S1 `spanToRat_lawful`, A-S2 `eval_eq_zero_iff`,
`ne_zero_iff`, `noPosIntRoot_iff`, A-S3 `noPosIntRootK_iff`, A-S3b `noPosIntRootK_ofQ`, A-S4
`NoPosIntRootEvK.sound`, A-S4b `NoPosIntRootEvK.ofQ`): each copy is the signed draft's text, proved by the
repository theorem of the same name, with `type_of% copy = type_of% repo := rfl` and `#same_binders`.
**Definitions** (B-D1–B-D7, the obligations B-S1/B-S1′, B-D5′, B-D9, B-D10; A-D1–A-D3): each copy is the
repository's body under a `_C` name, referring to the repository's names, so each copy pins one body:
by `rfl` (`pin_def` for the recursive `runXE`); the inductives and structures by `#same_inductive`
(parameters, indices, constructors' names, binder kinds and types). Docstrings are not compared.
If a repository statement or definition drifts from its pinned text, this file stops compiling.
Negative control: `scripts/test_s2b_statements.py`. Generated by `scripts/gen_s2b_statements.py`.
-/

''', machinery, '''set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

universe u

namespace S2bStatements

open Risch Risch.S2 Risch.Run Risch.S2b
open scoped Differential

/-! ## The theorems (the signed draft's text) -/
''']
for name, vars in THMS:
    s = stmt(draft if re.search(r"^theorem " + re.escape(name) + r"\b", draft, re.M) else skb, name)
    uv = ".{u}" if name in ("rischK₀E_sound", "realizationK_exists_exp") else ""
    pf = PROOF.get(name, f"by\n  first | (apply _root_.Risch.S2b.{name} <;> assumption) | exact _root_.Risch.S2b.{name}")
    out.append(f"\nsection T_{name.replace('.', '_')}\n{vars}\n{s} :=\n  {pf}\n"
               f"example : type_of% @S2bStatements.{name}{uv} = type_of% @_root_.Risch.S2b.{name}{uv} := rfl\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.{name}\nend T_{name.replace('.', '_')}\n")
out.append("\n/-! ## The definitions (the repository's bodies, pinned) -/\n")
for f, kw, name, cname, vars, pin in DEFS:
    b = block(src[f], kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    sec = f"D_{cname}"
    o = orig(name)
    if pin == "ind":
        p = f"#same_inductive S2bStatements.{cname} {o}"
    elif pin == "pin":
        p = f"example : @S2bStatements.{cname} = @{o} := by pin_def S2bStatements.{cname} {o}"
    else:
        p = f"example : @S2bStatements.{cname} = @{o} := rfl"
    out.append(f"\nsection {sec}\n{vars}\n{b}\n{p}\nend {sec}\n")
out.append(AMEND_COMMENT)
def vline(v):
    return v + "\n" if v else ""
for f, kw, name, cname, vars, pin in AMEND_DEFS:
    b = block(src[f], kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    sec = f"D_{cname}"
    o = orig(name)
    p = (f"#same_inductive S2bStatements.{cname} {o}" if pin == "ind"
         else f"example : @S2bStatements.{cname} = @{o} := rfl")
    out.append(f"\nsection {sec}\n{vline(vars)}{b}\n{p}\nend {sec}\n")
for name, vars in AMEND_THMS:
    s = stmt(amend, name)
    sec = f"T_{name.replace('.', '_')}"
    pf = f"by\n  first | (apply _root_.Risch.S2b.{name} <;> assumption) | exact _root_.Risch.S2b.{name}"
    args = {"ExpOps.ofQ_lawful": " K", "ExpOps.span_lawful": " K ι"}[name]
    out.append(f"\nsection {sec}\n{vline(vars)}{s} :=\n  {pf}{args}\n"
               f"example : type_of% @S2bStatements.{name} = type_of% @_root_.Risch.S2b.{name} := rfl\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.{name}\nend {sec}\n")
# stage S2b-E1 (the lead's decision (R3), 2026-12-01): definitions pinned from the repository, theorems
# in the text of E1.lean, signed off at E1's gate
VK = "variable {K : Type} [Field K] [DecidableEq K] [CharZero K]"
E1_COMMENT = '''
/-! Stage S2b-E1 (the lead's decision (R3), 2026-12-01): limited integration on non-log towers generic
in the oracle (`liNonLogOrcK`, with `paramPrimXK`), and the B1 system over `K₀` (necessity by
`cc_tower` with a general `γ`, sufficiency, the uniqueness of `m` and `r`, `w_linIndep`). The
theorems' text is `notes/decisions/0051-draft/v3.4/E1.lean`, signed off at E1's gate; four of them
(`sumLogsK_split`, `b1_systemK_suff`, `b1_systemK_m_unique`, `b1_systemK`) as amended by S2b-E1b's
decision 1 (`hco` on the logs' coefficients; the lead, 2026-12-02), from
`notes/decisions/0051-draft/e1b/Draft.lean`. -/
'''
E1_DEFS = [  # (file, kw, name, copy name, section variables, pin, original name)
    ("B1System", "def", "sumLogsK", "sumLogsK_C", VK, "rfl", "Risch.S2b.sumLogsK"),
    ("B1System", "def", "compLogs", "compLogs_C", VK, "rfl", "Risch.S2b.compLogs"),
    ("LiNonLog", "def", "liNonLogOrcK", "liNonLogOrcK_C", "open Risch.P11b Risch.Exp", "rfl",
     "Risch.S2b.liNonLogOrcK"),
    ("Exec", "def", "paramPrimXK", "paramPrimXK_C",
     "open Risch.P11b Risch.Exp Risch.Rde CompPoly\n"
     "variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}",
     "rfl", "Risch.P11b.paramPrimXK"),
]
E1_THMS = [
    ("sumLogsK_split", VK), ("w_linIndep", VK), ("b1_systemK_suff", VK),
    ("b1_systemK_r_unique", VK), ("b1_systemK_m_unique", VK), ("b1_systemK", VK),
    ("liNonLogOrcK_ofQ", "open Risch.P11b Risch.Exp"),
]
out.append(E1_COMMENT)
for f, kw, name, cname, vars, pin, o in E1_DEFS:
    b = block(src[f], kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    sec = f"D_{cname}"
    out.append(f"\nsection {sec}\n{vline(vars)}{b}\nexample : @S2bStatements.{cname} = @{o} := rfl\nend {sec}\n")
for name, vars in E1_THMS:
    s = stmt(e1b if name in E1B_AMENDED else e1, name)
    sec = f"T_{name.replace('.', '_')}"
    pf = PROOF.get(name, f"by\n  first | (apply _root_.Risch.S2b.{name} <;> assumption) | exact _root_.Risch.S2b.{name}")
    out.append(f"\nsection {sec}\n{vline(vars)}{s} :=\n  {pf}\n"
               f"example : type_of% @S2bStatements.{name} = type_of% @_root_.Risch.S2b.{name} := rfl\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.{name}\nend {sec}\n")
# stage S2b-E1b-K1 (the lead, 2026-12-02)
K1_COMMENT = '''
/-! Stage S2b-E1b-K1 (the lead, 2026-12-02): `IsK₀LogForm` (ADR 0051 M-2), E1b-K-D1 `PLDQ.K0Log`,
E1b-K-D2 `DrvQK`, B1 over `K₀`'s definitions E1b-D1–D12 (`Risch/S2b/B1K.lean`, moved verbatim from the
signed draft), and the theorems E1b-K-S1 `drvsK_k0log`, E1b-S2 `b1TargetK_some`, E1b-S4
`nthRootCK_sound` in their signed text (`notes/decisions/0051-draft/e1b/SignedK1.lean`); stage E1b-K2's
E1b-S1 `b1TargetK_none`, E1b-S5 `nthRootCK_complete`, E1b-S6 `b1CoreK_correct`, E1b-S7 `b1FamK_correct`
(`notes/decisions/0051-draft/e1b/SignedK2.lean`); stage E1b-T2's `DecidesBelowK` (pinned from the
repository), E1b-T-S1 `drvsK_total_k0`, E1b-T-S2 `runXE_dynOrc_int_or_no`
(`notes/decisions/0051-draft/e1b/SignedT2.lean`); stage E1b-T3's amended B-D8a/b/d and B-D8
(`liNonLogK`, `liDyn`, `rdeDynK`, `RunParamsE.dyn`, pinned from the repository), E1b-K-S2 `b1AtK_k0log`,
B-S7 `RunParamsE.dyn_total` and `dyn_total_FQ` (`notes/decisions/0051-draft/e1b/SignedT3.lean`); stage
E1b-i′'s E1b-S3 `b1TargetK_ofQ` and `isK₀LogForm_not_c1` (`notes/decisions/0051-draft/e1b/SignedI1.lean`); stage E1b-ii′'s `LIKind`, `liKind` (pinned from the
repository), B-S5d `liNonLogK_ofQ` and B-S5e `rdeDynK_ofQ` (`notes/decisions/0051-draft/e1b/SignedII.lean`); E2-c's N4
`weakNormEvForGK_r0_eval_zero`, E2-e's E2-S1 `RunParamsE.dynOrc_sound` and B-S6 `RunParamsE.dyn_sound`
(`notes/decisions/0051-draft/e1b/SignedE2.lean`). -/
'''
VE1B = ("open Risch.S2b.E1b Risch.Roots Risch.StructureK Risch.P11b Risch.Exp Risch.QLog Risch.S2\n"
        "variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]\n"
        "attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst")
K1_DEFS = [  # (file, kw, name, copy name, section variables, pin, original name)
    ("QLogBasic", "def", "IsK₀LogForm", "IsK₀LogForm_C",
     "variable {K₀ : Type*} [Field K₀] {k : Type*} [Field k] [Differential k]", "rfl", "Risch.QLog.IsK₀LogForm"),
    ("K1Spec", "def", "_root_.Risch.PLDQ.K0Log", "PLDQ_K0Log_C",
     "open Risch.QLog\nvariable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]", "rfl", "Risch.PLDQ.K0Log"),
] + [("B1K", kw, n, n.replace(".", "_") + "_C", VE1B, pin, "Risch.S2b.E1b." + n) for kw, n, pin in [
    ("def", "lvlToRatK", "rfl"), ("def", "OracleCorrectAllK", "rfl"), ("def", "drvsOrcK", "rfl"),
    ("def", "rdeDynOrcK", "rfl"), ("def", "liDynOrcK", "rfl"), ("def", "RunParamsE.dynOrc", "rfl"),
    ("inductive", "IntOutK", "ind"), ("def", "integrateWithK", "rfl"), ("def", "selBasisK", "rfl"),
    ("def", "coordsK", "rfl"), ("def", "compB", "rfl"), ("def", "b1RowsK", "rfl"), ("def", "b1TargetK", "rfl"),
    ("def", "nthRootCK", "pin"), ("def", "b1CoreK", "rfl"), ("def", "b1AtK", "pin"), ("def", "b1BelowK", "rfl"),
    ("def", "b1FamK", "rfl"), ("def", "combFamK", "rfl")]] + [
    ("K1Drv", "def", "DrvQK", "DrvQK_C", VE1B, "rfl", "Risch.S2b.E1b.DrvQK"),
    ("K1Total", "def", "DecidesBelowK", "DecidesBelowK_C", VE1B, "rfl", "Risch.S2b.E1b.DecidesBelowK")] + [
    ("DynK", "def", n, n.replace(".", "_") + "_C", VE1B, "rfl", "Risch.S2b.E1b." + n)
    for n in ["liNonLogK", "liDyn", "rdeDynK", "RunParamsE.dyn"]] + [
    ("OfQKind", "inductive", "LIKind", "LIKind_C", "open Risch.S2b.E1b", "ind", "Risch.S2b.E1b.LIKind"),
    ("OfQKind", "def", "liKind", "liKind_C", "open Risch.S2b.E1b", "rfl", "Risch.S2b.E1b.liKind")]
K1_THMS = ["drvsK_k0log", "nthRootCK_sound", "b1TargetK_some"]
K2_THMS = ["b1TargetK_none", "nthRootCK_complete", "b1CoreK_correct", "b1FamK_correct"]
T2_THMS = ["drvsK_total_k0", "runXE_dynOrc_int_or_no"]
T3_THMS = ["b1AtK_k0log", "RunParamsE.dyn_total", "RunParamsE.dyn_total_FQ"]
out.append(K1_COMMENT)
for f, kw, name, cname, vars, pin, o in K1_DEFS:
    b = block(src[f], kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    b = "\n".join(l for l in b.split("\n") if not l.startswith("termination_by"))
    sec = f"D_{cname}"
    if pin == "ind":
        p = f"#same_inductive S2bStatements.{cname} {o}"
    elif pin == "pin":
        p = f"example : @S2bStatements.{cname} = @{o} := by pin_def S2bStatements.{cname} {o}"
    else:
        p = f"example : @S2bStatements.{cname} = @{o} := rfl"
    out.append(f"\nsection {sec}\n{vline(vars)}{b}\n{p}\nend {sec}\n")
for name in K1_THMS + K2_THMS + T2_THMS + T3_THMS:
    s = stmt(sk1 if name in K1_THMS else sk2 if name in K2_THMS else skt2 if name in T2_THMS else skt3, name)
    sec = f"T_{name.replace('.', '_')}"
    pf = f"by\n  first | (apply _root_.Risch.S2b.E1b.{name} <;> assumption) | exact _root_.Risch.S2b.E1b.{name}"
    out.append(f"\nsection {sec}\n{vline(VE1B)}{s} :=\n  {pf}\n"
               f"example : type_of% @S2bStatements.{name} = type_of% @_root_.Risch.S2b.E1b.{name} := rfl\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.E1b.{name}\nend {sec}\n")
# stage S2b-E1b-i′: E1b-S3 (namespace E1b) and `isK₀LogForm_not_c1` (namespace S2b)
I1_THMS = [("b1TargetK_ofQ", "Risch.S2b.E1b", VE1B),
           ("isK₀LogForm_not_c1", "Risch.S2b", "open Risch.FF Risch.QLog Polynomial\nopen scoped Risch")]
II_THMS = [("liNonLogK_ofQ", "Risch.S2b.E1b", VE1B), ("rdeDynK_ofQ", "Risch.S2b.E1b", VE1B)]
E2_THMS = [("weakNormEvForGK_r0_eval_zero", "Risch.S2b",
            "open Risch.Exp Risch.S2b\nvariable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]\n"
            "variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]"),
           # stage E2-e (the lead, 2026-12-03): universe-polymorphic, pinned at `.{u}`
           ("RunParamsE.dynOrc_sound", "Risch.S2b.E1b", VE1B), ("RunParamsE.dyn_sound", "Risch.S2b.E1b", VE1B)]
E2_UNIV = ("RunParamsE.dynOrc_sound", "RunParamsE.dyn_sound")
for name, ns, vars in I1_THMS + II_THMS + E2_THMS:
    s = stmt(ski1 if (name, ns, vars) in I1_THMS else skii if (name, ns, vars) in II_THMS else ske2, name)
    sec = f"T_{name.replace('.', '_')}"
    uv = ".{u}" if name in E2_UNIV else ""
    pf = f"by\n  first | (apply _root_.{ns}.{name} <;> assumption) | exact _root_.{ns}.{name}"
    out.append(f"\nsection {sec}\n{vline(vars)}{s} :=\n  {pf}\n"
               f"example : type_of% @S2bStatements.{name}{uv} = type_of% @_root_.{ns}.{name}{uv} := rfl\n"
               f"#same_binders S2bStatements.{name} {ns}.{name}\nend {sec}\n")
# stage S2b-R (the lead, 2026-12-03): section `Rel` (C-D9–C-D12, C-D16), `symVar`, `SubR` moved verbatim,
# pinned from the repository; `FQ.freeSub` with `shiftP`, `shiftF`, `toFracRH` (new, for sign-off); C-S4, C-S5 in their signed text, and C-D16's
# lemma `towerFreeOfVar_sub` (new, for sign-off), from SignedR.lean
VREL = ("open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I\nopen Risch.Build (ExpLog)\n"
        "open scoped Differential")
R_DEFS = [("Rel", kw, n, n.replace(".", "_") + "_C", VREL, pin, "Risch.S2b." + n) for kw, n, pin in [
    ("def", "spMentions", "pin"), ("def", "spMentionsTs", "pin"), ("def", "freeOfVar", "rfl"),
    ("def", "denFreeOfVar", "rfl"), ("def", "towerFreeOfVar", "pin"), ("structure", "RelCert", "ind"),
    ("def", "RelCert.beta", "rfl"), ("def", "RelCert.check", "rfl"), ("structure", "SplitCert", "ind"),
    ("def", "denCoeffs", "pin"), ("def", "SplitCert.check", "rfl"), ("def", "natRootExact", "rfl"),
    ("def", "isPowQ", "rfl"), ("def", "irrCheck", "rfl"), ("abbrev", "RelProp", "rfl"),
    ("def", "symVar", "rfl"), ("abbrev", "SubR", "rfl")]] + [
    ("RelFree", "noncomputable def", n, n + "_C", "open Risch Risch.S2 Risch.FF Risch.TB MvPolynomial\nvariable (m v : ℕ)",
     "rfl", "Risch.S2b." + n) for n in ["shiftP", "shiftF", "toFracRH"]] + [
    ("RelFree", "noncomputable def", "FQ.freeSub", "FQ_freeSub_C",
     "open Risch Risch.S2 Risch.FF Risch.TB\nvariable (m v : ℕ)", "rfl", "Risch.S2b.FQ.freeSub")]
out.append("\n/-! Stage S2b-R: section `Rel` (C-D9–C-D12, C-D16), `symVar`, `SubR` (moved verbatim from the "
           "v3.4 draft), `FQ.freeSub` (new, C-D16's lemma), pinned from the repository. -/\n")
def r_block(f, kw, name):
    """as `block`, but a definition inside a `mutual` block ends at the next `def` or `end`"""
    b = block(src[f], kw, name)
    if name in ("spMentions", "spMentionsTs"):
        b = re.split(r"\n(?=def |end\b)", b)[0]
    return b
# `natRootExact`'s `let rec go`: the copy's `go` is pinned on its own (its recursive call is the
# repository's `natRootExact.go`, as every copy here refers to the repository's names), and the copy of
# `natRootExact` calls the repository's `go`
NRE = src["Rel"][src["Rel"].index("def natRootExact"):]
NRE = NRE[:NRE.index("\n\n")]
go_arms = NRE[NRE.index("let rec go : ℕ → ℕ → ℕ → Bool\n") + len("let rec go : ℕ → ℕ → ℕ → Bool\n"):
              NRE.index("\n  go (")]
go_arms = "\n".join(l[2:] for l in go_arms.split("\n")).replace("go fuel", "natRootExact.go a p fuel")
NRE_COPY = ("def natRootExact_go_C (a p : ℕ) : ℕ → ℕ → ℕ → Bool\n" + go_arms + "\n"
            "example : @S2bStatements.natRootExact_go_C = @Risch.S2b.natRootExact.go := by "
            "pin_def S2bStatements.natRootExact_go_C Risch.S2b.natRootExact.go\n"
            "def natRootExact_C (a p : ℕ) : Bool :=\n  natRootExact.go a p" + NRE[NRE.index("\n  go (") + 5:] + "\n"
            "example : @S2bStatements.natRootExact_C = @Risch.S2b.natRootExact := rfl")
for f, kw, name, cname, vars, pin, o in R_DEFS:
    if name == "natRootExact":
        out.append(f"\nsection D_{cname}\n{vline(vars)}{NRE_COPY}\nend D_{cname}\n")
        continue
    b = r_block(f, kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    b = "\n".join(l for l in b.split("\n") if not l.startswith("termination_by"))
    sec = f"D_{cname}"
    if pin == "ind":
        p = f"#same_inductive S2bStatements.{cname} {o}"
    elif pin == "pin":
        p = f"example : @S2bStatements.{cname} = @{o} := by pin_def S2bStatements.{cname} {o}"
    else:
        p = f"example : @S2bStatements.{cname} = @{o} := rfl"
    out.append(f"\nsection {sec}\n{vline(vars)}{b}\n{p}\nend {sec}\n")
R_THMS = [("relCert_sound", VREL + "\nuniverse v\nvariable {k : ℕ}", ".{v}"),
          ("kummer_elem_iff", "open Risch Polynomial\nopen scoped Differential", ""),
          ("towerFreeOfVar_sub", "open Risch Risch.S2 Risch.FF Risch.TB\nopen scoped Differential", "")]
for name, vars, uv in R_THMS:
    s = stmt(skr, name)
    sec = f"T_{name}"
    pf = f"by\n  first | (apply _root_.Risch.S2b.{name} <;> assumption) | exact _root_.Risch.S2b.{name}"
    out.append(f"\nsection {sec}\n{vline(vars)}{s} :=\n  {pf}\n"
               f"example : type_of% @S2bStatements.{name}{uv} = type_of% @_root_.Risch.S2b.{name}{uv} := rfl\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.{name}\nend {sec}\n")
# stage S2b-C1 (the lead, 2026-12-03): C-D1, C-D2, C-D4 moved verbatim to Risch/S2b/Meaning.lean (C-D4's
# `Hyp` as amended at S2b-C, option 3), pinned from the repository; `FQ.otherSub`, `FQ.otherRing`, `evF`
# (new, signed); the new theorems in their signed text (SignedC1.lean)
VMEAN = VREL + "\nuniverse v\nvariable {k : ℕ}\nvariable {C L : Type v} [Field C] [Field L] [Differential L] [Algebra C L]"
VOTH = "open Risch Risch.S2 Risch.FF Risch.TB MvPolynomial\nopen scoped Differential"
C1_DEFS = [("Meaning", kw, n, n.replace(".", "_").replace("ψ", "psi") + "_C", VMEAN, pin, "Risch.S2b." + n) for kw, n, pin in [
    ("inductive", "RefuseE", "ind"), ("inductive", "ResultE", "ind"), ("def", "LedgerInAψ", "rfl"),
    ("def", "LedgerInA", "rfl"), ("def", "InSpec", "rfl"), ("def", "WitExt", "rfl"),
    ("def", "ResultE.Holds", "rfl"), ("def", "isIntegral", "rfl"), ("def", "ResultE.Hyp", "rfl")]] + [
    ("RelFreeC", "noncomputable def", n, n.replace(".", "_") + "_C", VOTH, "rfl", "Risch.S2b." + n)
    for n in ["FQ.otherSub", "evF", "FQ.otherRing"]]
out.append("\n/-! Stage S2b-C1: C-D1, C-D2, C-D4 (moved verbatim from the v3.4 draft; `Hyp` as amended at "
           "S2b-C), `FQ.otherSub`, `evF`, `FQ.otherRing` (new), pinned from the repository. -/\n")
for f, kw, name, cname, vars, pin, o in C1_DEFS:
    b = block(src[f], kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    sec = f"D_{cname}"
    if pin == "ind":
        p = f"#same_inductive S2bStatements.{cname} {o}"
    else:
        p = f"example : @S2bStatements.{cname} = @{o} := rfl"
    out.append(f"\nsection {sec}\n{vline(vars)}{b}\n{p}\nend {sec}\n")
C1_THMS = [("cst_mem_range_mapRH", "open Risch Risch.S2 Risch.FF Risch.TB Polynomial\nvariable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']", ""),
           ("isRegular_descendTo", "open Risch Risch.S2 Risch.FF Risch.TB Polynomial", ""),
           ("towerFreeOfVar_subOther", "open Risch Risch.S2 Risch.FF Risch.TB\nopen scoped Differential", ""),
           ("isPowQ_complete", "open Risch Risch.FF Risch.TB", ""),
           ("irrCheck_sound", "open Risch Risch.FF Risch.TB MvPolynomial\nvariable {m : ℕ}", ""),
           ("not_anyConst_of_constExt", "open Risch\nopen scoped Differential", ""),
           ("ranRel_notElementary_sound", VREL + "\nopen Polynomial", "")]
C1_PROOF = {"not_anyConst_of_constExt": "_root_.Risch.S2b.not_anyConst_of_constExt hconst hC Φ hΦ hgen hg"}
for name, vars, uv in C1_THMS:
    s = stmt(skc1, name)
    sec = f"T_{name}"
    pf = (C1_PROOF[name] if name in C1_PROOF else
          f"by\n  first | (apply _root_.Risch.S2b.{name} <;> assumption) | exact _root_.Risch.S2b.{name}")
    out.append(f"\nsection {sec}\n{vline(vars)}{s} :=\n  {pf}\n"
               f"example : type_of% @S2bStatements.{name}{uv} = type_of% @_root_.Risch.S2b.{name}{uv} := rfl\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.{name}\nend {sec}\n")
# stage S2b-C2 (the lead, 2026-12-03): C-D3 `integrateE` (with decisions (a) and (1)), C-D15/C-D15′, C-D17
# (without `ptDyn`), C-D6 `S2bIn`, C-D8a `ExpSound` moved verbatim to Risch/S2b/IntegrateE.lean, pinned from
# the repository; the theorems in their signed text (SignedC2.lean)
VIE = VREL + "\nuniverse v\nvariable {k : ℕ}"
C2_DEFS = [("IntegrateE", kw, n, n + "_C", VIE, "rfl", "Risch.S2b." + n) for kw, n in [
    ("def", "zeroLogs"), ("abbrev", "ZeroRebuild"), ("def", "zrNone"), ("abbrev", "PtProp"),
    ("def", "ptNone"), ("def", "ptFuel"), ("def", "ledgerFreeAt"), ("def", "freeE"),
    ("def", "integrateE"), ("def", "S2bIn"), ("def", "ExpSound")]] + [
    ("Conservative", "def", n, n.replace(".", "_") + "_C", VIE, "rfl", "Risch.S2b." + n)
    for n in ["kindN", "ResultE.kind"]]
out.append("\n/-! Stage S2b-C2: C-D3, C-D15, C-D15′, C-D17 (without `ptDyn`), C-D6, C-D8a (moved verbatim from "
           "the v3.4 draft, with decisions (a) and (1) in `integrateE`), pinned from the repository. -/\n")
for f, kw, name, cname, vars, pin, o in C2_DEFS:
    b = block(src[f], kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    sec = f"D_{cname}"
    pre = "open Risch.Analytic in\n" if name == "ExpSound" else ""
    p = f"example : @S2bStatements.{cname} = @{o} := rfl"
    out.append(f"\nsection {sec}\n{vline(vars)}{pre}{b}\n{p}\nend {sec}\n")
VTB = "open Risch Risch.FF Risch.TB Risch.TB.LocalSpecF"
C2_THMS = [("last_zero_of_not_span", "Risch.TB", VTB + "\nvariable {V : Type} [Field V] [CharZero V]"),
           ("outSpanAt_sound", "Risch.TB", VTB), ("indep_of_prefixes", "Risch.TB", VTB)] + [
           (n, "Risch.S2b", VIE + ("\nopen Risch.Analytic" if n == "hyp_real" else "")) for n in
           ["ledgerFreeAt_sound", "freeE_sound", "relRoute_hasW", "runCert_hasW", "hyp_real", "integrateE_sound",
            "integrateE_conservative", "ranRel_integral_sound", "integrateE_conservative_builder"]]
C2_PROOF = {"last_zero_of_not_span": "_root_.Risch.TB.last_zero_of_not_span n g hg m hm"}
for name, ns, vars in C2_THMS:
    s = stmt(skc2, name)
    sec = f"T_{name}"
    pf = C2_PROOF.get(name, f"by\n  first | (apply _root_.{ns}.{name} <;> assumption) | exact _root_.{ns}.{name}")
    # `#same_type` identifies universe parameters in order (`indep_of_prefixes` is `Type*`-polymorphic)
    out.append(f"\nsection {sec}\n{vline(vars)}{s} :=\n  {pf}\n"
               f"#same_type S2bStatements.{name} _root_.{ns}.{name}\n"
               f"#same_binders S2bStatements.{name} {ns}.{name}\nend {sec}\n")
# stage S2b-P1 (the lead, 2026-12-07): `expArgHasLog` and C-D14 `S2bInR` (v4 since known debt 27's steps
# 3–4, the lead 2026-12-09: the two exp narrowings and their predicates removed) in Risch/S2b/IntegrateE.lean, C-D17d `ptDyn` moved
# verbatim to Risch/S2b/PtDyn.lean, pinned from the repository; C-S9c's lawful form and C-S9d in their
# signed text (SignedP1.lean). C-S9c itself is pinned by Test/Adr55Statements.lean.
P1_DEFS = [("IntegrateE", "def", n, n + "_C", VIE, "Risch.S2b." + n)
           for n in ["expArgHasLog", "S2bInR"]] + [
          ("PtDyn", "def", "ptDyn", "ptDyn_C", VIE + "\nopen Risch.TB.FQOps", "Risch.S2b.ptDyn")]
out.append("\n/-! Stage S2b-P1: `expArgHasLog`, C-D14 `S2bInR` (v4, widened), C-D17d "
           "`ptDyn`, pinned from the repository. -/\n")
for f, kw, name, cname, vars, o in P1_DEFS:
    b = block(src[f], kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    sec = f"D_{cname}"
    p = f"example : @S2bStatements.{cname} = @{o} := rfl"
    out.append(f"\nsection {sec}\n{vline(vars)}{b}\n{p}\nend {sec}\n")
VP1 = VIE + "\nopen Risch.TB.FQOps"
for name in ["exists_decPt_lawful", "freeE_complete"]:
    s_ = stmt(skp1, name)
    sec = f"T_{name}"
    pf = f"by\n  first | (apply _root_.Risch.S2b.{name} <;> assumption) | exact _root_.Risch.S2b.{name}"
    out.append(f"\nsection {sec}\n{vline(VP1)}{s_} :=\n  {pf}\n"
               f"#same_type S2bStatements.{name} _root_.Risch.S2b.{name}\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.{name}\nend {sec}\n")
# stage S2b-P2 (the lead, 2026-12-07): the witness-certificate lemma and the free-ledger lemma in their
# signed text (SignedP2.lean).
VP2 = (VIE + "\nopen Risch.TB.W0 Risch.TB.L5 Risch.TB.R3 Risch.TB.AI Risch.Analytic"
       "\nopen scoped Differential")
out.append("\n/-! Stage S2b-P2: `buildFQ_noW`, `buildFQ_ledgerFree` (signed text; the latter widened at known "
           "debt 27's steps 3–4). -/\n")
for name in ["buildFQ_noW", "buildFQ_ledgerFree"]:
    s_ = stmt(skd27 if name == "buildFQ_ledgerFree" else skp2, name)
    sec = f"T_{name}"
    pf = f"by\n  first | (apply _root_.Risch.S2b.{name} <;> assumption) | exact _root_.Risch.S2b.{name}"
    out.append(f"\nsection {sec}\n{vline(VP2)}{s_} :=\n  {pf}\n"
               f"#same_type S2bStatements.{name} _root_.Risch.S2b.{name}\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.{name}\nend {sec}\n")
# stage S2b-P3 (the lead, 2026-12-07): C-D5, C-D7, C-D8, C-D13 `relDyn`, C-D15″ `zrDyn` (signed
# placeholder bodies) and C-D3′ `runE` (amended, signed off 2026-12-07) moved to
# Risch/S2b/CompleteOn.lean, pinned from the repository; C-S2 in its signed text (SignedP3.lean).
src["CompleteOn"] = open(f"{W}/Risch/S2b/CompleteOn.lean").read()
P3_DEFS = [("def", "ResultE.Decided", "rfl"), ("def", "RefuseE.Meaning", "rfl"),
           ("structure", "ExpCompleteOn", "ind"), ("def", "relDyn", "rfl"), ("def", "zrDyn", "rfl"),
           ("abbrev", "runE", "rfl")]
out.append("\n/-! Stage S2b-P3: C-D5, C-D7, C-D8, C-D13, C-D15″, C-D3′ (amended), pinned from the "
           "repository; C-S2 (signed text). -/\n")
VP3 = VIE + "\nopen Risch.Roots"
for kw, name, pin in P3_DEFS:
    cname = name.replace(".", "_") + "_C"
    b = block(src["CompleteOn"], kw, name)
    b = b.replace(f"{kw} {name}", f"{kw} {cname}", 1)
    sec = f"D_{cname}"
    p = (f"#same_inductive S2bStatements.{cname} Risch.S2b.{name}" if pin == "ind"
         else f"example : @S2bStatements.{cname} = @Risch.S2b.{name} := rfl")
    out.append(f"\nsection {sec}\n{vline(VP3)}{b}\n{p}\nend {sec}\n")
for name in ["integrateE_completeOn"]:
    s_ = stmt(skp3, name)
    sec = f"T_{name}"
    pf = f"by\n  first | (apply _root_.Risch.S2b.{name} <;> assumption) | exact _root_.Risch.S2b.{name}"
    out.append(f"\nsection {sec}\n{vline(VP3)}{s_} :=\n  {pf}\n"
               f"#same_type S2bStatements.{name} _root_.Risch.S2b.{name}\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.{name}\nend {sec}\n")
# stage S2b-S (2026-12-08): the draft's last proved statements moved to Risch/S2b/Final.lean, pinned in
# their signed text (SignedS.lean)
out.append("\n/-! Stage S2b-S: C-S6 `expLog_eq_one`, `exists_lawfulRep`, `isK₀LogForm_logDeriv`, "
           "`isK₀LogForm_deriv` (signed text). -/\n")
VS = (VIE + "\nopen Risch.QLog")
for name, vars_ in [("expLog_eq_one", VS), ("exists_lawfulRep", VS),
                    ("isK₀LogForm_logDeriv", VS + "\nvariable {K₀ : Type} [Field K₀] {k' : Type} [Field k'] [Differential k']"),
                    ("isK₀LogForm_deriv", VS + "\nvariable {K₀ : Type} [Field K₀] {k' : Type} [Field k'] [Differential k']")]:
    s_ = stmt(sks, name)
    sec = f"T_{name}"
    pf = f"by\n  first | (apply _root_.Risch.S2b.{name} <;> assumption) | exact _root_.Risch.S2b.{name}"
    out.append(f"\nsection {sec}\n{vline(vars_)}{s_} :=\n  {pf}\n"
               f"#same_type S2bStatements.{name} _root_.Risch.S2b.{name}\n"
               f"#same_binders S2bStatements.{name} Risch.S2b.{name}\nend {sec}\n")
# stage S2b-S (the lead, 2026-12-08; pre-approved on condition): `ptDyn` and `runE` are computable
# (their `noncomputable` markers removed). The pin: definitions that use them, which compile only while
# both are computable (Lean rejects a computable `def` that uses a noncomputable one).
out.append("\n/-! Stage S2b-S: `ptDyn` and `runE` are computable (markers removed, 2026-12-08). -/\n")
out.append(f"\nsection Exec\n{vline(VP3)}/-- `ptDyn` is computable. -/\n"
           "def ptDyn_exec : PtProp := Risch.S2b.ptDyn\n"
           "/-- `runE` is computable. -/\n"
           "def runE_exec (B : TowerBuilderFQ k) (rep : FQRep) (kummer : Bool) :\n"
           "    (e₀ : ExprK (FQ k)) → ResultE rep e₀ :=\n"
           "  Risch.S2b.runE B rep kummer\nend Exec\n")
out.append("\nend S2bStatements\n")
OUT = sys.argv[1] if len(sys.argv) > 1 else W + "/Test/S2bStatements.lean"
open(OUT, "w").write("".join(out))
print("written", sum(o.count("\n") for o in out), "lines")
