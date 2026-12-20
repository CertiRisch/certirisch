"""Negative control for Test/Adr55Statements.lean (run: python3 scripts/test_adr55_statements.py).

`Test/Adr55Statements.lean` restates ADR 0055's signed-off stage-1 statements (TB-S0a, TB-S0b, TB-S1,
TB-S2a, TB-S2, TB-S3–TB-S5, TB-S10a, TB-S10, TB-S11 as restated, the guard) and stage 2a's (TB-S7,
TB-S12b, TB-S12c; TB-S12a and TB-S12 as restated; the new pin `buildFQ_ne_internal`), stage 2b-ii-a's
new pin `buildFQ_undefined`, stage 2b-ii-a′'s TB-S6 and TB-S8a, stage 2b-ii-b's TB-S8, ADR 0063 step 2's
S2-S5a/b and step 4.2's S4-S7, S4-S1a, S4-S1b (frozen as `STEP2`, `STEP4`), each proved
by the repository theorem of the same name with `#same_type` and `#same_binders` (no stated
propositions remain); pins TB-S9's definition `towerBuilderFQ` in the draft's text by `rfl` against the
repository's; and pins every definition,
structure and inductive of `Risch/TB/{Check,Builder,Point,Interface}.lean` (copies equal to the
repository's: `rfl`, the equation lemmas, `#same_inductive`, the field defaults). This script shows the
check has teeth (CLAUDE.md rules 9, 9b), in four parts:

1. **Perturbed copies must fail to compile**: weaker or other statements, a dropped hypothesis, a
   binder kind (only `#same_binders` catches it), TB-S11 in its pre-restatement text, and a change to
   each kind of definition pin, among them the checks the stage-1 amendments added (the exact-flag
   check, the evenness of absolute coefficients, the ledger over `K₀`, the shift witnesses), stage
   2a's (the positivity witness, the `"repeat"` refusal, the fallback `pickC`), the flag's meanings
   (TB-D7), a structure's field and default, an inductive's constructor; and stage 2a's theorems
   weakened, in their signed-off text where they were restated, or with a binder kind changed.
2. **The text checks.** The theorem copies must be the signed-off draft's text
   (the 0055-draft/signed draft's texts, frozen below as `SIGNED`; TB-S11, TB-S12a and TB-S12 the
   restated texts, `RESTATED`; `buildFQ_ne_internal` the new text, `NEW`), and each stage-2b proposition `<name>_P` must be `∀ binders, conclusion` of the draft's theorem, whitespace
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
SCRATCH = Path(os.path.expanduser("~/scratch"))

STAGE1 = ["liftPair_resp", "liftFn_hom", "LvlK.mapF_hom", "npowBGo_eq", "npowB_eq", "zpowB_eq",
          "repOfC_sound", "walk_specialize", "repOfC_specialize", "integrateC_sound", "integrateC_viaP",
          "buildC_checked", "logIndepFQ_sound", "ledgerFreeB_sound", "ledgerFree_values", "cS_div",
          "cS_real", "exists_algIndep_reals", "exists_realK", "x_in_class", "builder_builds_x"]
# stage 2a's proved statements (theorems here; the lead, 2026-11-27/28)
STAGE2A = ["absorbed_nonvacuous", "charged_le", "reached_charged_kinds", "loopStep_fresh",
           "fuelOf_sufficient", "buildFQ_ne_internal", "buildFQ_undefined",
           # stage 2b-ii-a′ (TB-S6, the draft's text; the lead, 2026-11-29) and TB-S8a (the lead, 2026-11-29)
           "buildFQ_refused_meaning", "sfIn_towerSF",
           # stage 2b-ii-b (TB-S8, the draft's text; the lead, 2026-11-29)
           "buildFQ_complete",
           # amendment S′ (C-S9c, ADR 0051 v3.3; its proof is S2b-P; the lead, 2026-12-01)
           "exists_decPt",
           # ADR 0063 step 2 (S2-S5a, S2-S5b; signed off 2026-12-10, option (A′))
           "noLedgerRun_noSymRun", "noLedgerB_spec",
           # ADR 0063 step 4.2 (S4-S7, S4-S1a, S4-S1b; signed off 2026-12-11)
           "noWitB_spec", "noWitRun_of_noLedgerRun", "ledgerIndep_of_noLedgerRun",
           # ADR 0063 step 4.3 (S4-S5; signed off 2026-12-11)
           "ledgerFree_of_indep", "ledgerIndep_iff",
           # ADR 0063 E3 (TB-S1′; signed off 2026-12-11, option (i))
           "repOfC_sound_κ"]
# stage 2b's, still stated propositions (TB-S8a moved to 2b by the lead, 2026-11-28)
STAGE2 = []  # no stated propositions left (TB-S8 proved in stage 2b-ii-b)
# TB-S9's definition, the signed-off draft's text (v5), frozen: pinned to the repository's by `rfl`
SIGNED_DEF = {"towerBuilderFQ": """def towerBuilderFQ (k : ℕ) : TowerBuilderFQ k where
  build := fun rep => buildFQ rep k
  checked := fun rep e₀ c h => buildC_checked (cfFQ rep k (nEL e₀)) e₀ c h
  complete := fun rep e₀ κ r hκ hdef hch hsf => buildFQ_complete rep k e₀ κ r hκ hdef hch hsf
  refused_meaning := fun rep e₀ why h => buildFQ_refused_meaning rep k e₀ why h
  ledger_free := fun rep e₀ _ _ hf => ledgerFreeB_sound rep k (nEL e₀) _ hf"""}
# The signed-off draft's statements (v5, signed off 2026-11-25), frozen here: the draft lives under
# the documentation tree, which no check may read (scripts/ci_local/docs_only.sh's tripwire)
SIGNED = {
    "liftPair_resp": "theorem liftPair_resp (j : ℕ) (x y : FQpair k) (h : (FQpair.setoid k).r x y) :\n    (FQpair.setoid (k + j)).r (liftPair j x) (liftPair j y)",
    "liftFn_hom": "theorem liftFn_hom (j : ℕ) :\n    liftFn (k := k) j 1 = 1 ∧ (∀ x y, liftFn (k := k) j (x * y) = liftFn j x * liftFn j y) ∧\n      liftFn (k := k) j 0 = 0 ∧ (∀ x y, liftFn (k := k) j (x + y) = liftFn j x + liftFn j y)",
    "LvlK.mapF_hom": "theorem LvlK.mapF_hom (φ : K →+* K') (n : ℕ) :\n    ∃ ψ : LvlK K n →+* LvlK K' n, ⇑ψ = LvlK.mapF φ n ∧ ψ (LvlK.x n) = LvlK.x n ∧\n      ∀ c, ψ (LvlK.cst n c) = LvlK.cst n (φ c)",
    "npowBGo_eq": "theorem npowBGo_eq {M : Type*} [Monoid M] :\n    ∀ (f : ℕ) (acc base : M) (n : ℕ), n < 2 ^ f → npowBGo f acc base n = acc * base ^ n",
    "npowB_eq": "theorem npowB_eq {M : Type*} [Monoid M] (b : M) (n : ℕ) : npowB b n = b ^ n",
    "zpowB_eq": "theorem zpowB_eq {G : Type*} [DivisionRing G] (b : G) (z : ℤ) : zpowB b z = b ^ z",
    "repOfC_sound": "theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)\n    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)\n    (hW : c.hasW = false) {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :\n    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧\n    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →\n      ∀ κ : K₀ →+* C, (∀ c₀, κ' (ι c₀) = κ c₀) → CertInA ι σ c o κ (σ.map κ') S →\n      LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →\n      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧\n        φ o.top = e.eval ((algebraMap C L).comp κ') S X",
    "walk_specialize": "theorem walk_specialize (ι : K₀ → K) (J : ℕ) (σ : List K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)\n    (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o) (hW : c.hasW = false)\n    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]\n    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)\n    (hX : X′ = 1) (hLD : LedgerDefined ι o.ledger κ S) (s : List C)\n    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)\n    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :\n    ∃ (R : Subring (LvlK K o.n)) (ψ' : R →+* L),\n      (∀ a (ha : a ∈ R), ∃ hD : o.T.D a ∈ R, ψ' ⟨_, hD⟩ = (ψ' ⟨a, ha⟩)′) ∧\n      ∀ p v, (p, v) ∈ o.vals → ∃ hv : v ∈ R,\n        ψ' ⟨v, hv⟩ = (e₀.subterms.getD p .x).eval ((algebraMap C L).comp κ) S X",
    "repOfC_specialize": "theorem repOfC_specialize (ι : K₀ → K) (ιh : K₀ →+* K) (hι : ⇑ιh = ι) (J : ℕ) (σ : List K)\n    (e₀ : ExprK K₀) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o)\n    (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))\n    (hW : c.hasW = false)\n    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]\n    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)\n    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)\n    (hLD : LedgerDefined ι o.ledger κ S) (s : List C)\n    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)\n    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :\n    IsRegularTowerK T₀ ∧ ∃ ρ : LvlK K₀ o.n →+* L, (∀ a, ρ (T₀.D a) = (ρ a)′) ∧\n      ρ (LvlK.x o.n) = X ∧ (∀ c, ρ (LvlK.cst o.n c) = algebraMap C L (κ c)) ∧\n      ρ top₀ = e₀.eval ((algebraMap C L).comp κ) S X",
    "integrateC_sound": "theorem integrateC_sound (R : RunC K₀ K) (ιh : K₀ →+* K) (hι : ⇑ιh = R.cf.ι) (e₀ : ExprK K₀)\n    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]\n    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)\n    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)\n    (hgen : IntermediateField.adjoin C\n      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)\n    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) (hyp : (integrateC R e₀).Hyp κ S) :\n    (integrateC R e₀).Holds κ S X",
    "integrateC_viaP": "theorem integrateC_viaP (R : RunC K₀ K) (e₀ : ExprK K₀) (c : RepCertK) (o : RepOutK K₀)\n    (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true) (r : RischResultK o.T o.top)\n    (hP : integrateP buildS e₀ = .ran c o h hL r) :\n    integrateC R e₀ = .viaP (.ran c o h hL r)",
    "buildC_checked": "theorem buildC_checked (cf : BCfg K₀ K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)\n    (h : buildC cf e₀ = .ok c) : ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o",
    "logIndepFQ_sound": "theorem logIndepFQ_sound (rep : FQRep) (k J : ℕ) (bs : List (FQ (k + J))) (κ : FQ (k + J))\n    (h : (FQOps.opsFQ rep k J).logIndep bs κ = true) :\n    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 → m = 0",
    "ledgerFreeB_sound": "theorem ledgerFreeB_sound (rep : FQRep) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))\n    (h : ledgerFreeB (cfFQ rep k J) Lg = true) : LedgerFree (symsFQ k J) Lg",
    "cS_div": "theorem cS_div (r : ℝ) (d : ℕ) (hd : 0 < d) : ∀ a ∈ (cS r).A, a / (d : M (r : ℂ)) ∈ (cS r).A",
    "cS_real": "theorem cS_real (r x : ℝ) : algebraMap ℂ (M (r : ℂ)) (x : ℂ) ∈ (cS r).A",
    "exists_algIndep_reals": "theorem exists_algIndep_reals (n : ℕ) : ∃ γ : Fin n → ℝ, AlgebraicIndependent ℚ γ",
    "exists_realK": "theorem exists_realK (k : ℕ) : ∃ κ : FQ k →+* ℂ, RealK κ",
    "x_in_class": "theorem x_in_class (k : ℕ) (κ : FQ k →+* ℂ) (r : ℝ) :\n    (ExprK.x : ExprK (FQ k)).Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧\n    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) (ExprK.x : ExprK (FQ k)) ∧\n    sfIn (ExprK.x : ExprK (FQ k)) = true",
    "builder_builds_x": "theorem builder_builds_x (k : ℕ) (T : TowerBuilderFQ k) (rep : FQRep) :\n    ∃ c, T.build rep .x = .ok c",
    "buildFQ_refused_meaning": "theorem buildFQ_refused_meaning (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)\n    (h : buildFQ rep k e₀ = .error why) : why.Meaning e₀",
    "absorbed_nonvacuous": "theorem absorbed_nonvacuous (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)\n    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hW : c.hasW = false)\n    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))\n    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ\n      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)\n    (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀)) :\n    LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ (cS r) ∧\n      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ (cS r) s ∧\n        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s (cS r)",
    "buildFQ_complete": "theorem buildFQ_complete (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)\n    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))\n    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true) : ∃ c, buildFQ rep k e₀ = .ok c",
    "sfIn_towerSF": "theorem sfIn_towerSF (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true)\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)\n    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))\n    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ\n      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) :\n    ∀ j : Fin o.n, ∃ w₀ : LvlK (FQ k) o.n, LvlK.mapF (cfFQ rep k (nEL e₀)).ι o.n w₀ = o.T.w j",
    "loopStep_fresh": "theorem loopStep_fresh (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true)\n    (rn rn' : BRun (FQ (k + nEL e₀))) (tw tw' : Bool) (b : BSt (FQ k) (FQ (k + nEL e₀)))\n    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn)\n    (hstep : loopStep (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms\n      rn tw = .inr (rn', tw', b)) :\n    ∃ new, new ≠ [] ∧ rn'.charged = rn.charged ++ new ∧ rn'.charged.Nodup",
    "charged_le": "theorem charged_le (e₀ : ExprK K₀) (rn : BRun K)\n    (hc : ∀ kp ∈ rn.charged, kp.2 < e₀.subterms.length ∧\n      (kp.1 = 2 → ∃ c, e₀.subterms.getD kp.2 .x = .log c) ∧\n      (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c))\n    (hnd : rn.charged.Nodup) : rn.charged.length ≤ 2 * nEL e₀",
    "reached_charged_kinds": "theorem reached_charged_kinds (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (rn : BRun (FQ (k + nEL e₀)))\n    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn) :\n    ∀ kp ∈ rn.charged, kp.2 < e₀.subterms.length ∧\n      (kp.1 = 2 → ∃ c, e₀.subterms.getD kp.2 .x = .log c) ∧\n      (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c)",
    "fuelOf_sufficient": "theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)\n    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))\n    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true) : buildFQ rep k e₀ ≠ .error (.outOfScope \"fuel\")",
}
# TB-S11 as restated (the lead, 2026-11-26: `Lg (b²)` for every log entry), frozen
RESTATED = {"ledgerFree_values": """theorem ledgerFree_values (ιh : K₀ →+* K) (σ : List K) (Lg : List (LedgerE K))
    (hF : LedgerFree σ Lg) {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (κ : K₀ →+* C) (S : ExpLog L) (hLD : LedgerDefined ιh Lg κ S) :
    (∀ bs₀ : List K₀, bs₀.map ιh = logBs Lg → ∀ r : Fin bs₀.length → ℚ,
      ∑ i, (r i : L) * S.Lg (algebraMap C L (κ (bs₀.get i)) ^ 2) = 0 → r = 0) ∧
    (∀ as₀ : List K₀, as₀.map ιh = expAs Lg → ∀ r : Fin as₀.length → ℚ,
      ∑ i, (r i : C) * κ (as₀.get i) = 0 → r = 0)""",
# TB-S12a and TB-S12 as restated (the lead, 2026-11-27, option 2), frozen; TB-S12a restated per
# epoch (known debt 27, the restart alternative, signed point 4; PROPOSED for sign-off 2026-12-09)
            "loopStep_fresh": """theorem loopStep_fresh (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (rn rn' : BRun (FQ (k + nEL e₀))) (tw tw' : Bool) (b : BSt (FQ k) (FQ (k + nEL e₀)))
    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn)
    (hstep : loopStep (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms
      rn tw = .inr (rn', tw', b)) :
    ∃ new, new ≠ [] ∧
      ((rn'.charged = rn.charged ++ new ∧ ∀ kp ∈ new, kp.1 = 1) ∨
        (rn'.charged = rn.charged.filter (·.1 ≠ 1) ++ new ∧ ∀ kp ∈ new, kp.1 ≠ 1)) ∧
      rn'.charged.Nodup""",
            "fuelOf_sufficient": """theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true) :
    buildFQ rep k e₀ ≠ .error (.outOfScope "fuel")"""}
# ADR 0063 step 2's texts (signed off 2026-12-10; widened by options (A) and (A′): `sfIn` or
# `NoLedgerRun`), frozen: S2-S1 (TB-S8), S2-S2 (TB-S8a), S2-S3 (TB-S12) amended in place, S2-S5a/b new
STEP2 = {"buildFQ_complete": """theorem buildFQ_complete (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : ∃ c, buildFQ rep k e₀ = .ok c""",
         "sfIn_towerSF": """theorem sfIn_towerSF (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) :
    ∀ j : Fin o.n, ∃ w₀ : LvlK (FQ k) o.n, LvlK.mapF (cfFQ rep k (nEL e₀)).ι o.n w₀ = o.T.w j""",
         "fuelOf_sufficient": """theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) :
    buildFQ rep k e₀ ≠ .error (.outOfScope "fuel")""",
         "noLedgerRun_noSymRun": """theorem noLedgerRun_noSymRun (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : NoSymRun (cfFQ rep k (nEL e₀)) e₀""",
         "noLedgerB_spec": """theorem noLedgerB_spec (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true) : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀"""}
# ADR 0063 step 4's texts (signed off 2026-12-11, `0063-draft/Step4Draft.lean`), frozen: the ones
# proved at stage 4.2 (S4-S7, S4-S1a, S4-S1b), and stage 4.4's S4-S3 (TB-S6 amended: the meaning takes the run's
# configuration; SIGNED keeps ADR 0055's v5 text)
STEP4 = {"buildFQ_refused_meaning": "theorem buildFQ_refused_meaning (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)\n    (h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why",
         "noWitB_spec": """theorem noWitB_spec {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : noWitB cf e₀ = true) : NoWitRun cf e₀""",
         "noWitRun_of_noLedgerRun": """theorem noWitRun_of_noLedgerRun {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) : NoWitRun cf e₀""",
         "ledgerIndep_of_noLedgerRun": """theorem ledgerIndep_of_noLedgerRun {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) (κ : K₀ →+* ℂ) (r : ℝ) :
    LedgerIndep cf e₀ κ r""",
         # stage 4.3: S4-S2 (TB-S8, amended in place), S4-S2b (TB-S12, amended in place), S4-S5 (new)
         "buildFQ_complete": """theorem buildFQ_complete (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨
      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :
    ∃ c, buildFQ rep k e₀ = .ok c""",
         "fuelOf_sufficient": """theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoWitRun (cfFQ rep k (nEL e₀)) e₀) :
    buildFQ rep k e₀ ≠ .error (.outOfScope "fuel")""",
         "ledgerFree_of_indep": """theorem ledgerFree_of_indep (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger""",
         "ledgerIndep_iff": """theorem ledgerIndep_iff (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ)
    (r : ℝ) (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) :
    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r ↔ IndepRun (cfFQ rep k (nEL e₀)) e₀ κ r""",
         "repOfC_sound_κ": """theorem repOfC_sound_κ (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)
    (hW : c.hasW = false) {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :
    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
      CertInAκ σ c o κ' S →
      LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧
        φ o.top = e.eval ((algebraMap C L).comp κ') S X"""}
# new statements (stage 2a; for the trust-base sign-off), frozen
NEW = {"buildFQ_ne_internal": """theorem buildFQ_ne_internal (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (m : String) :
    buildFQ rep k e₀ ≠ .error (.internal m)""",
# new statement (stage 2b-ii-a, TB-S6's undefined clause; for the trust-base sign-off), frozen
       "buildFQ_undefined": """theorem buildFQ_undefined (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : buildFQ rep k e₀ = .error .undefined) : ¬ ValidC e₀""",
# new statement (amendment S′: C-S9c, ADR 0051 v3.3 R-2; for the trust-base sign-off), frozen
       "exists_decPt": """theorem exists_decPt (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (FQOps.rep? rep b).isSome) :
    ∃ n, FQOps.decEntry rep (FQOps.ptEnum n) bs κ = true"""}

# (name, old, new, why it must fail): compiled, must not compile
PERTURB = [
    ("TB-S1 repOfC_sound without hd (the descent's soundness is not TB-S1's)",
     "theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)\n    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)\n",
     "theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)\n    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o)\n",
     "a hypothesis dropped"),
    ("ADR 0063 E3 TB-S1′ repOfC_sound_κ without hd",
     "theorem repOfC_sound_κ (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)\n    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)\n",
     "theorem repOfC_sound_κ (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)\n    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o)\n",
     "a hypothesis dropped"),
    ("ADR 0063 E3 TB-S1′ repOfC_sound_κ without LedgerConsistent (stronger)",
     "      CertInAκ σ c o κ' S →\n      LedgerConsistent σ o.ledger κ' S → e.Defined",
     "      CertInAκ σ c o κ' S →\n      e.Defined",
     "a hypothesis dropped"),
    ("TB-S1 repOfC_sound with C L explicit",
     "theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)\n    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)\n"
     "    (hW : c.hasW = false) {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :\n"
     "    IsRegularTowerK o.T",
     "theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)\n    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)\n"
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
     " ∧\n    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)\n\nexample : @Adr55Check.Interface.CertInA_C",
     "\n\nexample : @Adr55Check.Interface.CertInA_C",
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
     "  (List.range bs.length).all (fun i => cf.ops.logIndep (bs.take i) (bs.getD i 0)) &&\n", "  true &&\n",
     "another definition"),
    ("TB-D8 expVecs without the coprimality check",
     "  let cop := ps.all (· > 1) && decide (ps.Pairwise Nat.Coprime)\n", "  let cop := true\n",
     "another definition (decision 2's check)"),
    ("amendment S: searchPt without the relation test",
     "    if indepAt rep (ptEnum n) bs κ || (relAt rep (ptEnum n) bs κ).isSome then some (ptEnum n)\n",
     "    if indepAt rep (ptEnum n) bs κ then some (ptEnum n)\n",
     "another definition (the search's stop condition)"),
    ("amendment S: pointsFor without the fixed points",
     "  points ++ (searchPt rep bs κ).toList\n", "  (searchPt rep bs κ).toList\n",
     "another definition (the fixed points dropped)"),
    ("amendment F: expVecs' coprime-base fuel a count again (R-1)",
     "  let ps := cbase (Nat.log 2 ns.prod + 1) ns\n", "  let ps := cbase (8 * ns.length * ns.length + 8) ns\n",
     "another definition (the fuel bounded by the count, not the size)"),
    ("amendment F: the lazy logIndep without the searched point (R-7)",
     "    (searchPt rep bs κ).any fun pt => indepAt rep pt bs κ\n", "    false\n",
     "another definition (the search dropped from logIndep)"),
    ("amendment S′: searchPt without its first stage (amendment S's fuel-64 whole-list search; V-1)",
     "  ((List.range searchFuel).findSome? fun n =>\n"
     "    if indepAt rep (ptEnum n) bs κ || (relAt rep (ptEnum n) bs κ).isSome then some (ptEnum n)\n"
     "    else none).orElse fun _ =>\n", "",
     "another definition (form (a)'s first stage dropped: amendment S's certifications lost)"),
    ("amendment S′: searchPt without its second stage (amendment S again)",
     "  if h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome then\n"
     "    some (decPt rep bs κ h)\n  else none\n", "  none\n",
     "another definition (the Nat.find stage dropped)"),
    ("amendment S″: decPt without the decEntry test (the first nonzero point taken)",
     "  match (List.range nzFuel).find? (fun j => decEntry rep (nzPt k j) bs κ) with\n",
     "  match (List.range nzFuel).find? (fun _ => true) with\n",
     "another definition (an undecided point chosen)"),
    ("amendment S″: decPt without its nonzero stage (amendment S′ again)",
     "  match (List.range nzFuel).find? (fun j => decEntry rep (nzPt k j) bs κ) with\n"
     "  | some j => nzPt k j\n  | none => ptEnum (Nat.find (exists_decPt rep bs κ h))\n",
     "  ptEnum (Nat.find (exists_decPt rep bs κ h))\n",
     "another definition (the nonzero stage dropped)"),
    ("amendment S″: nzPt with a zero coordinate",
     "  fun i => if i ≤ k then (if j % 2 = 0 then 1 else -1) * ((ps.getD ((k + 1) * j + i) 2 : ℕ) : ℚ)\n",
     "  fun i => if i < k then (if j % 2 = 0 then 1 else -1) * ((ps.getD ((k + 1) * j + i) 2 : ℕ) : ℚ)\n",
     "another definition (coordinate k left 0)"),
    ("amendment S″: nzFuel 0",
     "def nzFuel_C : ℕ := 16\n", "def nzFuel_C : ℕ := 0\n",
     "another definition (the stage never tried)"),
    ("amendment S′: decEntry without relAt",
     "  outSpanAt rep pt bs κ || (relAt rep pt bs κ).isSome\n", "  outSpanAt rep pt bs κ\n",
     "another definition (a dependent entry never decided)"),
    ("amendment S′: decEntry with the whole-list indepAt (ADR 0051 v3.1's decAt)",
     "  outSpanAt rep pt bs κ || (relAt rep pt bs κ).isSome\n", "  indepAt rep pt bs κ || (relAt rep pt bs κ).isSome\n",
     "another definition (a dependent prefix blocks later entries)"),
    ("amendment S′: outSpanAt without the span test",
     "      (spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)).isNone\n",
     "      true\n",
     "another definition (every defined point certifies)"),
    ("amendment S′: exists_decPt without the representative check",
     "    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (FQOps.rep? rep b).isSome) :\n",
     "    (h : ∀ b ∈ bs ++ [κ], b ≠ 0) :\n",
     "another statement (a hypothesis weakened)"),
    ("debt 27 step 1: RebaseLawful without injectivity",
     "  /-- and injective -/\n  inj : ∀ j d, Function.Injective (cf.ops.rebase j d)\n", "",
     "another definition (a non-injective re-basing accepted)"),
    ("debt 27 step 1: RebaseLawful without fixing ι's image",
     "  /-- the image of `ι` is fixed -/\n  fixι : ∀ j d (x : K₀), j < cf.σ.length → cf.ops.rebase j d (cf.ι x) = cf.ι x\n", "",
     "another definition (the base field may move)"),
    ("debt 27 step 1: opsFQ re-basing the wrong parameter",
     "  rebase j d x := if h : k + 1 + j < k + J + 1 then FQ.rebase ⟨k + 1 + j, h⟩ d x else x\n",
     "  rebase j d x := if h : k + j < k + J + 1 then FQ.rebase ⟨k + j, h⟩ d x else x\n",
     "another definition (the symbol's index shifted)"),
    ("debt 27 step 1: ConstOps' rebase default not the identity",
     "  rebase : ℕ → ℕ → K → K := fun _ _ x => x\n", "  rebase : ℕ → ℕ → K → K := fun _ _ x => ((splitSym [] x).map Prod.fst).getD x\n",
     "another definition"),
    ("TB-D8 cfFQ with the symbols reversed",
     "  ⟨FQL.liftFn J, J, symsFQ k J, FQOps.opsFQ rep k J⟩", "  ⟨FQL.liftFn J, J, (symsFQ k J).reverse, FQOps.opsFQ rep k J⟩",
     "another definition"),
    ("ADR 0063 E3 CertInAκ without the exponents (shifts only)",
     "  (∀ y ∈ o.sh ++ o.ledger.map (·.a σ), algebraMap C L (κ' y) ∈ S.A) ∧\n    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)\n\nexample : @Adr55Check.Interface.CertInAκ_C",
     "  (∀ y ∈ o.sh, algebraMap C L (κ' y) ∈ S.A) ∧\n    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)\n\nexample : @Adr55Check.Interface.CertInAκ_C",
     "another definition"),
    ("ADR 0063 E3 CertInAκ without the division clause",
     "  (∀ y ∈ o.sh ++ o.ledger.map (·.a σ), algebraMap C L (κ' y) ∈ S.A) ∧\n    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)\n\nexample : @Adr55Check.Interface.CertInAκ_C",
     "  (∀ y ∈ o.sh ++ o.ledger.map (·.a σ), algebraMap C L (κ' y) ∈ S.A) ∧ True\n\nexample : @Adr55Check.Interface.CertInAκ_C",
     "another definition"),
    ("TB-D8 RefuseC.Meaning: internal meaning anything",
     "  | .internal _ => False\n", "  | .internal _ => True\n", "another definition (TB-S6's internal clause)"),
    ("ADR 0063 S4-D6 RefuseC.Meaning's rootOverLog without step 4's class (v6's unconditional claim)",
     "      (sfIn e₀ = true ∨ NoLedgerRun cf e₀ ∨ (NoWitRun cf e₀ ∧ LedgerIndep cf e₀ κ r)) →\n      ¬ ChainTrans",
     "      ¬ ChainTrans",
     "another definition (stronger: false on ledger runs whose constants are dependent)"),
    ("ADR 0063 S4-D6 RefuseC.Meaning's rootOverLog without the independence (NoWitRun alone)",
     "      (sfIn e₀ = true ∨ NoLedgerRun cf e₀ ∨ (NoWitRun cf e₀ ∧ LedgerIndep cf e₀ κ r)) →\n      ¬ ChainTrans",
     "      (sfIn e₀ = true ∨ NoLedgerRun cf e₀ ∨ NoWitRun cf e₀) →\n      ¬ ChainTrans",
     "another definition (stronger)"),
    ("ADR 0063 S4-D6 RefuseC.Meaning's rootOverLog vacuous (the class hypothesis False)",
     "      (sfIn e₀ = true ∨ NoLedgerRun cf e₀ ∨ (NoWitRun cf e₀ ∧ LedgerIndep cf e₀ κ r)) →\n      ¬ ChainTrans",
     "      False →\n      ¬ ChainTrans",
     "another definition (weaker: claims nothing)"),
    ("ADR 0063 S4-D6 RefuseC.Meaning's rootOverLog with the empty-ledger disjunct only",
     "      (sfIn e₀ = true ∨ NoLedgerRun cf e₀ ∨ (NoWitRun cf e₀ ∧ LedgerIndep cf e₀ κ r)) →\n      ¬ ChainTrans",
     "      (sfIn e₀ = true ∨ NoLedgerRun cf e₀) →\n      ¬ ChainTrans",
     "another definition (weaker: step 3's class)"),
    ("TB-D8 TowerBuilderFQ with an escape in complete",
     "    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) →\n    ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) →\n    (∃ c, build rep e₀ = .ok c) ∨ True\n  refused_meaning",
     "another structure (re-review H-A's escape)"),
    ("ADR 0063 S2-S6 TowerBuilderFQ.complete on sfIn only (the widening undone)",
     "    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) →\n    ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "    sfIn e₀ = true → ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "another structure (ADR 0055's field, before S2-S6)"),
    ("ADR 0063 S2-S6 TowerBuilderFQ.complete on NoSymRun (insufficient, §9.6)",
     "    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) →\n    ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "    (sfIn e₀ = true ∨ NoSymRun (cfFQ rep k (nEL e₀)) e₀) → ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "another structure (the class the lead rejected, 2026-12-10)"),
    ("ADR 0063 S2-D2c NoLedgerRun without the witness conjunct (option (A′) undone)",
     "    (BR.st (bpass cf rn sub sub0 [] [] (some []))).L = [] ∧\n    (BR.st (bpass cf rn sub sub0 [] [] (some []))).anns.all\n      (fun pa => match pa.2 with | .genW .. => false | _ => true) = true\n\nexample : @Adr55Check.Interface.NoLedgerRun_C",
     "    (BR.st (bpass cf rn sub sub0 [] [] (some []))).L = []\n\nexample : @Adr55Check.Interface.NoLedgerRun_C",
     "another definition (witness generators admitted)"),
    ("ADR 0063 S2-D2c NoLedgerRun on the first pass only",
     "  ∀ rn, Reached cf sub sub0 rn →\n    (BR.st (bpass cf rn sub sub0 [] [] (some []))).L = [] ∧",
     "  ∀ rn, rn = {} →\n    (BR.st (bpass cf rn sub sub0 [] [] (some []))).L = [] ∧",
     "another definition (restarted passes not covered)"),
    ("ADR 0063 S2-D2a SymFreeSt vacuous",
     "  ∀ j : Fin b.s.n, ∃ w₀ : LvlK K₀ b.s.n, LvlK.mapF cf.ι b.s.n w₀ = b.s.T.w j\n",
     "  ∀ j : Fin b.s.n, ∃ w₀ : LvlK K₀ b.s.n, True\n",
     "another definition"),
    ("ADR 0063 BR.st reading another state",
     "  | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b\n\nexample : @Adr55Check.Builder.BR.st_C",
     "  | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => { b with L := [] }\n\nexample : @Adr55Check.Builder.BR.st_C",
     "another definition (the ledger forgotten: every run would pass NoLedgerRun)"),
    # ADR 0063 step 4.2 (signed off 2026-12-11): the definitions
    ("ADR 0063 S4-D1h LedgerIndep without its consistency clause",
     "  ∃ s : ℕ → ℂ, AlgebraicIndependent κ.fieldRange (fun i : usedSyms cf e₀ => s i) ∧\n",
     "  ∃ s : ℕ → ℂ, AlgebraicIndependent κ.fieldRange (fun i : usedSyms cf e₀ => s i) ∨\n",
     "another definition (the values need not be the ledger's constants)"),
    ("ADR 0063 S4-D1h LedgerIndep over ⊥ instead of κ(FQ k)",
     "  ∃ s : ℕ → ℂ, AlgebraicIndependent κ.fieldRange (fun i : usedSyms cf e₀ => s i) ∧\n",
     "  ∃ s : ℕ → ℂ, AlgebraicIndependent (⊥ : Subfield ℂ) (fun i : usedSyms cf e₀ => s i) ∧\n",
     "another definition (I6 at κ c₀ = log 2: independent over ℚ, not over κ(FQ k))"),
    ("ADR 0063 S4-D1h LedgerIndep with the readings not extending κ",
     "    ∀ κ' : K →+* ℂ, (∀ c₀, κ' (cf.ι c₀) = κ c₀) → (∀ i ∈ usedSyms cf e₀, κ' (cf.σ.getD i 0) = s i) →\n",
     "    ∀ κ' : K →+* ℂ, (∀ i ∈ usedSyms cf e₀, κ' (cf.σ.getD i 0) = s i) →\n",
     "another definition"),
    ("ADR 0063 S4-D1 IndepRun with κ' not extending κ",
     "  ∃ κ' : K →+* ℂ, (∀ c₀, κ' (cf.ι c₀) = κ c₀) ∧\n    ∀ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn →\n      LedgerConsistent cf.σ\n        (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L κ'\n        (Risch.Analytic.cS r)\n\nexample : @Adr55Check.Interface.IndepRun_C",
     "  ∃ κ' : K →+* ℂ,\n    ∀ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn →\n      LedgerConsistent cf.σ\n        (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L κ'\n        (Risch.Analytic.cS r)\n\nexample : @Adr55Check.Interface.IndepRun_C",
     "another definition (the ledger read at other parameter values)"),
    ("ADR 0063 usedSyms empty",
     "      ent.idx = i}\n\nexample : @Adr55Check.Interface.usedSyms_C",
     "      ent.idx = i ∧ False}\n\nexample : @Adr55Check.Interface.usedSyms_C",
     "another definition (the independence condition vacuous)"),
    ("ADR 0063 LedgerE.idx constant",
     "  | .logK i .. | .expK i _ => i\n\nexample : @Adr55Check.Check.LedgerE.idx_C",
     "  | .logK i .. | .expK i _ => 0\n\nexample : @Adr55Check.Check.LedgerE.idx_C",
     "another definition (every entry read as symbol 0)"),
    ("ADR 0063 S4-D2 NoWitRun admitting a witness generator",
     "      (fun pa => match pa.2 with | .genW .. => false | _ => true) = true\n\nexample : @Adr55Check.Interface.NoWitRun_C",
     "      (fun pa => match pa.2 with | .genW .. => true | _ => true) = true\n\nexample : @Adr55Check.Interface.NoWitRun_C",
     "another definition (witness generators admitted: the notFree ADR's)"),
    ("ADR 0063 S4-D2 NoWitRun on the first pass only",
     "  ∀ rn, Reached cf sub sub0 rn →\n    (BR.st (bpass cf rn sub sub0 [] [] (some []))).anns.all",
     "  ∀ rn, rn = {} →\n    (BR.st (bpass cf rn sub sub0 [] [] (some []))).anns.all",
     "another definition (restarted passes not covered)"),
    ("ADR 0063 S4-D2c noWitGo true when the fuel runs out",
     "  | 0, _, _ => false\n  | f + 1, rn, tw =>\n    (let b := match bpass cf rn sub sub0 [] [] (some []) with\n      | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b\n     !(b.anns",
     "  | 0, _, _ => true\n  | f + 1, rn, tw =>\n    (let b := match bpass cf rn sub sub0 [] [] (some []) with\n      | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b\n     !(b.anns",
     "another definition (an unfinished chain accepted)"),
    ("ADR 0063 S4-D2c noWitGo accepting a witness generator",
     "     !(b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false)) &&\n    (match loopStep cf sub sub0 rn tw with\n      | .inl _ => true\n      | .inr (rn', tw', _) => noWitGo",
     "     !(b.anns.any fun pa => match pa.2 with | .genW .. => false | _ => false)) &&\n    (match loopStep cf sub sub0 rn tw with\n      | .inl _ => true\n      | .inr (rn', tw', _) => noWitGo",
     "another definition (the check accepts everything that ends)"),
    ("ADR 0063 S4-D4 InTransClassI without the independence",
     "    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ ∧\n    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r\n",
     "    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀\n",
     "another definition (InTransClass: notElementary claimed at dependent constants)"),
    ("ADR 0063 S4-D4 InTransClassI with the independence at another κ",
     "def InTransClassI_C {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=\n  ∃ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ ∧\n    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧\n    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ ∧\n    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r\n",
     "def InTransClassI_C {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=\n  ∃ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ ∧\n    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧\n    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ ∧\n    ∃ κ₂, LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ₂ r\n",
     "another definition (one κ, r for all four is the signed text)"),
    # ADR 0063 step 4.2: the theorems
    ("ADR 0063 S4-S7 noWitB_spec without its check",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : noWitB cf e₀ = true) : NoWitRun cf e₀ := by",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) : NoWitRun cf e₀ := by",
     "a hypothesis dropped (false: W4's witness certificate)"),
    ("ADR 0063 S4-S7 noWitB_spec concluding NoLedgerRun",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : noWitB cf e₀ = true) : NoWitRun cf e₀ := by",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : noWitB cf e₀ = true) : NoLedgerRun cf e₀ := by",
     "another statement (false: the 799 ledger runs)"),
    ("ADR 0063 S4-S7 noWitB_spec with h implicit",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : noWitB cf e₀ = true) : NoWitRun cf e₀ := by",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) {h : noWitB cf e₀ = true} : NoWitRun cf e₀ := by",
     "a binder kind (only #same_binders catches it)"),
    ("ADR 0063 S4-S1a noWitRun_of_noLedgerRun reversed",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) : NoWitRun cf e₀ := by",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoWitRun cf e₀) : NoLedgerRun cf e₀ := by",
     "the converse (false: the ledger runs)"),
    ("ADR 0063 S4-S1b ledgerIndep_of_noLedgerRun without NoLedgerRun",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) (κ : K₀ →+* ℂ) (r : ℝ) :\n    LedgerIndep cf e₀ κ r := by",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (κ : K₀ →+* ℂ) (r : ℝ) :\n    LedgerIndep cf e₀ κ r := by",
     "a hypothesis dropped (false: I6 at κ c₀ = log 2)"),
    ("ADR 0063 S4-S1b with κ implicit",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) (κ : K₀ →+* ℂ) (r : ℝ) :\n    LedgerIndep cf e₀ κ r := by",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) {κ : K₀ →+* ℂ} (r : ℝ) :\n    LedgerIndep cf e₀ κ r := by",
     "a binder kind (only #same_binders catches it)"),
    # ADR 0063 step 4.3 (S4-S2, S4-S2b, S4-S5; signed off 2026-12-11)
    ("ADR 0063 S4-S2 TowerBuilderFQ.complete without the third disjunct (step 2's field)",
     "    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) →\n    ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) → ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "another structure (the field S4-S2 widened)"),
    ("ADR 0063 S4-S2 TowerBuilderFQ.complete's third disjunct without LedgerIndep",
     "    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) →\n    ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      NoWitRun (cfFQ rep k (nEL e₀)) e₀) →\n    ∃ c, build rep e₀ = .ok c\n  refused_meaning",
     "another structure (false: I6, a dependent ledger)"),
    ("ADR 0063 S4-S2 buildFQ_complete without the third disjunct (step 2's text)",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : ∃ c, buildFQ rep k e₀ = .ok c := by",
     "the text S4-S2 replaced"),
    ("ADR 0063 S4-S2 buildFQ_complete's third disjunct without NoWitRun",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "another statement (false: a witness generator off sfIn answers outOfScope)"),
    ("ADR 0063 S4-S2 buildFQ_complete's third disjunct without LedgerIndep",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      NoWitRun (cfFQ rep k (nEL e₀)) e₀) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "another statement (unproved: the realization needs the ledger read consistently)"),
    ("ADR 0063 S4-S2b fuelOf_sufficient on NoLedgerRun (step 2's text)",
     "theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoWitRun (cfFQ rep k (nEL e₀)) e₀) :",
     "theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) :",
     "the text S4-S2b replaced"),
    ("ADR 0063 S4-S5 ledgerFree_of_indep without c.descent = none",
     "(hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :\n    LedgerFree",
     "(hb : buildFQ rep k e₀ = .ok c) :\n    LedgerFree",
     "a hypothesis dropped (unproved: pass 2's certificate)"),
    ("ADR 0063 S4-S5 ledgerFree_of_indep without LedgerIndep",
     "(hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)\n    {c",
     "(hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)\n    {c",
     "a hypothesis dropped (false: e^(1/2 log 2), a dependent ledger)"),
    ("ADR 0063 S4-S5 ledgerFree_of_indep without NoWitRun",
     "(hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)\n    {c",
     "(hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)\n    {c",
     "a hypothesis dropped"),
    ("ADR 0063 S4-S5 ledgerFree_of_indep with hd implicit",
     "(hd : c.descent = none) :\n    LedgerFree",
     "{hd : c.descent = none} :\n    LedgerFree",
     "a binder kind (only #same_binders catches it)"),
    ("ADR 0063 D1(a) buildCT taking pass 2's certificate with a witness generator (the guard dropped)",
     "        if c2.descent.isSome && !(c2.visit.any fun pa => match pa.2 with | .genW .. => true | _ => false)\n        then pick [c2, c1, c1'] else pick [c1, c1']",
     "        if c2.descent.isSome\n        then pick [c2, c1, c1'] else pick [c1, c1']",
     "another definition (the builder before D1(a))"),
    ("ADR 0063 S4-S0 ledgerIndep_iff without NoWitRun (the signed text before D2(b))",
     "    (r : ℝ) (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) :\n    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r ↔ IndepRun",
     "    (r : ℝ) :\n    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r ↔ IndepRun",
     "a hypothesis dropped (unproved off witness-free runs)"),
    ("ADR 0063 S4-S0 ledgerIndep_iff with hw implicit",
     "    (r : ℝ) (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) :\n    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r ↔ IndepRun",
     "    (r : ℝ) {hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀} :\n    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r ↔ IndepRun",
     "a binder kind (only #same_binders catches it)"),
    # stage 2a: the theorems
    ("TB-S7 absorbed_nonvacuous without LedgerDefined",
     "    LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ (cS r) ∧\n      ∃ s, LedgerValues",
     "    ∃ s, LedgerValues", "a weaker statement"),
    ("TB-S12a loopStep_fresh without Nodup",
     "kp.1 ≠ 1)) ∧\n      rn'.charged.Nodup := by", "kp.1 ≠ 1)) := by",
     "a weaker statement"),
    ("TB-S12a loopStep_fresh: a tower restart keeps the kind-1 pairs (no epoch)",
     "(rn'.charged = rn.charged.filter (·.1 ≠ 1) ++ new ∧ ∀ kp ∈ new, kp.1 ≠ 1)",
     "(rn'.charged = rn.charged ++ new ∧ ∀ kp ∈ new, kp.1 ≠ 1)",
     "another statement"),
    ("TB-S12a loopStep_fresh in its signed-off text (with sfIn)",
     "theorem loopStep_fresh (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))\n",
     "theorem loopStep_fresh (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true)\n",
     "the signed-off text the restatement replaced"),
    ("TB-S12 fuelOf_sufficient in its signed-off text (the class hypotheses)",
     "theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoWitRun (cfFQ rep k (nEL e₀)) e₀) :\n",
     "theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)\n"
     "    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))\n"
     "    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)\n"
     "    (hsf : sfIn e₀ = true) :\n",
     "the signed-off text the restatement replaced"),
    ("buildFQ_ne_internal for one reason only",
     "(m : String) :\n    buildFQ rep k e₀ ≠ .error (.internal m) := by",
     ":\n    buildFQ rep k e₀ ≠ .error (.internal \"rescale\") := by", "a weaker statement"),
    ("buildFQ_ne_internal with m implicit",
     "(m : String) :\n    buildFQ rep k e₀ ≠ .error (.internal m) := by",
     "{m : String} :\n    buildFQ rep k e₀ ≠ .error (.internal m) := by",
     "a binder kind (only #same_binders catches it)"),
    ("buildFQ_undefined concluding not InTransClass (weaker)",
     "(h : buildFQ rep k e₀ = .error .undefined) : ¬ ValidC e₀ := by",
     "(h : buildFQ rep k e₀ = .error .undefined) : ¬ InTransClass e₀ := by", "a weaker statement"),
    ("buildFQ_undefined with h implicit",
     "(h : buildFQ rep k e₀ = .error .undefined) : ¬ ValidC e₀ := by",
     "{h : buildFQ rep k e₀ = .error .undefined} : ¬ ValidC e₀ := by",
     "a binder kind (only #same_binders catches it)"),
    ("buildFQ_undefined for every refusal (false: rootOverLog, outOfScope)",
     "(h : buildFQ rep k e₀ = .error .undefined) : ¬ ValidC e₀ := by",
     "(why : RefuseC) (h : buildFQ rep k e₀ = .error why) : ¬ ValidC e₀ := by", "another statement"),
    ("TB-S6 buildFQ_refused_meaning excusing rootOverLog (weaker)",
     "(h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why := by",
     "(h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why ∨ why = .rootOverLog := by",
     "a weaker statement (the clause stage 2b-ii-a′ proves)"),
    ("TB-S6 buildFQ_refused_meaning with why implicit",
     "(e₀ : ExprK (FQ k)) (why : RefuseC)\n    (h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why := by",
     "(e₀ : ExprK (FQ k)) {why : RefuseC}\n    (h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why := by",
     "a binder kind (only #same_binders catches it)"),
    ("TB-S8a sfIn_towerSF without hsf",
     "(e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)",
     "(e₀ : ExprK (FQ k))\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)",
     "a hypothesis dropped"),
    ("TB-S8a sfIn_towerSF with hsf implicit",
     "(e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)",
     "(e₀ : ExprK (FQ k))\n    {hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀}\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)",
     "a binder kind (only #same_binders catches it)"),
    ("ADR 0063 S2-S2 sfIn_towerSF in its ADR 0055 text (sfIn only)",
     "(e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)",
     "(e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true)\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)",
     "the text the widening replaced"),
    ("ADR 0063 S2-S2 sfIn_towerSF on NoSymRun",
     "(e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)",
     "(e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoSymRun (cfFQ rep k (nEL e₀)) e₀)\n    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)",
     "another statement"),
    ("TB-S8 buildFQ_complete without hsf",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "(X (r : ℂ)) e₀) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "a hypothesis dropped"),
    ("TB-S8 buildFQ_complete with hch implicit",
     "    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun",
     "    {hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀}\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun",
     "a binder kind (only #same_binders catches it)"),
    ("ADR 0063 S2-S1 buildFQ_complete in its ADR 0055 text (sfIn only)",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true) : ∃ c, buildFQ rep k e₀ = .ok c := by",
     "the text the widening replaced"),
    ("ADR 0063 S2-S1 buildFQ_complete on NoSymRun (insufficient, §9.6)",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoSymRun (cfFQ rep k (nEL e₀)) e₀) : ∃ c, buildFQ rep k e₀ = .ok c := by",
     "another statement"),
    ("ADR 0063 S2-S3 fuelOf_sufficient in its restated text (sfIn only)",
     "theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoWitRun (cfFQ rep k (nEL e₀)) e₀) :",
     "theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true) :",
     "the text the widening replaced"),
    ("ADR 0063 S2-S5a noLedgerRun_noSymRun reversed",
     "    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : NoSymRun (cfFQ rep k (nEL e₀)) e₀ := by",
     "    (h : NoSymRun (cfFQ rep k (nEL e₀)) e₀) : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ := by",
     "the converse (false: §9.6's runs with symbol-free towers and ledgers)"),
    ("ADR 0063 S2-S5a noLedgerRun_noSymRun with h implicit",
     "    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : NoSymRun (cfFQ rep k (nEL e₀)) e₀ := by",
     "    {h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀} : NoSymRun (cfFQ rep k (nEL e₀)) e₀ := by",
     "a binder kind (only #same_binders catches it)"),
    ("ADR 0063 S2-S5b noLedgerB_spec without its check",
     "    (h : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true) : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ := by",
     "    : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ := by",
     "a hypothesis dropped (false: probe B2 has a ledger)"),
    ("ADR 0063 S2-S5b noLedgerB_spec concluding sfIn",
     "    (h : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true) : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ := by",
     "    (h : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true) : sfIn e₀ = true := by",
     "another statement (false: probe B1 is off sfIn)"),
    ("TB-S9 towerBuilderFQ refusing every input",
     "  build := fun rep => buildFQ rep k\n  checked",
     "  build := fun rep e₀ => .error (.outOfScope \"no\")\n  checked",
     "another definition (the refuse-everything builder)"),
    ("TB-S9 towerBuilderFQ pinned to another definition",
     "example : @Adr55Check.T.towerBuilderFQ = @_root_.Risch.TB.towerBuilderFQ := rfl",
     "example : @Adr55Check.T.towerBuilderFQ = fun k => { @_root_.Risch.TB.towerBuilderFQ k with build := fun _ _ => .error (.outOfScope \"no\") } := rfl",
     "a pin to another builder"),
    ("TB-S6 buildFQ_refused_meaning claiming the rootOverLog meaning for every refusal (false: undefined)",
     "(h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why := by",
     "(h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ .rootOverLog := by",
     "another statement"),
    # stage 2a: the definitions
    ("TB-D4 repOfC without the positivity check",
     '      if !posOK sub c.ledger d.posW then throw "descent: an exact log entry has no positivity witness"\n', "",
     "another definition (the positivity witness, the lead 2026-11-27)"),
    ("TB-D4 posWitOK accepting an even exponent",
     "w.2.1 % 2 == 1 && decide (0 < w.2.2) &&", "decide (0 < w.2.2) &&",
     "another definition (b = -1 with a = 1 = 1·(-1)²)"),
    ("TB-D4 posWitOK accepting q ≤ 0",
     "w.2.1 % 2 == 1 && decide (0 < w.2.2) &&", "w.2.1 % 2 == 1 &&",
     "another definition (a = -b)"),
    ("TB-D4 posOK accepting every exact entry",
     "    | some (.logK _ _ b false) => posWitOK sub b (ws.getD i (0, 0, 0))\n",
     "    | some (.logK _ _ b false) => true\n", "another definition"),
    ("TB-D4 posAtom accepting every atom",
     "  | t => sub.contains (.log t)\n", "  | t => true\n", "another definition (an atom outside P)"),
    ("TB-D3 DescentC without the positivity witnesses",
     "  /-- (stage 2, the lead 2026-11-27: the positivity witness) For each ledger entry in order, for an\n  exact log entry `logK i c b false`: `(p, n, q)`, the input's subterm `p = log a`, an odd `n` and a\n  rational `q > 0` with `a = q·bⁿ·Π aⱼ^{kⱼ}`, each `aⱼ` an `exp` or a `log`'s argument in the\n  input (`posOK`); other entries' items are not read. -/\n  posW : List (ℕ × ℤ × ℚ)\n",
     "", "another structure (a field dropped)"),
    ("TB-D5 loopStep without the repeat refusal at a tower rescale",
     "    if !fresh [(0, p)] then .inl (.fail (.outOfScope \"repeat\") b, rn, tw) else\n", "",
     "another definition (TB-S12a's construction)"),
    ("TB-D5 loopStep's freshness without Nodup",
     "!new.isEmpty && new.all (fun kp => !rn.charged.contains kp) && decide new.Nodup",
     "!new.isEmpty && new.all (fun kp => !rn.charged.contains kp)", "another definition"),
    ("TB-D5 pickC returning a failing candidate",
     "    | .error m' => pickC cf e₀ cs (i + 1) (m <|> some m')", "    | .error m' => (.ok c, i)",
     "another definition (an unchecked certificate)"),
    ("TB-D5 bstep re-basing again at a charged position (no fallback)",
     "isLogAt L j.1)) && !(rn.charged.contains (1, p)) then",
     "isLogAt L j.1)) then",
     "another definition (the re-basing fallback, the lead 2026-11-28; option (a') 2026-12-09)"),
    ("TB-D5 bstep's genE rule re-basing at a charged position (no guard, option (a))",
     "match (if rn.charged.contains (1, p) then none\n            else genERebase cf.σ L b.epos (q - s.shK cv)) with",
     "match (genERebase cf.σ L b.epos (q - s.shK cv)) with",
     "another definition (the generator rule's guard, option (a), the lead 2026-12-09)"),
    ("TB-D5 genERebase re-basing on a log entry too",
     "if fr ≠ [] ∧ !(fr.any fun j => isLogAt L j.1) then",
     "if fr ≠ [] then",
     "another definition (the generator rule, signed point 1)"),
    ("TB-D5 canonRel without dividing by the gcd",
     "if g = 0 then (N, m) else (N / g, m.map (· / (g : ℤ)))",
     "(N, m)",
     "another definition (the canonical relation, signed point 3)"),
    ("TB-D5 logConstAnn without the witness rule (alternative (4), extended)",
     "  if b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then\n    if L.length < cf.J then",
     "  if false then\n    if L.length < cf.J then",
     "another definition (the fresh entry for rewrites using a witness generator, the lead 2026-11-28)"),
    ("TB-D5 buildCT without option (A′) (undefined after a witness generator)",
     "      else if w = .undefined ∧\n",
     "      else if false ∧\n",
     "another definition (option (A′), the lead 2026-11-28)"),
    ("TB-D5 buildCT without the witness guard (rootOverLog claimed on every run)",
     "if w = .rootOverLog ∧ sfIn e₀ = false ∧ noWitB cf e₀ = false then",
     "if false then",
     "another definition (the guard keyed on noWitB, ADR 0063 S4-D7, the lead's decision 3)"),
    ("TB-D5 buildCT's guard keyed on sfIn only (v5's guard)",
     "if w = .rootOverLog ∧ sfIn e₀ = false ∧ noWitB cf e₀ = false then",
     "if w = .rootOverLog ∧ sfIn e₀ = false then",
     "another definition (rootOverLog off sfIn not claimed)"),
    ("ADR 0063 S4-D7 buildCT's guard keyed on noLedgerB (step 2's guard)",
     "if w = .rootOverLog ∧ sfIn e₀ = false ∧ noWitB cf e₀ = false then",
     "if w = .rootOverLog ∧ sfIn e₀ = false ∧ noLedgerB cf e₀ = false then",
     "another definition (the ledger half not lifted)"),
    ("ADR 0063 S4-D7 buildCT's guard keyed on noWitB = true (inverted)",
     "if w = .rootOverLog ∧ sfIn e₀ = false ∧ noWitB cf e₀ = false then",
     "if w = .rootOverLog ∧ sfIn e₀ = false ∧ noWitB cf e₀ = true then",
     "another definition"),
    ("TB-D5 noLedgerGo accepting a pass with a ledger entry",
     "     b.L.isEmpty && !(b.anns.any",
     "     b.L.length ≤ 1 && !(b.anns.any",
     "another definition (a ledger entry admitted)"),
    ("TB-D5 noLedgerGo accepting a witness generator (option (A′) undone)",
     "     b.L.isEmpty && !(b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false)) &&",
     "     b.L.isEmpty) &&",
     "another definition (witness generators admitted, the lead 2026-12-10, option (A′))"),
    ("TB-D5 noLedgerGo true when the fuel runs out",
     "  | 0, _, _ => false\n  | f + 1, rn, tw =>\n    (let b := match bpass cf rn sub sub0 [] [] (some []) with\n      | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b\n     b.L.isEmpty",
     "  | 0, _, _ => true\n  | f + 1, rn, tw =>\n    (let b := match bpass cf rn sub sub0 [] [] (some []) with\n      | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b\n     b.L.isEmpty",
     "another definition (an unfinished chain accepted)"),
    ("TB-D5 buildCT preferring pass 1's certificate",
     "pick [c2, c1, c1']", "pick [c1, c2, c1']", "another definition (the fallback's order)"),
    ("TB-D5 buildCT with pass 2 charged (option (S) undone)",
     "{ rn with shift := shiftsOf cf b1, charged := [] }",
     "{ rn with shift := shiftsOf cf b1 }",
     "another definition (option (S), the lead 2026-12-09)"),
]

# (name, old, new): stated propositions and copies, must be rejected by the text check
TEXT_PERTURB = [
    ("TB-S8a sfIn_towerSF copy (also a compile failure) without hsf",
     "(e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\n    (c : RepCertC",
     "(e₀ : ExprK (FQ k))\n    (c : RepCertC"),
    ("ADR 0063 S2-S2 sfIn_towerSF copy (also a compile failure) in its ADR 0055 text",
     "(e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\n    (c : RepCertC",
     "(e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true)\n    (c : RepCertC"),
    ("TB-S8 buildFQ_complete copy (also a compile failure) without hsf",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "(X (r : ℂ)) e₀) : ∃ c, buildFQ rep k e₀ = .ok c := by"),
    ("ADR 0063 S2-S1 buildFQ_complete copy (also a compile failure) in its ADR 0055 text",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :\n    ∃ c, buildFQ rep k e₀ = .ok c := by",
     "(X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true) : ∃ c, buildFQ rep k e₀ = .ok c := by"),
    ("buildFQ_ne_internal copy (also a compile failure) for one reason only",
     "(m : String) :\n    buildFQ rep k e₀ ≠ .error (.internal m) := by",
     ":\n    buildFQ rep k e₀ ≠ .error (.internal \"rescale\") := by"),
    ("TB-S12 fuelOf_sufficient copy (also a compile failure) without hsf",
     "(e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoWitRun (cfFQ rep k (nEL e₀)) e₀) :\n    buildFQ rep k e₀ ≠ .error (.outOfScope \"fuel\") := by",
     "(e₀ : ExprK (FQ k)) :\n    buildFQ rep k e₀ ≠ .error (.outOfScope \"fuel\") := by"),
    ("ADR 0063 S2-S3 fuelOf_sufficient copy (also a compile failure) in its restated text",
     "(e₀ : ExprK (FQ k))\n    (hsf : sfIn e₀ = true ∨ NoWitRun (cfFQ rep k (nEL e₀)) e₀) :\n    buildFQ rep k e₀ ≠ .error (.outOfScope \"fuel\") := by",
     "(e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true) :\n    buildFQ rep k e₀ ≠ .error (.outOfScope \"fuel\") := by"),
    ("ADR 0063 S2-S5a noLedgerRun_noSymRun copy (also a compile failure) reversed",
     "    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : NoSymRun (cfFQ rep k (nEL e₀)) e₀ := by",
     "    (h : NoSymRun (cfFQ rep k (nEL e₀)) e₀) : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ := by"),
    ("ADR 0063 S2-S5b noLedgerB_spec copy (also a compile failure) without its check",
     "    (h : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true) : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ := by",
     "    : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ := by"),
    ("ADR 0063 S4-S7 noWitB_spec copy (also a compile failure) without its check",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : noWitB cf e₀ = true) : NoWitRun cf e₀ := by",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) : NoWitRun cf e₀ := by"),
    ("ADR 0063 S4-S1a copy (also a compile failure) reversed",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) : NoWitRun cf e₀ := by",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoWitRun cf e₀) : NoLedgerRun cf e₀ := by"),
    ("ADR 0063 S4-S1b copy (also a compile failure) without NoLedgerRun",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) (κ : K₀ →+* ℂ) (r : ℝ) :\n    LedgerIndep cf e₀ κ r := by",
     "    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (κ : K₀ →+* ℂ) (r : ℝ) :\n    LedgerIndep cf e₀ κ r := by"),
    ("buildFQ_undefined copy (also a compile failure) concluding not InTransClass",
     "(h : buildFQ rep k e₀ = .error .undefined) : ¬ ValidC e₀ := by",
     "(h : buildFQ rep k e₀ = .error .undefined) : ¬ InTransClass e₀ := by"),
    ("TB-S6 buildFQ_refused_meaning copy (also a compile failure) excusing rootOverLog",
     "(h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why := by",
     "(h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why ∨ why = .rootOverLog := by"),
    ("TB-S8 buildFQ_complete copy (also a compile failure) without hch",
     "    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)\n    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n",
     "    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨\n"),
    ("TB-S9 towerBuilderFQ copy (also a compile failure) refusing every input",
     "  build := fun rep => buildFQ rep k\n  checked",
     "  build := fun rep e₀ => .error (.outOfScope \"no\")\n  checked"),
    ("TB-S9 towerBuilderFQ's rfl pin removed",
     "example : @Adr55Check.T.towerBuilderFQ = @_root_.Risch.TB.towerBuilderFQ := rfl",
     "-- (pin removed)"),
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


def def_block(src, name):
    """`def name …` with its indented body (up to the first unindented line)."""
    m = re.search(r"^def " + re.escape(name) + r"\b.*?(?=\n\S|\Z)", src, re.M | re.S)
    return m.group(0) if m else None


def text_check(src):
    """The theorem copies are the draft's text (TB-S11, TB-S12a, TB-S12: the restated text;
    `buildFQ_ne_internal`: the new text); each stage-2b proposition is the draft's theorem as
    `∀ binders, conclusion`. Returns the list of failures."""
    fails = []
    for n in STAGE1 + STAGE2A:
        want = STEP4.get(n) or STEP2.get(n) or RESTATED.get(n) or NEW.get(n) or SIGNED.get(n)
        got = decl_text(src, "theorem", n)
        if want is None or got is None or norm(want) != norm(got):
            fails.append(f"text: theorem {n} is not the signed-off text")
    for n, want in SIGNED_DEF.items():
        got = def_block(src, n)
        if got is None or norm(want) != norm(got):
            fails.append(f"text: def {n} is not the signed-off text")
        if f"example : @Adr55Check.T.{n} = @_root_.Risch.TB.{n} := rfl" not in src:
            fails.append(f"text: def {n} is not pinned to the repository's by rfl")
    for n in STAGE2:
        want = SIGNED.get(n)
        m = re.search(r"^def " + re.escape(n) + r"_P : Prop :=\n(.*?)(?=\n\n|\nopen |\n--)", src, re.M | re.S)
        if want is None or m is None or as_prop(want) != norm(m.group(1)):
            fails.append(f"text: stage-2b proposition {n}_P is not the signed-off statement")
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
    fails, todo = [], []
    for name, old, new in HONEST:
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        text = src if old is None else src.replace(old, new)
        tf = text_check(text)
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
        if not text_check(src.replace(old, new)):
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
