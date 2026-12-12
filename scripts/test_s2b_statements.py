"""Negative control for Test/S2bStatements.lean (run: python3 scripts/test_s2b_statements.py).

`Test/S2bStatements.lean` pins Parts A and B of ADR 0051 v3.4 (signed off 2026-12-01): the theorems (the signed
draft's text) by `type_of%` `rfl` and `#same_binders`, the definitions by `rfl` (`pin_def` for `runXE`), and
the inductives and structures by `#same_inductive`. This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change)
must pass. On the pattern of `scripts/test_adr58bb1_statements.py`.

Since 2026-12-08 (the lead) each perturbed copy is the file's header (everything before its first section)
with only the section(s) the perturbation changes; each such unit also compiles unperturbed (a positive
control: the failure is the perturbation's, not a missing declaration), and the unchanged file compiles
whole. A pattern outside a section (the header, between sections) is compiled in the whole file.
`--whole-file` compiles every control whole, as before. Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_s2b_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept
when it fails.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "S2bStatements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    # the theorems
    ("B-S2 without the obligations",
     "    (hP : P.SoundE.{u} check) {C L : Type u}", "    {C L : Type u}",
     "a stronger statement (type_of% and binders differ)"),
    ("B-S3 without the regular-check hypothesis",
     "    (hP : P.TotalE check) (hreg : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T)\n"
     "    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) : rischK₀E P check T f ≠ .unknown",
     "    (hP : P.TotalE check)\n    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) : rischK₀E P check T f ≠ .unknown",
     "a stronger statement"),
    ("B-S4 without the log-tower hypothesis",
     "    (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) : runXE P T f = runXK Q T f",
     "    (T : TowerK K₀ n) (f : LvlK K₀ n) : runXE P T f = runXK Q T f",
     "a stronger (false) statement"),
    ("B-S5 against a constant kind",
     "    kindK (rischK₀E RunParamsE.ofQ checkQ T f) = kindQ (Risch.risch T f)",
     "    kindK (rischK₀E RunParamsE.ofQ checkQ T f) = \"integral\"",
     "another statement"),
    ("B-S5a at another universe",
     "RunParamsE.ofQ.SoundE.{0} checkQ", "RunParamsE.ofQ.SoundE.{1} checkQ",
     "another statement (universe)"),
    ("B-S9 for the identity embedding only",
     "      ρ.κ = κ :=", "      True :=",
     "a weaker statement"),
    # the definitions
    ("stepExpK: a stage err read as no",
     "  | .err => .internalError\n  | .ok v₀ logs roots =>\n    match checkOkEK",
     "  | .err => .no\n  | .ok v₀ logs roots =>\n    match checkOkEK",
     "a different body (rfl fails)"),
    ("stepExpK: a sol unchecked",
     "        | .sol y => !rdeCheckK ((r.1 : K) * η₀) (a r.1) y",
     "        | .sol y => false",
     "a different body"),
    ("checkOkEK: the root sums unchecked",
     "  if roots.all (rootOkC (Frac.C.comp ι)) then Risch.Exp.laurentEntryX",
     "  if true then Risch.Exp.laurentEntryX",
     "a different body"),
    ("remEK: the root sums not subtracted",
     "  f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum -\n    (roots.map (contribK (Frac.C.comp ι))).sum",
     "  f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum",
     "a different body"),
    ("rdeCheckK drops the coefficient",
     "def rdeCheckK_C (fc g y : K) : Bool := decide (y′ + fc * y = g)",
     "def rdeCheckK_C (fc g y : K) : Bool := decide (y′ = g)",
     "a different body"),
    ("runXE: the exp case's coefficient RDE at the wrong level",
     "    stepExpK (LvlK.cst _) (P.stageE T b f) (T.D b) f (P.rdeE T b) (runXE P T)",
     "    stepExpK (LvlK.cst _) (P.stageE T b f) (T.D b) f (fun _ _ => .err) (runXE P T)",
     "a different body (pin_def fails)"),
    ("rischK₀E: no read as unknown",
     "    | .no => .notElementary\n    | _ => .unknown",
     "    | .no => .unknown\n    | _ => .unknown",
     "a different body"),
    ("SoundE: rdeE_no for i = 0 too",
     "  rdeE_no : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →",
     "  rdeE_no : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n),",
     "a different field type (#same_inductive fails)"),
    ("TotalE without check_ne_failed",
     "  check_ne_failed : ∀ {n} (T : TowerK K₀ n), check T ≠ .failed\n",
     "",
     "a field dropped"),
    ("AgreeOnLog without the base stage",
     "  P.stage0 = Q.stage0 ∧\n", "",
     "a different body"),
    ("ofQ: an undecided RDE read as no",
     "    | .no => .no\n    | _ => .err }", "    | .no => .no\n    | _ => .no }",
     "a different body"),
    ("kindK: unknown read as integral",
     "  | .unknown => \"unknown\"\n  | .invalidTower _ => \"invalidTower\"\nexample : @S2bStatements.kindK_C",
     "  | .unknown => \"integral\"\n  | .invalidTower _ => \"invalidTower\"\nexample : @S2bStatements.kindK_C",
     "a different body"),
    ("ExpResC: the root sums dropped from ok",
     "  | ok (v₀ : Frac K) (logs : List (K₀ × Frac K)) (roots : List (RootSumC K₀ (Frac K)))",
     "  | ok (v₀ : Frac K) (logs : List (K₀ × Frac K))",
     "a different constructor (#same_inductive fails)"),
    ("LogResE.toC: no read as err",
     "  | .no => .no\n  | .err => .err\nexample : @S2bStatements.LogResE_toC_C",
     "  | .no => .err\n  | .err => .err\nexample : @S2bStatements.LogResE_toC_C",
     "a different body"),
    ("ExpOps.ofQ: the posInt reader replaced",
     "  ⟨Risch.Run.ToRat.toRat?, Risch.Run.readMonic, Risch.Exp.noPosIntRootX, toK K, posIntRootsQ⟩",
     "  ⟨Risch.Run.ToRat.toRat?, Risch.Run.readMonic, fun _ => true, toK K, posIntRootsQ⟩",
     "a different body"),
    ("WeakNormEvXG.check without the posInt check",
     "    decide (ops.liftP e.r₀ = e.A * e.rs.qa + e.B * dz e.rs.qa) && ops.posInt e.r₀",
     "    decide (ops.liftP e.r₀ = e.A * e.rs.qa + e.B * dz e.rs.qa)",
     "a different body"),
    # Part A (stage S2b-A)
    ("A-S2 one direction only",
     "    g.eval (q : K) = 0 ↔ ∀ j, (coordPoly g j).eval q = 0 :=",
     "    g.eval (q : K) = 0 → ∀ j, (coordPoly g j).eval q = 0 :=",
     "a weaker statement"),
    ("A-S3 without the nonzero conjunct",
     "      CompPoly.CPolynomial.toPoly g ≠ 0 ∧\n",
     "",
     "another statement"),
    ("A-S4 without the positivity hypothesis",
     ["    (h : e.Check ι r) (n : ℕ) (hn : 0 < n) : r.eval (n : k) ≠ 0 :=",
      "  _root_.Risch.S2b.NoPosIntRootEvK.sound ι e h n hn"],
     ["    (h : e.Check ι r) (n : ℕ) : r.eval (n : k) ≠ 0 :=",
      "  _root_.Risch.S2b.NoPosIntRootEvK.sound ι e h n (by sorry)"],
     "a stronger (false) statement"),
    ("spanToRat: the acceptance check dropped",
     "    if (List.finRange (ConstSpan.width F)).all (fun i => vc i = q * v1 i) then some q else none",
     "    some q",
     "a different body (rfl fails)"),
    ("noPosIntRootK: the search starts at 0",
     "      (coordPolys g).any fun gj => gj.eval ((i + 1 : ℕ) : ℚ) ≠ 0",
     "      (coordPolys g).any fun gj => gj.eval ((i : ℕ) : ℚ) ≠ 0",
     "a different body"),
    ("NoPosIntRootEvK without B",
     "  B : k[X]\n", "",
     "a different structure (#same_inductive fails)"),
    ("NoPosIntRootEvK.Check without r₀ ≠ 0",
     "  e.r₀.map ι = e.A * r + e.B * Differential.mapCoeffs r ∧ e.r₀ ≠ 0 ∧",
     "  e.r₀.map ι = e.A * r + e.B * Differential.mapCoeffs r ∧",
     "a different body"),
    ("ExpOps.span: the posInt reader replaced",
     "    noPosIntRootK, CompPoly.CPolynomial.mapRingHom ι, posIntRootsK⟩",
     "    (fun _ => true), CompPoly.CPolynomial.mapRingHom ι, posIntRootsK⟩",
     "a different body"),
    # B-D10's amendment (the lead, 2026-12-01; stage S2b-E)
    ("ExpOps without posIntRoots",
     "  posIntRoots : Poly K₀ → List ℚ\n#same_inductive S2bStatements.ExpOps_C",
     "#same_inductive S2bStatements.ExpOps_C",
     "a different structure (#same_inductive fails)"),
    ("ExpOps.ofQ: the root finder replaced",
     "  ⟨Risch.Run.ToRat.toRat?, Risch.Run.readMonic, Risch.Exp.noPosIntRootX, toK K, posIntRootsQ⟩",
     "  ⟨Risch.Run.ToRat.toRat?, Risch.Run.readMonic, Risch.Exp.noPosIntRootX, toK K, fun _ => []⟩",
     "a different body"),
    ("ExpOps.span: the root finder replaced",
     "    noPosIntRootK, CompPoly.CPolynomial.mapRingHom ι, posIntRootsK⟩",
     "    noPosIntRootK, CompPoly.CPolynomial.mapRingHom ι, fun _ => []⟩",
     "a different body"),
    ("posIntRootsQ: the complete finder on the rest dropped",
     "  let slow := if p₁.natDegree = 0 ∨ (Poly.noRootPrime p₁).isSome then [] else Poly.rationalRoots p₁\n"
     "  (fast ++ slow)",
     "  let slow : List ℚ := []\n  (fast ++ slow)",
     "a different body"),
    ("posIntRootsK: the search starts at 0",
     "      if (coordPolys g).all (fun gj => decide (gj.eval ((i + 1 : ℕ) : ℚ) = 0)) then\n"
     "        some ((i + 1 : ℕ) : ℚ)",
     "      if (coordPolys g).all (fun gj => decide (gj.eval ((i : ℕ) : ℚ) = 0)) then\n"
     "        some ((i : ℕ) : ℚ)",
     "a different body"),
    ("PosIntRootsLawful without completeness",
     "  complete : ∀ (g : Poly K₀), (CompPoly.CPolynomial.toPoly g).eval 0 ≠ 0 →\n"
     "    ∀ n : ℕ, 0 < n → (CompPoly.CPolynomial.toPoly g).eval (n : K₀) = 0 →\n"
     "      (n : ℚ) ∈ ops.posIntRoots g\n#same_inductive",
     "#same_inductive",
     "a weaker structure (#same_inductive fails)"),
    ("PosIntRootsLawful's completeness without its precondition",
     "  complete : ∀ (g : Poly K₀), (CompPoly.CPolynomial.toPoly g).eval 0 ≠ 0 →\n",
     "  complete : ∀ (g : Poly K₀),\n",
     "a different structure (#same_inductive fails)"),
    ("ExpOps.ofQ_lawful weakened",
     "    (ExpOps.ofQ K).PosIntRootsLawful :=",
     "    (ExpOps.ofQ K).PosIntRootsLawful ∨ True :=",
     "a weaker statement"),
    ("ExpOps.span_lawful weakened",
     "    (ι : K₀ →+* K) : (ExpOps.span K₀ K ι).PosIntRootsLawful :=",
     "    (ι : K₀ →+* K) : (ExpOps.span K₀ K ι).PosIntRootsLawful ∨ True :=",
     "a weaker statement"),
    # stage S2b-E1 (the lead's decision (R3), 2026-12-01)
    ('w_linIndep without regularity',
     'theorem w_linIndep : ∀ {n : ℕ} (T : TowerK K n), IsRegularTowerK T → ∀ q : Fin n → ℚ,',
     'theorem w_linIndep : ∀ {n : ℕ} (T : TowerK K n), True → ∀ q : Fin n → ℚ,',
     'a stronger (false) statement'),
    ('b1_systemK_suff without (B)',
     '    (hB : ∀ l : Fin (s + 1), l ≠ 0 →\n      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)\n    (hC : compLogs T co 0 Lα',
     '    (hC : compLogs T co 0 Lα',
     'a stronger (false) statement: the non-rational components no longer cancel'),
    ('b1_systemK_m_unique without hηr',
     '    (hηr : letI : Differential (LvlK K n) := ⟨T.D⟩; ¬ IsLogDerivRadical η)\n',
     '',
     'a stronger (false) statement'),
    ("b1_systemK_r_unique without (B')",
     "    (hB' : ∀ l : Fin (s + 1), l ≠ 0 →\n      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r' l) T.w = 0) :\n    r = r'",
     "    r = r'",
     'a stronger (false) statement'),
    ('b1_systemK: (C) dropped',
     '          compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0) ∧\n      compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w = T.D z / z :=\n  by\n  first | (apply _root_.Risch.S2b.b1_systemK ',
     '          compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0) :=\n  by\n  first | (apply _root_.Risch.S2b.b1_systemK ',
     'a weaker statement (type_of% differs)'),
    ('compLogs: the coordinate index ignored',
     'def compLogs_C {n s : ℕ} (T : TowerK K n) (co : K → Fin s → ℚ) (l : Fin s)\n    (ls : List (K × LvlK K n)) : LvlK K n :=\n  (ls.map fun p => ((co p.1 l : ℚ) : LvlK K n) * (T.D p.2 / p.2)).sum',
     'def compLogs_C {n s : ℕ} (T : TowerK K n) (co : K → Fin s → ℚ) (l : Fin s)\n    (ls : List (K × LvlK K n)) : LvlK K n :=\n  (ls.map fun p => (T.D p.2 / p.2)).sum',
     'a different body (rfl fails)'),
    ('liNonLogOrcK: a cited question read as no',
     '  | some (a, []) => a\n  | _ => .fail\nexample : @S2bStatements.liNonLogOrcK_C',
     '  | some (a, []) => a\n  | _ => .no\nexample : @S2bStatements.liNonLogOrcK_C',
     'a different body'),
    ("paramPrimXK: today's weak normalizer",
     "  let q := (Risch.S2b.weakNormWitGK ops tp (splitWit tp) f).1\n  viaWeak tp q (fun f' _ g' => paramPrimX0 η₀ li ld below f' g') f g\nexample : @S2bStatements.paramPrimXK_C",
     "  let q := (1 : Poly K)\n  viaWeak tp q (fun f' _ g' => paramPrimX0 η₀ li ld below f' g') f g\nexample : @S2bStatements.paramPrimXK_C",
     'a different body'),
    # stage S2b-E1b-K1 (the lead, 2026-12-02)
    ('drvsK_k0log without regularity',
     '    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → DrvQK orc T :=',
     '    ∀ {n : ℕ} (T : TowerK K₀ n), DrvQK orc T :=',
     'a stronger statement'),
    ('nthRootCK_sound without c ≠ 0',
     '    ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst k c * u :=\n  by\n  first | (apply _root_.Risch.S2b.E1b.nthRootCK_sound',
     '    ∃ c : K₀, z ^ N = LvlK.cst k c * u :=\n  by\n  first | (apply _root_.Risch.S2b.E1b.nthRootCK_sound',
     'a weaker statement (type_of% differs)'),
    ('b1TargetK_some without the root-sum-free certificates',
     '    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : LvlK K₀ j)\n    (h : b1TargetK T cη cα',
     '    (m : ℤ) (N : ℕ) (u : LvlK K₀ j)\n    (h : b1TargetK T cη cα',
     'a stronger (false) statement'),
    ('b1TargetK_some without the uniqueness conclusion',
     '    m\' = m ∧ 0 < N ∧ u ≠ 0 ∧ ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst j c * u :=',
     '    0 < N ∧ u ≠ 0 ∧ ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst j c * u :=',
     'a weaker statement'),
    ('IsK₀LogForm: coefficients not through ι (the permissive form)',
     '    α = c′ + (hs.map fun p => ι p.1 * (p.2′ / p.2)).sum\nexample : @S2bStatements.IsK₀LogForm_C',
     '    α = c′ + (hs.map fun p => (p.2′ / p.2)).sum\nexample : @S2bStatements.IsK₀LogForm_C',
     'a different body (rfl fails)'),
    ('PLDQ.K0Log at the top level instead of the step\'s',
     '  IsK₀LogForm (LvlK.cst q.j) q.α\nexample : @S2bStatements.PLDQ_K0Log_C',
     '  True\nexample : @S2bStatements.PLDQ_K0Log_C',
     'a different body'),
    ('DrvQK without LimitedIntegrate\'s conjunct',
     '  (∀ f w r qs, (drvsOrcK orc T).li f w = some (r, qs) → ∀ q ∈ qs, q.K0Log) ∧\n  (∀ α r qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) α) →\n      logDeriv3K orc T α = some (r, qs) → ∀ q ∈ qs, q.K0Log)\nexample : @S2bStatements.DrvQK_C',
     '  (∀ α r qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) α) →\n      logDeriv3K orc T α = some (r, qs) → ∀ q ∈ qs, q.K0Log)\nexample : @S2bStatements.DrvQK_C',
     'a different body'),
    ('b1CoreK: root sums ignored',
     'def b1CoreK_C {j : ℕ} (T : TowerK K₀ j) (η α : LvlK K₀ j) (iη : IntOutK T η) (iα : IntOutK T α) :\n    ExpLogDerivAns (LvlK K₀ j) :=\n  if α = 0 then .yes 0 1 else\n  match iη with\n  | .int cη =>\n    if cη.roots ≠ [] then .undecided else',
     'def b1CoreK_C {j : ℕ} (T : TowerK K₀ j) (η α : LvlK K₀ j) (iη : IntOutK T η) (iα : IntOutK T α) :\n    ExpLogDerivAns (LvlK K₀ j) :=\n  if α = 0 then .yes 0 1 else\n  match iη with\n  | .int cη =>',
     'a different body'),
    ('b1AtK: one level down without the level bound',
     '      if h : i < j then b1AtK F i T\' η\' α\' else .undecided\n    if α = 0 then .yes 0 1 else\n    b1CoreK T η α (integrateWithK F below T η) (integrateWithK F below T α)\nexample : @S2bStatements.b1AtK_C',
     '      .undecided\n    if α = 0 then .yes 0 1 else\n    b1CoreK T η α (integrateWithK F below T η) (integrateWithK F below T α)\nexample : @S2bStatements.b1AtK_C',
     'a different body (pin_def fails)'),
    ('selBasisK: not starting from 1',
     'def selBasisK_C (cs : List K₀) : List K₀ :=\n  let F := 1 :: cs',
     'def selBasisK_C (cs : List K₀) : List K₀ :=\n  let F := cs',
     'a different body'),
    # stage S2b-E1b-K2 (the lead, 2026-12-02)
    ('b1TargetK_none without hηr',
     '    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)\n    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)\n    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)\n    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1TargetK T cη cα = none) :',
     '    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)\n    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)\n    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1TargetK T cη cα = none) :',
     'a stronger statement'),
    ('nthRootCK_complete without u ≠ 0',
     'theorem nthRootCK_complete (k N : ℕ) (u : LvlK K₀ k) (hN : 0 < N) (hu : u ≠ 0)\n',
     'theorem nthRootCK_complete (k N : ℕ) (u : LvlK K₀ k) (hN : 0 < N)\n',
     'a stronger statement'),
    ('b1CoreK_correct without the run\'s soundness',
     '    (hS : (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)\n    (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)\n    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :\n    letI : Differential (LvlK K₀ j) := ⟨T.D⟩\n    match b1CoreK',
     '    {j : ℕ} (T : TowerK K₀ j)\n    (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)\n    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :\n    letI : Differential (LvlK K₀ j) := ⟨T.D⟩\n    match b1CoreK',
     'a stronger statement'),
    ('b1CoreK_correct with its no-branch weakened',
     '    | .no => ¬ IsExpLogDerivElt η α\n    | .undecided => True :=\n  by\n  first | (apply _root_.Risch.S2b.E1b.b1CoreK_correct',
     '    | .no => True\n    | .undecided => True :=\n  by\n  first | (apply _root_.Risch.S2b.E1b.b1CoreK_correct',
     'a weaker statement (type_of% differs)'),
    ('b1FamK_correct without hS',
     'theorem b1FamK_correct (F : RootFinder K₀)\n    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →\n      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :\n    OracleCorrectAllK (b1FamK F) :=',
     'theorem b1FamK_correct (F : RootFinder K₀) :\n    OracleCorrectAllK (b1FamK F) :=',
     'a stronger statement'),
    # stage S2b-E1b-T2 (the lead, 2026-12-02)
    ('DecidesBelowK at the level itself (i ≤ j)',
     'def DecidesBelowK_C (orc : ElemOracleFamK K₀) (j : ℕ) : Prop :=\n  ∀ i < j,',
     'def DecidesBelowK_C (orc : ElemOracleFamK K₀) (j : ℕ) : Prop :=\n  ∀ i ≤ j,',
     'a different body (rfl fails)'),
    ('drvsK_total_k0 without hdec',
     'theorem drvsK_total_k0 (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (j : ℕ)\n    (hdec : DecidesBelowK orc j) {n : ℕ}',
     'theorem drvsK_total_k0 (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (j : ℕ)\n    {n : ℕ}',
     'a stronger (false: row T-2) statement'),
    ('drvsK_total_k0 without hc',
     'theorem drvsK_total_k0 (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (j : ℕ)\n',
     'theorem drvsK_total_k0 (orc : ElemOracleFamK K₀) (j : ℕ)\n',
     'a stronger (false: row T-3) statement'),
    ('drvsK_total_k0 with cited questions allowed',
     '      ∃ a, (drvsOrcK orc T).param f M g = some (a, [])) ∧',
     '      ∃ a qs, (drvsOrcK orc T).param f M g = some (a, qs)) ∧',
     'a weaker statement'),
    ('runXE_dynOrc_int_or_no without hn',
     '    (hc : OracleCorrectAllK orc) (j : ℕ) (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n ≤ j)\n    (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (f : LvlK K₀ n) :',
     '    (hc : OracleCorrectAllK orc) (j : ℕ) (hdec : DecidesBelowK orc j) {n : ℕ}\n    (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (f : LvlK K₀ n) :',
     'a stronger (false: row T-6) statement'),
    ('runXE_dynOrc_int_or_no: int only',
     '    (∃ v logs roots, runXE (RunParamsE.dynOrc F orc) T f = .int v logs roots) ∨\n      runXE (RunParamsE.dynOrc F orc) T f = .no :=',
     '    (∃ v logs roots, runXE (RunParamsE.dynOrc F orc) T f = .int v logs roots) :=',
     'a stronger (false) statement'),
    # stage S2b-E1b-T3 (the lead, 2026-12-02)
    ('b1AtK_k0log without a complete finder',
     'theorem b1AtK_k0log (F : RootFinder K₀) (hF : F.Complete)\n',
     'theorem b1AtK_k0log (F : RootFinder K₀)\n',
     'a stronger (false: row K-4) statement'),
    ('b1AtK_k0log without the form',
     '    (hα : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst j) α) :\n    b1FamK F T (T.D b) α ≠ .undecided :=',
     '    :\n    b1FamK F T (T.D b) α ≠ .undecided :=',
     'a stronger (false: row K-5) statement'),
    ('dyn_total without hS',
     'theorem RunParamsE.dyn_total (F : RootFinder K₀) (hF : F.Complete)\n    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →\n      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :\n    (RunParamsE.dyn F).TotalE checkTowerS :=',
     'theorem RunParamsE.dyn_total (F : RootFinder K₀) (hF : F.Complete) :\n    (RunParamsE.dyn F).TotalE checkTowerS :=',
     'a stronger statement'),
    ('liNonLogK with the undecided oracle',
     '    (fun T lc w => limitedIntegrateXK T lc w) (combFamK F) T lc w\nexample : @S2bStatements.liNonLogK_C',
     '    (fun T lc w => limitedIntegrateXK T lc w) (fun _ _ _ => .undecided) T lc w\nexample : @S2bStatements.liNonLogK_C',
     'a different body (rfl fails)'),
    ('liDyn always through the non-log route',
     '  if Risch.PF.logTowerB T then limitedIntegrateXK T lc w else liNonLogK F T lc w\nexample : @S2bStatements.liDyn_C',
     '  liNonLogK F T lc w\nexample : @S2bStatements.liDyn_C',
     'a different body'),
    ('rdeDynK with the undecided oracle',
     '  rdeDynOrcK (combFamK F) T b fc g\nexample : @S2bStatements.rdeDynK_C',
     '  rdeDynOrcK (fun _ _ _ => .undecided) T b fc g\nexample : @S2bStatements.rdeDynK_C',
     'a different body'),
    # stage S2b-E1b-i′ (the lead, 2026-12-03)
    ('b1TargetK_ofQ without hηr',
     '    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)\n    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)\n    (hcη : checkTowerIntegral T η cη = true)',
     '    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)\n    (hcη : checkTowerIntegral T η cη = true)',
     'a stronger statement'),
    ('b1TargetK_ofQ without the exponent agreement',
     '    (b1TargetK (K₀ := ℚ) T cη.toK cα.toK).isNone = (Risch.B1.b1Target T cη cα).isNone ∧\n      ((b1TargetK (K₀ := ℚ) T cη.toK cα.toK).map (·.1)) = ((Risch.B1.b1Target T cη cα).map (·.1)) :=',
     '    (b1TargetK (K₀ := ℚ) T cη.toK cα.toK).isNone = (Risch.B1.b1Target T cη cα).isNone :=',
     'a weaker statement'),
    ('isK₀LogForm_not_c1 without the constants hypothesis',
     'theorem isK₀LogForm_not_c1 [Differential (FQ 1)] [Fact (∀ c : FQ 1, c′ = 0)] :',
     'theorem isK₀LogForm_not_c1 [Differential (FQ 1)] :',
     'a stronger statement'),
    ('isK₀LogForm_not_c1 at c₀ (which is in the form)',
     '      (algebraMap (FQ 1) (RatFunc (FQ 1)) (FQ.fvar 1 1) / RatFunc.X) :=',
     '      (algebraMap (FQ 1) (RatFunc (FQ 1)) (FQ.fvar 1 0) / RatFunc.X) :=',
     'a false statement (c₀/x is in K₀-log form)'),
    # stage S2b-E1b-ii′ (the lead, 2026-12-03; decision (i): the two hS-dropping perturbations)
    ('liNonLogK_ofQ without hS',
     'theorem liNonLogK_ofQ\n    (hS : ∀ orc : ElemOracleFamK ℚ, OracleCorrectAllK orc →\n      (RunParamsE.dynOrc rootFinderQ orc).SoundE.{0} checkTowerS)\n    {n : ℕ}',
     'theorem liNonLogK_ofQ\n    {n : ℕ}',
     'a stronger statement (decision (i))'),
    ('rdeDynK_ofQ without hS',
     'theorem rdeDynK_ofQ\n    (hS : ∀ orc : ElemOracleFamK ℚ, OracleCorrectAllK orc →\n      (RunParamsE.dynOrc rootFinderQ orc).SoundE.{0} checkTowerS)\n    {n : ℕ}',
     'theorem rdeDynK_ofQ\n    {n : ℕ}',
     'a stronger statement (decision (i))'),
    ('liKind reading no as fail',
     '  | .no => .no\n  | .fail => .fail\nexample : @S2bStatements.liKind_C',
     '  | .no => .fail\n  | .fail => .fail\nexample : @S2bStatements.liKind_C',
     'a different body (rfl fails)'),
    # stage E2-c (N4; the lead, 2026-12-03)
    ('N4 without the reader law',
     '    (hread : ∀ (R : Poly K) (r : Poly K₀), ops.readMonic R = some r →\n      ops.liftP r = CompPoly.CPolynomial.C R.leadingCoeff⁻¹ * R)\n    (tp : Poly K) (split : Poly K → SplitEvX K)',
     '    (tp : Poly K) (split : Poly K → SplitEvX K)',
     'a stronger statement'),
    ('N4 without the split witnesses',
     '    (hsplit : ∀ d : Poly K, d ≠ 0 → (split d).check tp d = true) (f : Frac K) :\n    (CompPoly.CPolynomial.toPoly (weakNormEvForGK ops tp split f).r₀).eval 0 ≠ 0 :=',
     '    (f : Frac K) :\n    (CompPoly.CPolynomial.toPoly (weakNormEvForGK ops tp split f).r₀).eval 0 ≠ 0 :=',
     'a stronger statement'),
    ('N4 at 1 instead of 0',
     '    (CompPoly.CPolynomial.toPoly (weakNormEvForGK ops tp split f).r₀).eval 0 ≠ 0 :=',
     '    (CompPoly.CPolynomial.toPoly (weakNormEvForGK ops tp split f).r₀).eval 1 ≠ 0 :=',
     'another statement'),
    # stage E2-e (the lead, 2026-12-03)
    ('dynOrc_sound without the oracle\'s correctness',
     'theorem RunParamsE.dynOrc_sound (F : RootFinder K₀) (orc : ElemOracleFamK K₀)\n    (hc : OracleCorrectAllK orc) : (RunParamsE.dynOrc F orc).SoundE.{u} checkTowerS :=',
     'theorem RunParamsE.dynOrc_sound (F : RootFinder K₀) (orc : ElemOracleFamK K₀)\n    : (RunParamsE.dynOrc F orc).SoundE.{u} checkTowerS :=',
     'a stronger statement (false: orcNo)'),
    ('dynOrc_sound at universe 0 only',
     '    (hc : OracleCorrectAllK orc) : (RunParamsE.dynOrc F orc).SoundE.{u} checkTowerS :=',
     '    (hc : OracleCorrectAllK orc) : (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS :=',
     'a weaker statement (realizations in Type only)'),
    ('dyn_sound at universe 0 only',
     'theorem RunParamsE.dyn_sound (F : RootFinder K₀) : (RunParamsE.dyn F).SoundE.{u} checkTowerS :=',
     'theorem RunParamsE.dyn_sound (F : RootFinder K₀) : (RunParamsE.dyn F).SoundE.{0} checkTowerS :=',
     'a weaker statement (realizations in Type only)'),
    ('dyn_sound for the empty finder only',
     'theorem RunParamsE.dyn_sound (F : RootFinder K₀) : (RunParamsE.dyn F).SoundE.{u} checkTowerS :=',
     'theorem RunParamsE.dyn_sound : (RunParamsE.dyn (RootFinder.empty K₀)).SoundE.{u} checkTowerS :=',
     'a weaker statement (one finder)'),
    # stage S2b-R (C-S4, C-S5 signed in v3.4; C-D16's lemma and `FQ.freeSub` for sign-off, 2026-12-03)
    ('C-S4 without the check',
     '    (rc : RelCert) (hc : rc.check rep (symVar k rc.j) σ Lg = true) {K₀ : Type} [Field K₀]',
     '    (rc : RelCert) {K₀ : Type} [Field K₀]',
     'a stronger statement (false: any certificate)'),
    ('C-S4 with hE only at j',
     '    (hE : ∀ en (hz : en ∈ Lg.zip rc.ns), (en.2 ≠ 0 ∨ en.1.idx = rc.j) →',
     '    (hE : ∀ en (hz : en ∈ Lg.zip rc.ns), (en.1.idx = rc.j) →',
     'a stronger statement'),
    ('C-S5 without irreducibility',
     '    (hp : p.Prime) (β : F₀) (hβ : β′ = 0) (hirr : ∀ b : F₀, b ^ p ≠ β)',
     '    (hp : p.Prime) (β : F₀) (hβ : β′ = 0)',
     'a stronger statement (false at β = 1)'),
    ('C-S5 one direction only',
     '    HasElementaryIntegralAnyConstants F (∑ i : Fin p, α ^ (i : ℕ) * algebraMap F₀ F (fs i)) ↔',
     '    HasElementaryIntegralAnyConstants F (∑ i : Fin p, α ^ (i : ℕ) * algebraMap F₀ F (fs i)) →',
     'a weaker statement'),
    ('C-S5 without finite dimension',
     '    [FiniteDimensional F₀ F] (α : F)',
     '    (α : F)',
     'a stronger statement'),
    ('C-D16 without the tower check',
     '    (T : TowerK (FQ m) n) (hT : towerFreeOfVar rep v T = true) :\n    ∃ T₀ : TowerK (FQ.freeSub m v) n,',
     '    (T : TowerK (FQ m) n) :\n    ∃ T₀ : TowerK (FQ.freeSub m v) n,',
     'a stronger statement (false: a tower mentioning c_v)'),
    ('C-D16 without c_v ∉ F₀',
     '        x ∈ (LvlK.mapRH (FQ.freeSub m v).subtype n).fieldRange) ∧\n      LvlK.cst n (FQ.fvar m ⟨v, hv⟩) ∉ (LvlK.mapRH (FQ.freeSub m v).subtype n).fieldRange :=',
     '        x ∈ (LvlK.mapRH (FQ.freeSub m v).subtype n).fieldRange) :=',
     'a weaker statement'),
    ('freeSub fixed by the shift twice',
     '  ((shiftF m v).comp (toFracRH m)).eqLocusField (toFracRH m)',
     '  (((shiftF m v).comp (shiftF m v)).comp (toFracRH m)).eqLocusField (toFracRH m)',
     'a different body (rfl fails)'),
    ('shiftP shifts by 2',
     "  aeval fun i => if (i : ℕ) = v then X i + C s else X i",
     "  aeval fun i => if (i : ℕ) = v then X i + C (2 * s) else X i",
     'a different body (rfl fails)'),
    ('RelCert.check without the prime test',
     '  decide rc.p.Prime && rc.ns.length == Lg.length &&',
     '  rc.ns.length == Lg.length &&',
     'a different body (rfl fails)'),
    ('RelCert.check without the freeness of β',
     '    | _ => false) &&\n  freeOfVar rep v (rc.beta σ Lg)',
     '    | _ => false)',
     'a different body (rfl fails)'),
    ('irrCheck accepts a zero β',
     '  | some q => q ≠ 0 && !isPowQ q p',
     '  | some q => !isPowQ q p',
     'a different body (rfl fails)'),
    ('natRootExact.go with one more step',
     'def natRootExact_C (a p : ℕ) : Bool :=\n  natRootExact.go a p (Nat.log 2 a + 2) 0 a',
     'def natRootExact_C (a p : ℕ) : Bool :=\n  natRootExact.go a p (Nat.log 2 a + 3) 0 a',
     'a different body (rfl fails)'),
    ('spMentionsTs ignores the tail',
     '  | (_, a) :: ts => spMentions v a || spMentionsTs v ts\nexample : @S2bStatements.spMentionsTs_C',
     '  | (_, a) :: ts => spMentions v a\nexample : @S2bStatements.spMentionsTs_C',
     'a different body (pin_def fails)'),
    # stage S2b-C1 (the lead, 2026-12-03)
    ('otherSub generated by c_v',
     '  Subfield.closure {y | ∃ w : Fin (m + 1), (w : ℕ) ≠ v ∧ y = FQ.fvar m w}',
     '  Subfield.closure {y | ∃ w : Fin (m + 1), (w : ℕ) = v ∧ y = FQ.fvar m w}',
     'a different body (rfl fails)'),
    ('evF sends every variable to c_0',
     '  eval₂Hom (Int.castRingHom _) (FQ.fvar m)\nexample : @S2bStatements.evF_C',
     '  eval₂Hom (Int.castRingHom _) (fun _ => FQ.fvar m 0)\nexample : @S2bStatements.evF_C',
     'a different body (rfl fails)'),
    ('otherRing without the variables',
     '  Subring.closure ((FQ.otherSub m v : Set (FQ m)) ∪ Set.range (FQ.fvar m))',
     '  Subring.closure ((FQ.otherSub m v : Set (FQ m)))',
     'a different body (rfl fails)'),
    ('isPowQ_complete without 0 < p',
     'theorem isPowQ_complete (q r : ℚ) (p : ℕ) (hp : 0 < p) (h : r ^ p = q) : isPowQ q p = true :=',
     'theorem isPowQ_complete (q r : ℚ) (p : ℕ) (h : r ^ p = q) : isPowQ q p = true :=',
     'a stronger statement'),
    ('irrCheck_sound without 0 < p',
     'theorem irrCheck_sound (rep : FQRep) (pt : ℕ → ℚ) (p : ℕ) (hp : 0 < p) (β : FQ m)',
     'theorem irrCheck_sound (rep : FQRep) (pt : ℕ → ℚ) (p : ℕ) (β : FQ m)',
     'a stronger statement'),
    ('subOther without c_v ∉ F₀',
     '        x ∈ (LvlK.mapRH (FQ.otherSub m v).subtype n).fieldRange) ∧\n      LvlK.cst n (FQ.fvar m ⟨v, hv⟩) ∉ (LvlK.mapRH (FQ.otherSub m v).subtype n).fieldRange :=',
     '        x ∈ (LvlK.mapRH (FQ.otherSub m v).subtype n).fieldRange) :=',
     'a weaker statement'),
    ('not_anyConst_of_constExt without generation',
     '    (hgen : IntermediateField.adjoin C (Set.range Φ) = ⊤) {g : F}',
     '    {g : F}',
     'a stronger statement (false: Φ = 0-dimensional image)'),
    # stage S2b-C2 (the lead, 2026-12-03)
    ('integrateE: runCert without the witness refusal (decision (1))',
     '    if c.hasW then .refused .notFree else\n',
     '',
     'a different body (rfl fails)'),
    ('integrateE: relRoute without the witness refusal (decision (a))',
     '    if !kummer || c.hasW then .refused .notFree',
     '    if !kummer then .refused .notFree',
     'a different body (rfl fails)'),
    ('freeE without the per-entry points',
     '  ledgerFreeB (cfFQ rep k J) L || ledgerFreeAt rep k J (pp rep (logBs L)) L\nexample : @S2bStatements.freeE_C',
     '  ledgerFreeB (cfFQ rep k J) L\nexample : @S2bStatements.freeE_C',
     'a different body (rfl fails)'),
    ('zeroLogs taking every log entry',
     '    | .logK i _ b false => if b = 1 then some i else none\n    | _ => none\nexample : @S2bStatements.zeroLogs_C',
     '    | .logK i _ b false => some i\n    | _ => none\nexample : @S2bStatements.zeroLogs_C',
     'a different body (rfl fails)'),
    ('C-S7 at kummer := false only',
     '    (B : TowerBuilderFQ k) (rep : FQRep) : ExpSound (integrateE P rel zr pp kummer B rep) :=',
     '    (B : TowerBuilderFQ k) (rep : FQRep) : ExpSound (integrateE P rel zr pp false B rep) :=',
     'a weaker statement'),
    ('C-S7 without B-S1',
     '    (hP : ∀ m, (P m).SoundE.{0} checkTowerS) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)\n    (B : TowerBuilderFQ k) (rep : FQRep) : ExpSound',
     '    (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)\n    (B : TowerBuilderFQ k) (rep : FQRep) : ExpSound',
     'a stronger statement (false: unsound parameters)'),
    ('C-S1 over kummer := false',
     '    (hcase : match integrateE P rel zr pp true B rep e₀ with',
     '    (hcase : match integrateE P rel zr pp false B rep e₀ with',
     'another statement'),
    ('C-S3 without the log tower',
     '    (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true)',
     '    (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o)',
     'a stronger statement (false: an exp tower)'),
    # C-S3b, option (B) (the lead, 2026-12-03)
    ('C-S3b without hlog',
     '    (rep : FQRep) (e₀ : ExprK (FQ k)) (n : ℕ)\n    (hlog : ∀ (c : RepCertK) (o : RepOutK (FQ k)), buildS e₀ = some c → repOfS e₀ c = .ok o →\n      logTowerB o.T = true) :',
     '    (rep : FQRep) (e₀ : ExprK (FQ k)) (n : ℕ) :',
     'a stronger statement (the known-debt case, unproved)'),
    ('kindN merging integral and notElementary',
     '  | .integral .. => 0 | .notElementary => 1 | .unknown => 2 | .invalidTower _ => 3\nexample : @S2bStatements.kindN_C',
     '  | .integral .. => 0 | .notElementary => 0 | .unknown => 2 | .invalidTower _ => 3\nexample : @S2bStatements.kindN_C',
     'a different body (rfl fails)'),
    ('ResultE.kind without the witness answers',
     '  | .viaP _ _ _ r | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r | .ranAbsW _ _ _ _ _ _ r\n  | .ranGenW _ _ _ _ r => some (kindN r)',
     '  | .viaP _ _ _ r | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r => some (kindN r)',
     'a different body (rfl fails)'),
    # stage S2b-P1 (the lead, 2026-12-07)
    ('buildFQ_noW without the no-log hypothesis',
     '    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)\n    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) : c.hasW = false :=',
     '    (hsfin : sfIn e₀ = true)\n    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) : c.hasW = false :=',
     'a stronger statement (the proof no longer applies)'),
    ('buildFQ_noW claiming a witness generator',
     '(hb : buildFQ rep k e₀ = .ok c) : c.hasW = false :=\n  by\n  first | (apply _root_.Risch.S2b.buildFQ_noW',
     '(hb : buildFQ rep k e₀ = .ok c) : c.hasW = true :=\n  by\n  first | (apply _root_.Risch.S2b.buildFQ_noW',
     'a false statement (the proof no longer applies)'),
    # known debt 27, steps 3–4 (the lead, 2026-12-09): S2bInR v4 and buildFQ_ledgerFree without hn1/hn2;
    # the narrowings' predicates are deleted, so the "narrowed again" forgeries restate them inline
    ('S2bInR narrowed again (no exp inside an exp argument)',
     '  S2bIn e₀ ∧ expArgHasLog e₀ = false\nexample : @S2bStatements.S2bInR_C',
     '  S2bIn e₀ ∧ expArgHasLog e₀ = false ∧ (e₀.subterms.any fun s => match s with | .exp a => a.subterms.any (fun t => match t with | .exp _ => true | _ => false) | _ => false) = false\nexample : @S2bStatements.S2bInR_C',
     'a different body (rfl fails)'),
    ('S2bInR without the no-log condition',
     '  S2bIn e₀ ∧ expArgHasLog e₀ = false\nexample : @S2bStatements.S2bInR_C',
     '  S2bIn e₀ ∧ True\nexample : @S2bStatements.S2bInR_C',
     'a different body (rfl fails)'),
    ('buildFQ_ledgerFree with a narrowing back (no exp inside an exp argument)',
     '(hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)\n    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :\n    LedgerFree',
     '(hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false) (hn : (e₀.subterms.any fun s => match s with | .exp a => a.subterms.any (fun t => match t with | .exp _ => true | _ => false) | _ => false) = false)\n    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :\n    LedgerFree',
     'a weaker statement (#same_type fails)'),
    ('buildFQ_ledgerFree without the no-log hypothesis',
     '(hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)\n    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :\n    LedgerFree',
     '(hsfin : sfIn e₀ = true)\n    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :\n    LedgerFree',
     'a stronger statement (the proof no longer applies)'),
    ('buildFQ_ledgerFree for any representative',
     'theorem buildFQ_ledgerFree (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k : ℕ)',
     'theorem buildFQ_ledgerFree (rep : FQRep) (k : ℕ)',
     'a stronger statement (the proof no longer applies)'),
    ('buildFQ_ledgerFree without the nonzero log entries',
     '    LedgerFree (symsFQ k (nEL e₀)) c.ledger ∧ ∀ x ∈ logBs c.ledger, x ≠ 0 :=',
     '    LedgerFree (symsFQ k (nEL e₀)) c.ledger :=',
     'a different statement (#same_type fails)'),
    ('runE with ptNone',
     '  integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn zrDyn ptDyn kummer B rep\nexample : @S2bStatements.runE_C',
     '  integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn zrDyn ptNone kummer B rep\nexample : @S2bStatements.runE_C',
     'a different body (rfl fails)'),
    ('runE ignoring kummer',
     '  integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn zrDyn ptDyn kummer B rep\nexample : @S2bStatements.runE_C',
     '  integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn zrDyn ptDyn true B rep\nexample : @S2bStatements.runE_C',
     'a different body (rfl fails)'),
    ('Decided without notElementary',
     '    | .integral _ _ | .notElementary => True\n    | _ => False\n  | .ranRel _ _ _ _ _ _ parts =>\n    parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true ∨\n    parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true\n  | .refused _ => False\nexample : @S2bStatements.ResultE_Decided_C',
     '    | .integral _ _ => True\n    | _ => False\n  | .ranRel _ _ _ _ _ _ parts =>\n    parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true ∨\n    parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true\n  | .refused _ => False\nexample : @S2bStatements.ResultE_Decided_C',
     'a different body (rfl fails)'),
    ('ADR 0063 E3 Hyp: ranGen reading CertInA again (the subring specialization restored)',
     "        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S ∧\n        CertInAκ (cfFQ rep k (nEL e₀)).σ c o κ' S\n  | .ranAbsW",
     "        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S ∧\n        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ\n          ((cfFQ rep k (nEL e₀)).σ.map κ') S\n  | .ranAbsW",
     'a different body (rfl fails)'),
    ('ADR 0063 E3 Hyp: ranGenW reading CertInA again',
     "        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S' ∧\n        CertInAκ (cfFQ rep k (nEL e₀)).σ c o κ' S'\n  | .ranRel",
     "        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S' ∧\n        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ\n          ((cfFQ rep k (nEL e₀)).σ.map κ') S'\n  | .ranRel",
     'a different body (rfl fails)'),
    ('ADR 0063 E3 Hyp: ranGen without the certificate reading',
     "        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S ∧\n        CertInAκ (cfFQ rep k (nEL e₀)).σ c o κ' S\n  | .ranAbsW",
     "        LedgerConsistent (cfFQ rep k (nEL e₀)).σ o.ledger κ' S\n  | .ranAbsW",
     'a different body (rfl fails)'),
    ('ADR 0063 S4-S6 without LedgerIndep (false: dependent constants)',
     "    (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)\n    (hcase : match runE",
     "    (hcase : match runE",
     'a stronger statement (the proof no longer applies)'),
    ('ADR 0063 S4-S6 without NoWitRun',
     "theorem hyp_real_indep (rep : FQRep) (e₀ : ExprK (FQ k))\n    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)\n",
     "theorem hyp_real_indep (rep : FQRep) (e₀ : ExprK (FQ k))\n",
     'a different statement (#same_type fails)'),
    ('ADR 0063 S4-S6 claiming ranRel too',
     "    (hcase : match runE (towerBuilderFQ k) rep true e₀ with\n      | .ranRel .. => False\n      | _ => True) :\n    (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r) :=",
     "    (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r) :=",
     'a stronger statement (the proof no longer applies)'),
    ('ADR 0063 S4-S6 hκ implicit',
     "    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)\n    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))\n    (hi : LedgerIndep",
     "    (κ : FQ k →+* ℂ) (r : ℝ) {hκ : RealK κ}\n    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))\n    (hi : LedgerIndep",
     'a binder kind (#same_binders fails)'),
    # ADR 0064 N1 (signed off 2026-12-11): the radical route's definitions and statements
    ('ADR 0064 N1-D6 HypRad without the degree clause',
     "      LinearIndependent (κ'.comp (freeField rep k J rc.dep).subtype).fieldRange\n        (fun e : {e // e ∈ boxIdx (rc.gens.map (·.n))} =>\n          (((rc.gens.attach.zip",
     "      True ∨ LinearIndependent (κ'.comp (freeField rep k J rc.dep).subtype).fieldRange\n        (fun e : {e // e ∈ boxIdx (rc.gens.map (·.n))} =>\n          (((rc.gens.attach.zip",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-D6 HypRad without the scales clause (CertInA\'s division clause, added at N1.1)',
     "    (∀ pa ∈ vs, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A) ∧\n    ∃ hθ : ∀ g ∈ rc.gens, g.mono (cfFQ rep k J).σ Lg ∈ radRing rep k J rc.dep,\n      LinearIndependent",
     "    ∃ hθ : ∀ g ∈ rc.gens, g.mono (cfFQ rep k J).σ Lg ∈ radRing rep k J rc.dep,\n      LinearIndependent",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-D6 HypRad (A1): the degree clause read at the dependent symbols, not the monomials',
     "            ψ ⟨ge.1.1.mono (cfFQ rep k J).σ Lg, hθ ge.1.1 ge.1.2⟩ ^ ge.2).prod : C))\nexample : @S2bStatements.HypRad_C",
     "            ψ ⟨ge.1.1.mono (cfFQ rep k J).σ Lg, hθ ge.1.1 ge.1.2⟩ ^ 1).prod : C))\nexample : @S2bStatements.HypRad_C",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-D2 RadGen.check without 2 ≤ n',
     "  2 ≤ g.n && g.us.length == Lg.length &&\n  (Lg.zip g.us).all",
     "  1 ≤ g.n && g.us.length == Lg.length &&\n  (Lg.zip g.us).all",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-D2 RadGen.check without the radicand free of the dependent symbols',
     "    (Lg.zip g.ns).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0) &&\n  depFree rep k dep (freeMono σ Lg g.ns)\nexample : @S2bStatements.RadGen_check_C",
     "    (Lg.zip g.ns).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0)\nexample : @S2bStatements.RadGen_check_C",
     'a different body (rfl fails)'),
    ('ADR 0064 A1 RadGen.mono read by list position (§11)',
     "  (Lg.zip g.us).foldr (fun eu acc => eu.1.b σ ^ eu.2 * acc) 1\nexample : @S2bStatements.RadGen_mono_C",
     "  (g.us.zipIdx.map fun ui => σ.getD ui.2 0 ^ ui.1).prod\nexample : @S2bStatements.RadGen_mono_C",
     'a different body (rfl fails)'),
    ('ADR 0064 A1 RadGen.expo read by list position (§11)',
     "  (Lg.zip g.us).foldr (fun eu acc => (eu.2 : FQ m) * eu.1.a σ + acc) 0\nexample : @S2bStatements.RadGen_expo_C",
     "  (g.us.zipIdx.map fun ui => (ui.1 : FQ m) * (Lg.getD ui.2 (.expK 0 0)).a σ).sum\nexample : @S2bStatements.RadGen_expo_C",
     'a different body (rfl fails)'),
    ('ADR 0064 A1 RadGen.check: the monomial allowed on any entry (§11)',
     "  (Lg.zip g.us).all (fun eu => eu.2 == 0 ||\n    (dep.contains eu.1.idx && match eu.1 with | .expK .. => true | _ => false)) &&",
     "  (Lg.zip g.us).all (fun eu => eu.2 == 0 || dep.contains eu.1.idx) &&",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-D2 RadDer.check without the exponent identity',
     "      decide (aj = ((gens.zip d.cs).map fun gc => (gc.2 : FQ m) * gc.1.expo σ Lg).sum +\n        (Lg.zip d.ms).foldr (fun en acc => (en.2 : FQ m) * en.1.a σ + acc) 0)\n    | _ => false) &&",
     "      true\n    | _ => false) &&",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-D2 RadCert.check without the derived symbols checked',
     "  rc.ders.all (RadDer.check rep k rc.dep σ Lg rc.gens) &&\n  Lg.all fun ent =>",
     "  Lg.all fun ent =>",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-D3 rels without the derived terms',
     "      (θ gh.1 ^ gh.1.n - LvlK.cst n (freeMono σ Lg gh.1.ns)) * gh.2).sum +\n    ((rc.ders.zip ks).map fun dk =>\n      (LvlK.cst n (σ.getD dk.1.j 0) - mono dk.1.cs * LvlK.cst n (freeMono σ Lg dk.1.ms)) * dk.2).sum\nexample : @S2bStatements.rels_C",
     "      (θ gh.1 ^ gh.1.n - LvlK.cst n (freeMono σ Lg gh.1.ns)) * gh.2).sum\nexample : @S2bStatements.rels_C",
     'a different body (rfl fails)'),
    ('ADR 0064 §13 F4 SplitCertR.check without N0 nonzero',
     "  (coeffsF n n0).all (depFree rep k rc.dep) && decide (n0 ≠ 0) &&\n  decide (sc.d * top",
     "  (coeffsF n n0).all (depFree rep k rc.dep) &&\n  decide (sc.d * top",
     'a different body (rfl fails)'),
    ('ADR 0064 §13 F4 SplitCertR.check without N0 free of the dependent symbols',
     "  (coeffsF n n0).all (depFree rep k rc.dep) && decide (n0 ≠ 0) &&",
     "  decide (n0 ≠ 0) &&",
     'a different body (rfl fails)'),
    ('ADR 0064 §13 F4 SplitCertR.check without the side condition on d',
     "  sc.hs.all side && sc.ks.all side && side sc.d && sc.hs'.all side && sc.ks'.all side &&",
     "  sc.hs.all side && sc.ks.all side && sc.hs'.all side && sc.ks'.all side &&",
     'a different body (rfl fails)'),
    ('ADR 0064 §13 F4 SplitCertR.check without the side condition on hs\'',
     "  sc.hs.all side && sc.ks.all side && side sc.d && sc.hs'.all side && sc.ks'.all side &&",
     "  sc.hs.all side && sc.ks.all side && side sc.d && sc.ks'.all side &&",
     'a different body (rfl fails)'),
    ('ADR 0064 §13 F4 SplitCertR.check without the lengths of hs\', ks\'',
     "  sc.hs'.length == rc.gens.length && sc.ks'.length == rc.ders.length &&\n",
     "",
     'a different body (rfl fails)'),
    ('ADR 0064 §13 F4 SplitCertR.check, the identity without the multiplier',
     "  decide (sc.d * top = ((box.zip sc.fs)",
     "  decide (top = ((box.zip sc.fs)",
     'a different body (rfl fails)'),
    ('ADR 0064 §13 F4 SplitCertR.n0 as d (without the relation terms)',
     "  sc.d - rels σ Lg rc sc.hs' sc.ks'\nexample",
     "  sc.d\nexample",
     'a different body (rfl fails)'),
    ('ADR 0064 §13 F4 SplitCertR.parts not divided by N0',
     "  sc.fs.map (· / sc.n0 σ Lg rc)\nexample",
     "  sc.fs\nexample",
     'a different body (rfl fails)'),
    ('ADR 0064 §13 F4 SplitCertR without the multiplier',
     "  d : LvlK (FQ m) n\n  hs' : List (LvlK (FQ m) n)\n  ks' : List (LvlK (FQ m) n)\n#same_inductive",
     "  hs' : List (LvlK (FQ m) n)\n  ks' : List (LvlK (FQ m) n)\n#same_inductive",
     'a different structure (#same_inductive fails)'),
    ('ADR 0064 §13 F4 radRoute running fs, not the parts',
     "  | some (rc, sc) => some (rc, sc, (sc.parts cf.σ o.ledger rc).map fun fi =>\n      ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)\nexample : @S2bStatements.radRoute_C",
     "  | some (rc, sc) => some (rc, sc, sc.fs.map fun fi =>\n      ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)\nexample : @S2bStatements.radRoute_C",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-D1′ RadDer without its free factor',
     "  cs : List ℕ\n  ms : List ℤ\n  deriving DecidableEq\n#same_inductive S2bStatements.RadDer_C",
     "  cs : List ℕ\n  deriving DecidableEq\n#same_inductive S2bStatements.RadDer_C",
     'a different structure (#same_inductive fails)'),
    ('ADR 0064 N1-D3 SplitCertR.check without the parts free of the dependent symbols',
     "  sc.fs.all (fun fi => (coeffsF n fi).all (depFree rep k rc.dep)) &&\n  sc.hs.all side",
     "  sc.hs.all side",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-D5 radRoute without freeE on the free entries',
     "      cand.1.dep.all (fun j => towerFreeOfVar rep (symVar k j) o.T) &&\n      freeE rep pp k (nEL e₀) (o.ledger.filter fun ent => !cand.1.dep.contains ent.idx)\n  match (rad cf.σ o.ledger o.top).find? ok with\n  | none => none\n  | some (rc, sc) => some (rc, sc, (sc.parts cf.σ o.ledger rc).map fun fi =>\n      ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)\nexample : @S2bStatements.radRoute_C",
     "      cand.1.dep.all (fun j => towerFreeOfVar rep (symVar k j) o.T)\n  match (rad cf.σ o.ledger o.top).find? ok with\n  | none => none\n  | some (rc, sc) => some (rc, sc, (sc.parts cf.σ o.ledger rc).map fun fi =>\n      ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)\nexample : @S2bStatements.radRoute_C",
     'a different body (rfl fails)'),
    ('ADR 0064 N1-S2 kummer_tower_elem_iff without the independence',
     "    (hli : LinearIndependent F₀ (fun e : {e // e ∈ boxIdx ns} =>\n      ((List.finRange ns.length).map fun g => θ g ^ e.1.getD g 0).prod))\n    (fs : List ℕ → F₀) :",
     "    (fs : List ℕ → F₀) :",
     'a stronger statement (the proof no longer applies)'),
    ('ADR 0064 N1-S3 radRoute_sound without HypRad',
     "    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X)\n    (hyp : HypRad rep k (nEL e₀) κ S o.ledger rc o.sh c.visit) :\n    (parts.all",
     "    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :\n    (parts.all",
     'a stronger statement (the proof no longer applies)'),
    ('ADR 0064 N1-S3 radRoute_sound without hW',
     "(hd : o.descent = none) (hW : c.hasW = false)\n    (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)\n    (parts :",
     "(hd : o.descent = none)\n    (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)\n    (parts :",
     'a stronger statement (the proof no longer applies)'),
    ('ADR 0064 N1-S1′ radDer_sound without the generators checked',
     "    (hgc : ∀ g ∈ gens, g.check rep k dep σ Lg = true)\n",
     "",
     'a stronger statement (the proof no longer applies)'),
    ('ADR 0064 N1-S1 radGen_sound without the generator check',
     "(dep : List ℕ) (g : RadGen) (hc : g.check rep k dep σ Lg = true)\n",
     "(dep : List ℕ) (g : RadGen)\n",
     'a stronger statement (the proof no longer applies)'),
    ('ADR 0064 ResultE.ranRel carrying the relation certificate again',
     "      (hd : o.descent = none) (rc : RadCert) (sc : SplitCertR (k + nEL e₀) o.n)",
     "      (hd : o.descent = none) (rc : RelCert) (sc : SplitCertR (k + nEL e₀) o.n)",
     'a different inductive (#same_inductive fails)'),
    ('RefuseE.Meaning trivial',
     '  | _ => ¬ (ValidC e₀ ∧ S e₀)\nexample : @S2bStatements.RefuseE_Meaning_C',
     '  | _ => True\nexample : @S2bStatements.RefuseE_Meaning_C',
     'a different body (rfl fails)'),
    ('ADR 0063 E1 RefuseE.Meaning: the builder clause trivial',
     '  | .builder w => w.Meaning (cfFQ rep k (nEL e₀)) e₀\n',
     '  | .builder w => True\n',
     'a different body (rfl fails)'),
    ('ADR 0063 E1 RefuseE.Meaning: the builder clause read at a configuration with no symbols',
     '  | .builder w => w.Meaning (cfFQ rep k (nEL e₀)) e₀\n',
     '  | .builder w => w.Meaning (cfFQ rep k 0) e₀\n',
     'a different body (rfl fails)'),
    ('ExpCompleteOn without refused_meaning',
     '  refused_meaning : ∀ e₀ why, run e₀ = .refused why → why.Meaning rep S e₀\n#same_inductive S2bStatements.ExpCompleteOn_C',
     '#same_inductive S2bStatements.ExpCompleteOn_C',
     'a different structure (#same_inductive fails)'),
    ('relDyn with another body',
     'def relDyn_C : RelProp := fun _ _ _ => []',
     'def relDyn_C : RelProp := fun σ _ _ => if σ.length = 7 then [] else []',
     'a different body (rfl fails)'),
    ('zrDyn with another body',
     'def zrDyn_C : ZeroRebuild k := zrNone',
     'def zrDyn_C : ZeroRebuild k := fun _ _ L => if L = [] then none else none',
     'a different body (rfl fails)'),
    ('C-S2 for any representative',
     'theorem integrateE_completeOn (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :\n    ExpCompleteOn (S2bInW₂ rep)',
     'theorem integrateE_completeOn (rep : FQRep) :\n    ExpCompleteOn (S2bInW₂ rep)',
     'a stronger statement (the proof no longer applies)'),
    ('C-S2 on S2bIn',
     '    ExpCompleteOn (S2bInW₂ rep) (runE (towerBuilderFQ k) rep) :=\n  by\n  first | (apply _root_.Risch.S2b.integrateE_completeOn',
     '    ExpCompleteOn S2bIn (runE (towerBuilderFQ k) rep) :=\n  by\n  first | (apply _root_.Risch.S2b.integrateE_completeOn',
     'a stronger statement (the proof no longer applies)'),
    # ADR 0063 step 3 (signed off 2026-12-11, the lead's conditional sign-off)
    ('ADR 0063 S3-S3: C-S2 in its v4 text (S2bInR)',
     '    ExpCompleteOn (S2bInW₂ rep) (runE (towerBuilderFQ k) rep) :=\n  by\n  first | (apply _root_.Risch.S2b.integrateE_completeOn',
     '    ExpCompleteOn S2bInR (runE (towerBuilderFQ k) rep) :=\n  by\n  first | (apply _root_.Risch.S2b.integrateE_completeOn',
     'the text the widening replaced (type_of% differs)'),
    ('ADR 0063 S3-S4: A2-S8 in its old text (S2bInR)',
     '    ExpCompleteOn (S2bInW₂ repCanon) (runE (towerBuilderFQ k) repCanon) :=',
     '    ExpCompleteOn S2bInR (runE (towerBuilderFQ k) repCanon) :=',
     'the text the widening replaced'),
    ('ADR 0063 S3-S4: A2-S8 for any representative',
     'theorem integrateE_completeOn_repCanon {k : ℕ} :\n    ExpCompleteOn (S2bInW₂ repCanon) (runE (towerBuilderFQ k) repCanon) :=',
     'theorem integrateE_completeOn_repCanon {k : ℕ} (rep : FQRep) :\n    ExpCompleteOn (S2bInW₂ rep) (runE (towerBuilderFQ k) rep) :=',
     'a stronger (unproved: lawfulness) statement'),
    # ADR 0063 step 4.5 (S4-S8, S4-S8b; signed off 2026-12-11)
    ('ADR 0063 S4-S8: C-S2 in its step-3 text (S2bInW)',
     '    ExpCompleteOn (S2bInW₂ rep) (runE (towerBuilderFQ k) rep) :=\n  by\n  first | (apply _root_.Risch.S2b.integrateE_completeOn',
     '    ExpCompleteOn (S2bInW rep) (runE (towerBuilderFQ k) rep) :=\n  by\n  first | (apply _root_.Risch.S2b.integrateE_completeOn',
     'the text step 4 replaced (type_of% differs)'),
    ('ADR 0063 S4-S8: C-S2 on the step-4 class without NoWitRun (stronger)',
     '    ExpCompleteOn (S2bInW₂ rep) (runE (towerBuilderFQ k) rep) :=\n  by\n  first | (apply _root_.Risch.S2b.integrateE_completeOn',
     '    ExpCompleteOn (fun e₀ => S2bInW rep e₀ ∨ InTransClassI rep e₀) (runE (towerBuilderFQ k) rep) :=\n  by\n  first | (apply _root_.Risch.S2b.integrateE_completeOn',
     'a stronger statement (the proof no longer applies)'),
    ('ADR 0063 S4-S8b: A2-S8 in its step-3 text (S2bInW)',
     '    ExpCompleteOn (S2bInW₂ repCanon) (runE (towerBuilderFQ k) repCanon) :=',
     '    ExpCompleteOn (S2bInW repCanon) (runE (towerBuilderFQ k) repCanon) :=',
     'the text step 4 replaced'),
    ('ADR 0063 S3-D1: S2bInW without the S2bInR disjunct',
     '  S2bInR e₀ ∨ (InTransClass e₀ ∧ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW_C',
     '  (InTransClass e₀ ∧ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW_C',
     'another definition (rfl fails)'),
    ('ADR 0063 S3-D1: S2bInW without InTransClass on the run disjunct',
     '  S2bInR e₀ ∨ (InTransClass e₀ ∧ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW_C',
     '  S2bInR e₀ ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀\nexample : @S2bStatements.S2bInW_C',
     'another definition (rfl fails)'),
    ('ADR 0063 S3-D1: S2bInW with NoSymRun (insufficient, ADR 0063 §9.6)',
     '  S2bInR e₀ ∨ (InTransClass e₀ ∧ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW_C',
     '  S2bInR e₀ ∨ (InTransClass e₀ ∧ NoSymRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW_C',
     'another definition (rfl fails)'),
    ('ADR 0063 S3-S1 concluding only c.hasW = false',
     '    c.hasW = false ∧ c.ledger = [] :=\n  by\n  first | (apply _root_.Risch.S2b.buildFQ_noLedger_cert',
     '    c.hasW = false :=\n  by\n  first | (apply _root_.Risch.S2b.buildFQ_noLedger_cert',
     'a weaker statement (type_of% differs)'),
    ('ADR 0063 S3-S1 without NoLedgerRun',
     '    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)\n    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :\n    c.hasW = false ∧ c.ledger = []',
     '    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :\n    c.hasW = false ∧ c.ledger = []',
     'a stronger (false) statement'),
    # ADR 0063 step 4.2 (signed off 2026-12-11)
    ('ADR 0063 S4-D5: S2bInW2 without step 3 scope',
     '  S2bInW rep e₀ ∨ (InTransClassI rep e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW₂_C',
     '  (InTransClassI rep e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW₂_C',
     'another definition (rfl fails)'),
    ('ADR 0063 S4-D5: S2bInW2 without the independence (InTransClass in place of InTransClassI)',
     '  S2bInW rep e₀ ∨ (InTransClassI rep e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW₂_C',
     '  S2bInW rep e₀ ∨ (InTransClass e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW₂_C',
     'another definition (I6: notElementary claimed at a dependent ledger value)'),
    ('ADR 0063 S4-D5: S2bInW2 without NoWitRun',
     '  S2bInW rep e₀ ∨ (InTransClassI rep e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀)\nexample : @S2bStatements.S2bInW₂_C',
     '  S2bInW rep e₀ ∨ InTransClassI rep e₀\nexample : @S2bStatements.S2bInW₂_C',
     'another definition (witness generators: the notFree ADR)'),
    ('ADR 0063 S4-S1c reversed',
     'theorem S2bInW₂_of_S2bInW (rep : FQRep) (e₀ : ExprK (FQ k)) (h : S2bInW rep e₀) :\n    S2bInW₂ rep e₀ :=',
     'theorem S2bInW₂_of_S2bInW (rep : FQRep) (e₀ : ExprK (FQ k)) (h : S2bInW₂ rep e₀) :\n    S2bInW rep e₀ :=',
     'the converse (false: the ledger runs)'),
    ('ADR 0063 S4-S4 (no-descent half) without c.descent = none',
     '(hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :\n    c.hasW = false ∧ ∃ rn,',
     '(hb : buildFQ rep k e₀ = .ok c) :\n    c.hasW = false ∧ ∃ rn,',
     'a stronger statement (pass 2 can change the ledger: 4.0, 6 entries, all with a descent)'),
    ('ADR 0063 S4-S4 (no-descent half) without NoWitRun',
     '    (h : NoWitRun (cfFQ rep k (nEL e₀)) e₀)\n    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :',
     '    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :',
     'a stronger (false) statement (witness certificates)'),
    ('ADR 0063 S4-S4 (no-descent half) with hd implicit',
     '(hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :\n    c.hasW = false ∧ ∃ rn,',
     '(hb : buildFQ rep k e₀ = .ok c) {hd : c.descent = none} :\n    c.hasW = false ∧ ∃ rn,',
     'a binder kind (only #same_binders catches it)'),
    ('ADR 0063 S4-S4 without the descent condition on the ledger claim',
     '(hb : buildFQ rep k e₀ = .ok c) :\n    c.hasW = false ∧ (c.descent = none → ∃ rn,',
     '(hb : buildFQ rep k e₀ = .ok c) :\n    c.hasW = false ∧ (True → ∃ rn,',
     'a stronger statement (pass 2 can change the ledger)'),
    ('ADR 0063 S4-S4 without NoWitRun',
     '    (h : NoWitRun (cfFQ rep k (nEL e₀)) e₀)\n    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :\n',
     '    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :\n',
     'a stronger (false) statement (witness certificates)'),
    ('ADR 0063 S4-S4 claiming a witness generator',
     '(hb : buildFQ rep k e₀ = .ok c) :\n    c.hasW = false ∧ (c.descent = none → ∃ rn,',
     '(hb : buildFQ rep k e₀ = .ok c) :\n    c.hasW = true ∧ (c.descent = none → ∃ rn,',
     'the negated conclusion'),
    ('ADR 0063 S3-S2 reversed',
     'theorem S2bInW_of_S2bInR (rep : FQRep) (e₀ : ExprK (FQ k)) (h : S2bInR e₀) : S2bInW rep e₀ :=',
     'theorem S2bInW_of_S2bInR (rep : FQRep) (e₀ : ExprK (FQ k)) (h : S2bInW rep e₀) : S2bInR e₀ :=',
     'the converse (false: log(log x))'),
    # stage S2b-S (2026-12-08): the draft's last proved statements, moved to Risch/S2b/Final.lean
    ('C-S6 without the membership hypothesis',
     '(S : ExpLog L) {a : L} (ha : a ∈ S.A)\n    (h1 : S.E a = 1) : a = 0 :=',
     '(S : ExpLog L) {a : L}\n    (h1 : S.E a = 1) : a = 0 :=',
     'a stronger statement'),
    ('exists_lawfulRep negated',
     'theorem exists_lawfulRep : ∃ rep : FQRep, ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x :=',
     'theorem exists_lawfulRep : ∃ rep : FQRep, ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) ≠ x :=',
     'a different (false) statement'),
    ('isK₀LogForm_logDeriv without x ≠ 0',
     '(c₀ : K₀) (x : k\') (hx : x ≠ 0) :',
     '(c₀ : K₀) (x : k\') :',
     'a stronger statement'),
    ('isK₀LogForm_deriv of any element',
     "theorem isK₀LogForm_deriv (ι : K₀ →+* k') (c : k') : IsK₀LogForm ι c′ :=",
     "theorem isK₀LogForm_deriv (ι : K₀ →+* k') (c : k') : IsK₀LogForm ι c :=",
     'a different (false) statement'),
    # stage S2b-S (the lead, 2026-12-08): the computability pin of `ptDyn` and `runE` (their
    # `noncomputable` markers removed): a noncomputable value in the pin's place is rejected
    ('ptDyn_exec over a noncomputable proposer',
     'def ptDyn_exec : PtProp := Risch.S2b.ptDyn\n',
     'def ptDyn_exec : PtProp := Classical.choice ⟨Risch.S2b.ptDyn⟩\n',
     'a computable def using a noncomputable value (the pin would miss a re-added marker)'),
    ('runE_exec over a noncomputable run',
     '  Risch.S2b.runE B rep kummer\nend Exec',
     '  Classical.choice ⟨Risch.S2b.runE B rep kummer⟩\nend Exec',
     'a computable def using a noncomputable value (the pin would miss a re-added marker)'),
    ("ptDyn proposing a point where C-S9c's hypotheses fail",
     '      some (FQOps.decPt rep (bs.take i) (bs.getD i 0) h)\n    else none\nexample : @S2bStatements.ptDyn_C',
     '      some (FQOps.decPt rep (bs.take i) (bs.getD i 0) h)\n    else some (ptEnum 0)\nexample : @S2bStatements.ptDyn_C',
     'a different body (rfl fails)'),
    ('C-S9d without the representatives check',
     '    (hb : ∀ b ∈ logBs Lg, b ≠ 0 ∧ (FQOps.rep? rep b).isSome)\n    (hf : LedgerFree (symsFQ k J) Lg) : freeE rep ptDyn k J Lg = true :=',
     '    (hb : ∀ b ∈ logBs Lg, b ≠ 0)\n    (hf : LedgerFree (symsFQ k J) Lg) : freeE rep ptDyn k J Lg = true :=',
     'a stronger statement (a failing representative certifies nothing)'),
    ('C-S9d with the proposer that proposes nothing',
     '    (hf : LedgerFree (symsFQ k J) Lg) : freeE rep ptDyn k J Lg = true :=',
     '    (hf : LedgerFree (symsFQ k J) Lg) : freeE rep ptNone k J Lg = true :=',
     'a stronger statement (false: gA, ledgerFreeB alone)'),
    ('C-S9c lawful form without the lawful representative',
     '    {m : ℕ} (bs : List (FQ m)) (κ : FQ m) (h0 : ∀ b ∈ bs ++ [κ], b ≠ 0) :\n    ∃ n, decEntry rep (ptEnum n) bs κ = true :=',
     '    {m : ℕ} (bs : List (FQ m)) (κ : FQ m) (h0 : True) :\n    ∃ n, decEntry rep (ptEnum n) bs κ = true :=',
     'a stronger statement (a zero entry is never decided)'),
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem rischK₀E_total (P", "theorem  rischK₀E_total (P")]


def split_sections(src):
    """(header, sections): `header` is the text before the first top-level `section NAME` line;
    `sections` lists (name, start, end) character offsets, `end` past the matching `end NAME` line.
    The generator emits every pinned statement in its own section (no section reads another's
    declarations: the per-section positive controls below check this)."""
    lines = src.split("\n")
    offs, o = [], 0
    for line in lines:
        offs.append(o)
        o += len(line) + 1
    secs, i = [], 0
    while i < len(lines):
        if lines[i].startswith("section ") and len(lines[i].split()) == 2:
            name = lines[i].split()[1]
            j = next((j for j in range(i + 1, len(lines)) if lines[j] == f"end {name}"), None)
            if j is None:
                raise ValueError(f"section {name} has no `end {name}`")
            secs.append((name, offs[i], offs[j] + len(lines[j])))
            i = j + 1
        else:
            i += 1
    if not secs:
        raise ValueError("no sections")
    return src[:secs[0][1]], secs


def unit_for(src, secs, olds):
    """The sections holding every pattern, in file order, or None if a pattern is not inside one
    section (in the header, between sections, or across two): that control compiles the whole file."""
    hit = set()
    for o in olds:
        a = src.index(o)
        b = a + len(o)
        k = next((k for k, (_, s, e) in enumerate(secs) if s <= a and b <= e), None)
        if k is None:
            return None
        hit.add(k)
    return sorted(hit)


def section_text(header, src, secs, ks, olds=(), news=()):
    """The header, the sections `ks` (with `olds` replaced by `news`), and the namespace's end."""
    parts = []
    for k in ks:
        t = src[secs[k][1]:secs[k][2]]
        for o, n in zip(olds, news):
            t = t.replace(o, n)
        parts.append(t)
    return header + "\n\n".join(parts) + "\n\nend S2bStatements\n"


def compile_copy(work, i, name, text):
    # the index keeps two controls whose names differ only in punctuation apart (compiles run at once)
    d = work / (f"{i:03d}_" + "".join(c if c.isalnum() else "_" for c in name))
    d.mkdir(parents=True, exist_ok=True)
    f = d / "S2bStatements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    # (2026-12-03) compiles at once, as test_adr39_statements.py: sequential, the 102 controls took
    # 896 s in a gate and timed out (900 s) in the next two
    # (2026-12-08, the lead) each perturbation compiles the header and only the section(s) it changes
    # (the whole file took 11.5 s, the header and one section 2.3 s): 152 whole-file compiles took
    # 1,053-1,213 s at two jobs. A per-section positive control (the same header and sections,
    # unperturbed) shows each such unit compiles on its own, so a perturbation's failure is its own;
    # the whole file still compiles once unchanged. `--whole-file` is the previous mode.
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=2, help="compiles at once (default 2)")
    ap.add_argument("--whole-file", action="store_true",
                    help="compile every control as a whole copy of the file (the mode before 2026-12-08)")
    ap.add_argument("--src", type=Path, default=SRC, help="the statements file (default: %(default)s)")
    ap.add_argument("--keep", action="store_true", help="keep the copies and their outputs")
    args = ap.parse_args()
    jobs = args.jobs
    if jobs < 1:
        ap.error("--jobs must be at least 1")
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_s2b_statements-", dir=SCRATCH))
    src = args.src.read_text(encoding="utf-8")
    header, secs = split_sections(src)
    # every control as (kind, name, text, why); a pattern that does not occur once is a failure
    # found before any compile
    fails, todo, units = [], [], {}
    for name, old, new in HONEST:
        if old is not None and src.count(old) != 1:
            fails.append((len(todo), f"{name}: pattern occurs {src.count(old)} times"))
            continue
        todo.append(("honest", name, src if old is None else src.replace(old, new), None))
    whole = 0
    for name, old, new, why in PERTURB:
        olds, news = (old, new) if isinstance(old, list) else ([old], [new])
        bad = [o for o in olds if src.count(o) != 1]
        if bad:
            fails.append((len(todo), f"{name}: a pattern does not occur exactly once (the file changed?): "
                                      f"{bad[0][:60]!r}"))
            continue
        ks = None if args.whole_file else unit_for(src, secs, olds)
        if ks is None:
            whole += 1
            text = src
            for o, n in zip(olds, news):
                text = text.replace(o, n)
        else:
            text = section_text(header, src, secs, ks, olds, news)
            units.setdefault(tuple(ks), name)
        todo.append(("perturb", name, text, why))
    # the per-section positive controls: each unit a perturbation compiles, unperturbed
    for ks, first in units.items():
        todo.append(("honest", "unit " + "+".join(secs[k][0] for k in ks) + f" (for {first!r})",
                     section_text(header, src, secs, list(ks)), None))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda ic: compile_copy(work, ic[0], ic[1][1], ic[1][2]), enumerate(todo)))
    for i, ((kind, name, _, why), (rc, out)) in enumerate(zip(todo, results)):
        if args.keep:
            (work / f"{i:03d}.out").write_text(f"{kind}\t{name}\nrc={rc}\n{out}", encoding="utf-8")
        if kind == "honest" and (rc != 0 or "error" in out):
            fails.append((i, f"{name}: expected to compile, got rc={rc}: {out[:300]}"))
        elif kind == "perturb" and rc == 0 and "error" not in out:
            fails.append((i, f"{name}: perturbed copy compiled ({why})"))
    fails = [f for _, f in sorted(fails, key=lambda x: x[0])]
    mode = ("whole file" if args.whole_file else
            f"{len(PERTURB) - whole} perturbations per section, {whole} whole file; "
            f"{len(units)} section positive controls")
    if fails:
        print("S2bStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    if args.keep:
        print(f"copies kept in {work}")
    else:
        shutil.rmtree(work, ignore_errors=True)
    print(f"S2bStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; {mode}; {len(todo)} compiles, {jobs} at a time)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
