"""Negative control for Test/S2bStatements.lean (run: python3 scripts/test_s2b_statements.py).

`Test/S2bStatements.lean` pins Parts A and B of ADR 0051 v3.4 (signed off 2026-12-01): the theorems (the signed
draft's text) by `type_of%` `rfl` and `#same_binders`, the definitions by `rfl` (`pin_def` for `runXE`), and
the inductives and structures by `#same_inductive`. This script shows the check has teeth (CLAUDE.md rules 9,
9b): each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change)
must pass. On the pattern of `scripts/test_adr58bb1_statements.py`. Copies are compiled from the repo root in a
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
     '    (T : TowerK (FQ m) n) (hT : towerFreeOfVar rep v T = true) :',
     '    (T : TowerK (FQ m) n) :',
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
]
# must still pass
HONEST = [("unchanged", None, None),
          ("whitespace only", "theorem rischK₀E_total (P", "theorem  rischK₀E_total (P")]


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
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=2, help="compiles at once (default 2)")
    jobs = ap.parse_args().jobs
    if jobs < 1:
        ap.error("--jobs must be at least 1")
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_s2b_statements-", dir=SCRATCH))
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
        olds, news = (old, new) if isinstance(old, list) else ([old], [new])
        bad = [o for o in olds if src.count(o) != 1]
        if bad:
            fails.append((len(todo), f"{name}: a pattern does not occur exactly once (the file changed?): "
                                      f"{bad[0][:60]!r}"))
            continue
        text = src
        for o, n in zip(olds, news):
            text = text.replace(o, n)
        todo.append(("perturb", name, text, why))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(lambda ic: compile_copy(work, ic[0], ic[1][1], ic[1][2]), enumerate(todo)))
    for i, ((kind, name, _, why), (rc, out)) in enumerate(zip(todo, results)):
        if kind == "honest" and (rc != 0 or "error" in out):
            fails.append((i, f"{name}: expected to compile, got rc={rc}: {out[:300]}"))
        elif kind == "perturb" and rc == 0 and "error" not in out:
            fails.append((i, f"{name}: perturbed copy compiled ({why})"))
    fails = [f for _, f in sorted(fails, key=lambda x: x[0])]
    if fails:
        print("S2bStatements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"S2bStatements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls; {len(todo)} compiles, {jobs} at a time)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
