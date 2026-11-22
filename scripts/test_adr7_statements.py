"""Negative control for Test/Adr7Statements.lean (run: python3 scripts/test_adr7_statements.py).

`Test/Adr7Statements.lean` copies ADR 0007's signed-off statements (stage P1: S1–S7's ported part
and R2; stages P2, P3: H-B1–H-B13 and the helpers, on the library's `risch` since the switch;
stage P4: R1a–R1g and R1, Appendix G; option 2: O2-S1, O2-S2, O2-K, O2-C, O2-1–O2-5; Conjecture K1: K1-D1, K1-D2, the sanity tests,
K1-L1–L7, K1-S1–S6, K1-S, K3-LD; K1-B, K1-H and K1-B2's stages; CC_9_3_1: CC-1, CC-B, CC) verbatim and proves each by the repository lemma of the
same name, plus a `type_of% … = type_of% … := rfl` comparison and `#same_binders` (binder count,
kinds and names).
This script shows the check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must
**fail** to compile, **at its intended lines** (EXPECT), and the honest copies must pass.

Where a copy fails: each error line of the compiled copy is classified as
  - `rfl`: the `example : type_of% @X = … := rfl` line of declaration X;
  - `binders`: the `#same_binders X …` line of X;
  - `decl`: inside declaration X itself (its statement or its proof);
and the set of (kind, X) must equal EXPECT[name] paired with the perturbed declaration (the last
`theorem`/`def` at or before the perturbation's end). An error anywhere else (another
declaration, a cascade) or a missing one fails the control. Each description's claims are checked
against EXPECT: "only rfl catches it" means exactly {rfl}; "rfl catches it, and #same_binders too"
exactly {rfl, binders}; "only #same_binders catches it" exactly {binders}; "the proof still
compiles" excludes `decl`. The location check has its own controls on synthetic output
(`location_selftest`). Among the honest copies is the binder-kind
change with every `#same_binders` line removed: it passes, which shows `rfl` alone is blind to
binder kinds (ADR 0007 re-review L-2), and the same change with the lines kept fails.

Copies are compiled from the repo root in a fresh per-run directory
~/scratch/test_adr7_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
"""

import os
import re
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr7Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
KIND_A = "theorem b1Target_none {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)"
KIND_B = "theorem b1Target_none {j : ℕ} {T : Tower j} (hreg : IsRegularTower T)"
PERTURB = [
    ("S3 extra hypothesis",
     "    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    match b1Core",
     "    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) (hX : (1 : ℕ) = 1) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    match b1Core",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too (the binder telescope changes)"),
    ("S4 weakened to OracleCorrect",
     "theorem b1Fam_correct : OracleCorrectAll b1Fam :=\n  (_root_.Risch.B1.b1Fam_correct )",
     "theorem b1Fam_correct : OracleCorrect b1Fam :=\n  (_root_.Risch.B1.b1Fam_correct.toOracleCorrect)",
     "weaker statement; the proof still compiles; only rfl catches it (#same_binders passes)"),
    ("S1 η and α swapped",
     "(hreg : IsRegularTower T) (η α : Lvl j) (cη : TowerIntegralCert T η)\n    (hη : integrateWith",
     "(hreg : IsRegularTower T) (α η : Lvl j) (cη : TowerIntegralCert T η)\n    (hη : integrateWith",
     "binders swapped"),
    ("R2 without hηr (draft v1's text, review H-1)",
     "    (η α : Lvl j) (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)\n    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)\n    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)\n    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)\n    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    ¬ IsExpLogDerivElt η α :=\n  (_root_.Risch.B1.noRoot_no hR T hreg η α hηr",
     "    (η α : Lvl j)\n    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)\n    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)\n    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)\n    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    ¬ IsExpLogDerivElt η α :=\n  (_root_.Risch.B1.noRoot_no hR T hreg η α sorry",
     "the refuted v1 text; a different statement"),
    ("S7 second conjunct dropped",
     "    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) ∧\n    (expFam T η α ≠ .undecided ∨ b1Fam T η α ≠ .undecided → combFam T η α ≠ .undecided) :=\n  (_root_.Risch.B1.combFam_decides T η α)",
     "    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) :=\n  (_root_.Risch.B1.combFam_decides T η α).1",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too (the binder telescope changes)"),
    ("S6 for b1Fam in place of combFam",
     "theorem combFam_correct : OracleCorrectAll combFam :=",
     "theorem combFam_correct : OracleCorrectAll b1Fam :=",
     "a different statement"),
    ("binder kind: b1Target_none's T implicit", KIND_A, KIND_B,
     "only #same_binders catches it (rfl ignores binder kinds)"),
    # stages P2, P3 (the headlines; since the switch the copies name the library's `risch`)
    ("forgery: H-B1 restated for the pre-switch algorithm rischV, proved by rischV_sound",
     "theorem risch_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :\n    (risch T f).Holds ρ :=\n  (_root_.Risch.risch_sound T f ρ)",
     "theorem risch_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :\n    (rischV T f).Holds ρ :=\n  (_root_.Risch.rischV_sound T f ρ)",
     "a true theorem about another algorithm; the proof still compiles; only rfl catches it (#same_binders passes)"),
    ("H-B1 extra hypothesis",
     "theorem risch_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :\n    (risch T f).Holds ρ :=",
     "theorem risch_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) (hX : (1 : ℕ) = 1) :\n    (risch T f).Holds ρ :=",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too (the binder telescope changes)"),
    ("H-B9 as v1 (the b1At conjunct only)",
     "        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided ∧\n      b1At q.j (T.prefix q.j (by have := q.hj; omega))\n        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided :=\n  (_root_.Risch.Exp.risch_cited_undecided T f qs hne h)",
     "        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided :=\n  fun q hq => (_root_.Risch.Exp.risch_cited_undecided T f qs hne h q hq).1",
     "weaker statement; the proof still compiles; only rfl catches it (#same_binders passes)"),
    ("binder kind: the bridge's T explicit",
     "theorem risch_unknown_runUW {n : ℕ} {T : Tower n} {f",
     "theorem risch_unknown_runUW {n : ℕ} (T : Tower n) {f",
     "only #same_binders catches it"),
    # stage P4 (R1a-R1g, R1; ADR 0007 Appendix G)
    ("R1b without monicity",
     "theorem monicRoot_complete [CharZero K] (N : ℕ) (hN : 0 < N) (r : Poly K) (hr : r.monic = true) :\n    monicRoot N (r ^ N) = some r :=\n  (_root_.Risch.B1.monicRoot_complete N hN r hr)",
     "theorem monicRoot_complete [CharZero K] (N : ℕ) (hN : 0 < N) (r : Poly K) :\n    monicRoot N (r ^ N) = some r :=\n  (_root_.Risch.B1.monicRoot_complete N hN r sorry)",
     "a stronger (false) statement: non-monic powers are refused"),
    ("R1b without CharZero",
     "theorem monicRoot_complete [CharZero K] (N : ℕ)",
     "theorem monicRoot_complete (N : ℕ)",
     "a stronger (false) statement: fails over F_2"),
    ("R1d numerator unscaled",
     "    (Frac.cst c * u).1.num = C c * u.1.num ∧ (Frac.cst c * u).1.den = u.1.den :=",
     "    (Frac.cst c * u).1.num = u.1.num ∧ (Frac.cst c * u).1.den = u.1.den :=",
     "a different (false) statement"),
    ("R1e conclusion without A c",
     "    ∃ z, rootFrac N base u = some z ∧ ∃ c, A c ∧ c ≠ 0 ∧ z ^ N = Frac.cst c * u :=\n  (_root_.Risch.B1.rootFrac_complete",
     "    ∃ z, rootFrac N base u = some z ∧ ∃ c, c ≠ 0 ∧ z ^ N = Frac.cst c * u :=\n  (by obtain ⟨z, hz, c, -, hc, h⟩ := _root_.Risch.B1.rootFrac_complete N hN base A hbase u hu h; exact ⟨z, hz, c, hc, h⟩)\n  -- (_root_.Risch.B1.rootFrac_complete",
     "weaker statement; the proof still compiles; only rfl catches it (#same_binders passes)"),
    ("R1 replaced by a weaker level-0 statement",
     "theorem nthRootC_complete : NthRootComplete :=\n  (_root_.Risch.B1.nthRootC_complete )",
     "theorem nthRootC_complete : ∀ (N : ℕ) (u : Lvl 0), 0 < N → u ≠ 0 →\n    (∃ (z : Lvl 0) (c : ℚ), c ≠ 0 ∧ z ^ N = (c : Lvl 0) * u) →\n    ∃ z, nthRootC 0 N u = some z ∧ ∃ c : ℚ, c ≠ 0 ∧ z ^ N = (c : Lvl 0) * u :=\n  (_root_.Risch.B1.nthRootC_complete 0)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too (the binder telescope changes)"),
    ("binder kind: R1c's z implicit",
     "theorem Frac.pow_num_den (z : Frac K) (N : ℕ) :\n    (z ^ N).1.num = z.1.num ^ N ∧ (z ^ N).1.den = z.1.den ^ N :=\n  (_root_.Risch.B1.Frac.pow_num_den z N)",
     "theorem Frac.pow_num_den {z : Frac K} (N : ℕ) :\n    (z ^ N).1.num = z.1.num ^ N ∧ (z ^ N).1.den = z.1.den ^ N :=\n  (_root_.Risch.B1.Frac.pow_num_den z N)",
     "only #same_binders catches it (rfl ignores binder kinds)"),
    # option 2 (the complete rational-root finder, signed off 2026-11-08)
    ("O2-2 with the draft's p ∣ m (false: G = 2z, y = 0, p = 3, m = 6)",
     "    (hm : ∃ k, 0 < k ∧ m = (p : ℤ) ^ k)\n    (hy : evalZ G y = 0) (hry : r ≡ y [ZMOD m]) (hG' : ¬ (p : ℤ) ∣ evalZ (derivZ G) r) :\n    (r - evalModZ G r (m * m) * invModZ (evalModZ (derivZ G) r (m * m)) (m * m)) % (m * m)\n      ≡ y [ZMOD m * m] :=\n  (_root_.Risch.Poly.O2.newton_step hp hm hy hry hG')",
     "    (hpm : (p : ℤ) ∣ m)\n    (hy : evalZ G y = 0) (hry : r ≡ y [ZMOD m]) (hG' : ¬ (p : ℤ) ∣ evalZ (derivZ G) r) :\n    (r - evalModZ G r (m * m) * invModZ (evalModZ (derivZ G) r (m * m)) (m * m)) % (m * m)\n      ≡ y [ZMOD m * m] :=\n  (_root_.Risch.Poly.O2.newton_step hp sorry hy hry hG')",
     "a stronger (false) statement; rfl catches it, and #same_binders too"),
    ("O2-C without R ≠ 0",
     "theorem mem_fastRationalRoots_of_eval_eq_zero {R : Poly ℚ} (hR : toPoly R ≠ 0) {r : ℚ}\n    (hr : (toPoly R).eval r = 0) : r ∈ fastRationalRoots R :=\n  (_root_.Risch.Poly.mem_fastRationalRoots_of_eval_eq_zero hR hr)",
     "theorem mem_fastRationalRoots_of_eval_eq_zero {R : Poly ℚ} {r : ℚ}\n    (hr : (toPoly R).eval r = 0) : r ∈ fastRationalRoots R :=\n  (_root_.Risch.Poly.mem_fastRationalRoots_of_eval_eq_zero sorry hr)",
     "a stronger (false) statement (R = 0); rfl catches it, and #same_binders too"),
    ("forgery: O2-C concluding about rationalRoots (the old complete search) instead",
     "    (hr : (toPoly R).eval r = 0) : r ∈ fastRationalRoots R :=\n  (_root_.Risch.Poly.mem_fastRationalRoots_of_eval_eq_zero hR hr)",
     "    (hr : (toPoly R).eval r = 0) : r ∈ rationalRoots R :=\n  sorry",
     "a different statement; only rfl catches it"),
    ("O2-1 with the draft's unused hp restored",
     "theorem bezoutZ_spec {G u v : List ℤ} {D : ℕ} (h : bezoutZ G = some (u, v, D)) {p : ℕ}\n    (hpD : ¬ p ∣ D) (y : ℤ) :",
     "theorem bezoutZ_spec {G u v : List ℤ} {D : ℕ} (h : bezoutZ G = some (u, v, D)) {p : ℕ}\n    (hp : p.Prime) (hpD : ¬ p ∣ D) (y : ℤ) :",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("binder kind: O2-5's B explicit",
     "theorem symRes_eq {y r m B : ℤ} (hm : 2 * B < m)",
     "theorem symRes_eq {y r m : ℤ} (B : ℤ) (hm : 2 * B < m)",
     "only #same_binders catches it (rfl ignores binder kinds)"),
    # Conjecture K1 (section K1): D1, D2, the sanity tests, L1-L7, S1-S6, S; K3-LD
    ("K1-L1 without hf (false: Test/Kernel/QLogSemantic.lean, l1_needs_hf)",
     "    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)\n    (qs : List (PLDQ (T'.snoc (.exp b0))))\n    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :\n    ∀ q ∈ qs, q.j = n → q.site = .specialDenom → q.QLog :=\n  (_root_.Risch.QLog.rdeExp_qlog_specialDenom T' b0 hreg orc rdeBelow derivBelow f g hf qs h)",
     "    (qs : List (PLDQ (T'.snoc (.exp b0))))\n    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :\n    ∀ q ∈ qs, q.j = n → q.site = .specialDenom → q.QLog :=\n  (_root_.Risch.QLog.rdeExp_qlog_specialDenom T' b0 hreg orc rdeBelow derivBelow f g sorry qs h)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too (the binder telescope changes)"),
    ("forgery: K1-S1 concluding about degreeBound, proved by runUW_qlog_degreeBound",
     "theorem runUW_qlog_specialDenom : ∀ q ∈ qs, q.site = .specialDenom → q.QLog :=\n  (_root_.Risch.QLog.runUW_qlog_specialDenom orc T hreg f qs h)",
     "theorem runUW_qlog_specialDenom : ∀ q ∈ qs, q.site = .degreeBound → q.QLog :=\n  (_root_.Risch.QLog.runUW_qlog_degreeBound orc T hreg f qs h)",
     "a true theorem about another site; the proof still compiles; only rfl catches it (#same_binders passes)"),
    ("K3-LD without hreg",
     "    (hreg : IsRegularTower (T.snoc (.log u0 hu0))) (β : Lvl n)\n    (h : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc (.log u0 hu0)).D⟩\n      IsQLogForm (Lvl.up β)) :\n    letI : Differential (Lvl n) := ⟨T.D⟩\n    IsQLogForm β :=\n  (_root_.Risch.QLog.qlog_log_descent T u0 hu0 hreg β h)",
     "    (β : Lvl n)\n    (h : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc (.log u0 hu0)).D⟩\n      IsQLogForm (Lvl.up β)) :\n    letI : Differential (Lvl n) := ⟨T.D⟩\n    IsQLogForm β :=\n  (_root_.Risch.QLog.qlog_log_descent T u0 hu0 sorry β h)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("forgery: K3-LD about −β, proved by qlog_log_descent's negation",
     "    IsQLogForm β :=\n  (_root_.Risch.QLog.qlog_log_descent T u0 hu0 hreg β h)",
     "    IsQLogForm (-β) := by\n  letI : Differential (Lvl n) := ⟨T.D⟩\n  exact (_root_.Risch.QLog.qlog_log_descent T u0 hu0 hreg β h).neg",
     "a true theorem about another value; the proof still compiles (no sorry); only rfl catches it (#same_binders passes)"),
    ("K1-H restricted to regular towers",
     "theorem risch_ne_unknown {n : ℕ} (T : Tower n) (f : Lvl n) (r : UnknownReason T) :\n    risch T f ≠ .unknown r :=\n  (_root_.Risch.QLog.risch_ne_unknown T f r)",
     "theorem risch_ne_unknown {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (r : UnknownReason T) :\n    risch T f ≠ .unknown r :=\n  (_root_.Risch.QLog.risch_ne_unknown T f r)",
     "weaker statement (an extra hypothesis); the proof still compiles; rfl catches it, and #same_binders too"),
    ("K1-B2 without hdec",
     "    (hdec : ∀ i < j, ∀ (T' : Tower i), IsRegularTower T' → ∀ (b α' : Lvl i),\n      (letI : Differential (Lvl i) := ⟨T'.D⟩; IsQLogForm α') → orc T' (T'.D b) α' ≠ .undecided)\n    (α : Lvl j) (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :\n    ∃ c, integrateWith orc T α = .int c ∧ c.roots = [] :=\n  (_root_.Risch.QLog.integrateWith_qlog orc hc T hreg hdec α hα)",
     "    (α : Lvl j) (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :\n    ∃ c, integrateWith orc T α = .int c ∧ c.roots = [] :=\n  (_root_.Risch.QLog.integrateWith_qlog orc hc T hreg sorry α hα)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("B2-D without hη",
     "    (η₀ : K) (hη : IsQLogForm η₀) (s : Finset ℤ) (a : ℤ → K)",
     "    (η₀ : K) (s : Finset ℤ) (a : ℤ → K)",
     "a stronger (false) statement: B2Controls' laurent_coeff0_needs_hη"),
    ("K1-B1 with the dropped hreg restored",
     "theorem b1Core_ne_undecided {j : ℕ} (T : Tower j) (η α : Lvl j)",
     "theorem b1Core_ne_undecided {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("B2-R3 (log) with the dropped hnc restored",
     "theorem logStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K) (f : Frac K)",
     "theorem logStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K)\n    (hnc : ModelNoNewConstants (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.C η₀)))\n    (f : Frac K)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("B2-D with the dropped hs restored",
     "    (η₀ : K) (hη : IsQLogForm η₀) (s : Finset ℤ) (a : ℤ → K)\n",
     "    (η₀ : K) (hη : IsQLogForm η₀) (s : Finset ℤ) (a : ℤ → K) (hs : (0 : ℤ) ∉ s)\n",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("B2-C's IPP step with the dropped instances restored",
     "omit [ToRat K] [FastResultant K] in\ntheorem qlog_ippNextX",
     "theorem qlog_ippNextX",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("forgery: B2-C's IPP step about p itself",
     "    IsQLogForm (Frac.mk (RatFn.ofPoly (ippNextX η₀ p b c))) :=\n  (_root_.Risch.QLog.qlog_ippNextX η₀ p b c hp)",
     "    IsQLogForm (Frac.mk (RatFn.ofPoly p)) :=\n  hp",
     "a true theorem about another value; the proof compiles (no sorry); only rfl catches it (#same_binders passes)"),
    ("binder kind: K1-B3's b implicit",
     "theorem b1At_qlog {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (b α : Lvl j)",
     "theorem b1At_qlog {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) {b : Lvl j} (α : Lvl j)",
     "only #same_binders catches it (rfl ignores binder kinds)"),
    ("K1 helper without hreg",
     "theorem isRegularTower_prefix {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (j : ℕ)\n    (hj : j ≤ n) : IsRegularTower (T.prefix j hj) :=\n  (_root_.Risch.QLog.isRegularTower_prefix T hreg j hj)",
     "theorem isRegularTower_prefix {n : ℕ} (T : Tower n) (j : ℕ)\n    (hj : j ≤ n) : IsRegularTower (T.prefix j hj) :=\n  (_root_.Risch.QLog.isRegularTower_prefix T sorry j hj)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("forgery: K1 helper concluding about T itself",
     "    (hj : j ≤ n) : IsRegularTower (T.prefix j hj) :=\n  (_root_.Risch.QLog.isRegularTower_prefix T hreg j hj)",
     "    (hj : j ≤ n) : IsRegularTower T :=\n  hreg",
     "a true theorem about another tower; the proof compiles (no sorry); only rfl catches it (#same_binders passes)"),
    ("K1-S4 without hreg",
     "theorem runUW_qlog_pSpecialDenom : ∀ q ∈ qs, q.site = .pSpecialDenom → q.QLog :=\n  (_root_.Risch.QLog.runUW_qlog_pSpecialDenom orc T hreg f qs h)",
     "omit hreg in\ntheorem runUW_qlog_pSpecialDenom : ∀ q ∈ qs, q.site = .pSpecialDenom → q.QLog :=\n  (_root_.Risch.QLog.runUW_qlog_pSpecialDenom orc T sorry f qs h)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("forgery: K1-S5 concluding about logDeriv, proved by runUW_qlog_logDeriv",
     "theorem runUW_qlog_pDegreeBound : ∀ q ∈ qs, q.site = .pDegreeBound → q.QLog :=\n  (_root_.Risch.QLog.runUW_qlog_pDegreeBound orc T hreg f qs h)",
     "theorem runUW_qlog_pDegreeBound : ∀ q ∈ qs, q.site = .logDeriv → q.QLog :=\n  (_root_.Risch.QLog.runUW_qlog_logDeriv orc T hreg f qs h)",
     "a true theorem about another site; the proof still compiles; only rfl catches it (#same_binders passes)"),
    ("K1-L3 for questions at every level (q.j = n dropped)",
     "    ∀ q ∈ qs, q.j = n → q.site = .cancel → q.QLog :=\n  (_root_.Risch.QLog.rdeExp_qlog_cancel T' b0 hreg orc rdeBelow derivBelow f g hf qs h)",
     "    ∀ q ∈ qs, q.site = .cancel → q.QLog :=\n  fun q hq => (_root_.Risch.QLog.rdeExp_qlog_cancel T' b0 hreg orc rdeBelow derivBelow f g hf qs h) q hq sorry",
     "a stronger statement; the proof still compiles; rfl catches it, and #same_binders too (the conclusion's telescope changes)"),
    ("K1-D1 with integer coefficients",
     "    ∃ (c : k) (hs : List (ℚ × k)), (∀ p ∈ hs, p.2 ≠ 0) ∧\n      α = c′ + (hs.map fun p => (p.1 : k) * (p.2′ / p.2)).sum := Iff.rfl",
     "    ∃ (c : k) (hs : List (ℤ × k)), (∀ p ∈ hs, p.2 ≠ 0) ∧\n      α = c′ + (hs.map fun p => (p.1 : k) * (p.2′ / p.2)).sum := Iff.rfl",
     "a different definition; Iff.rfl fails (an `example`, so the error is attributed to the theorem before it)"),
    ('CC-1 (log) with the dropped hγc restored',
     'theorem cc_step_log {a : K} (hnc : ModelNoNewConstants (C a)) {s : ℕ} (γ : Fin s → K)\n    (hγ : LinearIndependent ℚ γ)',
     'theorem cc_step_log {a : K} (hnc : ModelNoNewConstants (C a)) {s : ℕ} (γ : Fin s → K)\n    (hγc : ∀ k, (γ k)′ = 0) (hγ : LinearIndependent ℚ γ)',
     'weaker statement; the proof still compiles; rfl catches it, and #same_binders too'),
    ('CC without htr',
     '    (htr : ∀ i, Transcendental (below (C := C) x θ i) (θ i))\n    (hgen : IntermediateField.adjoin C (insert x (Set.range θ)) = ⊤)\n    {s : ℕ} (γ : Fin s → C) (hγ : LinearIndependent ℚ γ) (U : Fin s → L) (hU : ∀ k, U k ≠ 0)\n    (v : L) (hv : v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k)) :\n    ∃ (r : Fin s → Fin n → ℚ) (c : C),\n      (∀ k, Differential.logDeriv (U k) =\n        ∑ i, ((r k i : ℚ) : L) * (if exp i then (a i)′ else Differential.logDeriv (a i))) ∧\n      v = ∑ k, algebraMap C L (γ k) *\n          ∑ i, ((r k i : ℚ) : L) * (if exp i then a i else θ i) + algebraMap C L c :=\n  (_root_.Risch.CC.cc_tower hconst hC x hx hxtr θ a exp ha hstep htr hgen γ hγ U hU v hv)',
     '    (hgen : IntermediateField.adjoin C (insert x (Set.range θ)) = ⊤)\n    {s : ℕ} (γ : Fin s → C) (hγ : LinearIndependent ℚ γ) (U : Fin s → L) (hU : ∀ k, U k ≠ 0)\n    (v : L) (hv : v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k)) :\n    ∃ (r : Fin s → Fin n → ℚ) (c : C),\n      (∀ k, Differential.logDeriv (U k) =\n        ∑ i, ((r k i : ℚ) : L) * (if exp i then (a i)′ else Differential.logDeriv (a i))) ∧\n      v = ∑ k, algebraMap C L (γ k) *\n          ∑ i, ((r k i : ℚ) : L) * (if exp i then a i else θ i) + algebraMap C L c :=\n  (_root_.Risch.CC.cc_tower hconst hC x hx hxtr θ a exp ha hstep sorry hgen γ hγ U hU v hv)',
     'weaker statement; the proof still compiles; rfl catches it, and #same_binders too'),
    ('forgery: CC concluding only about v, proved from cc_tower',
     '    (htr : ∀ i, Transcendental (below (C := C) x θ i) (θ i))\n    (hgen : IntermediateField.adjoin C (insert x (Set.range θ)) = ⊤)\n    {s : ℕ} (γ : Fin s → C) (hγ : LinearIndependent ℚ γ) (U : Fin s → L) (hU : ∀ k, U k ≠ 0)\n    (v : L) (hv : v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k)) :\n    ∃ (r : Fin s → Fin n → ℚ) (c : C),\n      (∀ k, Differential.logDeriv (U k) =\n        ∑ i, ((r k i : ℚ) : L) * (if exp i then (a i)′ else Differential.logDeriv (a i))) ∧\n      v = ∑ k, algebraMap C L (γ k) *\n          ∑ i, ((r k i : ℚ) : L) * (if exp i then a i else θ i) + algebraMap C L c :=\n  (_root_.Risch.CC.cc_tower hconst hC x hx hxtr θ a exp ha hstep htr hgen γ hγ U hU v hv)',
     '    (htr : ∀ i, Transcendental (below (C := C) x θ i) (θ i))\n    (hgen : IntermediateField.adjoin C (insert x (Set.range θ)) = ⊤)\n    {s : ℕ} (γ : Fin s → C) (hγ : LinearIndependent ℚ γ) (U : Fin s → L) (hU : ∀ k, U k ≠ 0)\n    (v : L) (hv : v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k)) :\n    ∃ (r : Fin s → Fin n → ℚ) (c : C),\n      v = ∑ k, algebraMap C L (γ k) *\n          ∑ i, ((r k i : ℚ) : L) * (if exp i then a i else θ i) + algebraMap C L c :=\n  let ⟨r, c, _, h⟩ := _root_.Risch.CC.cc_tower hconst hC x hx hxtr θ a exp ha hstep htr hgen γ hγ U hU v hv\n  ⟨r, c, h⟩',
     'a weaker true theorem; the proof compiles (no sorry); only rfl catches it (#same_binders passes)'),
    ("binder kind: CC-B's γ implicit",
     'theorem cc_base {F : Type*} [Field F] [CharZero F] {s : ℕ} (γ : Fin s → F)',
     'theorem cc_base {F : Type*} [Field F] [CharZero F] {s : ℕ} {γ : Fin s → F}',
     'only #same_binders catches it (rfl ignores binder kinds)'),
    ("CC's below with ≤",
     "θ '' {j | j < i})) :=\n  rfl",
     "θ '' {j | j ≤ i})) :=\n  rfl",
     'a different definition; rfl fails (an `example`, so the error is attributed to the theorem before it)'),
    ("binder kind: K1 qlog_logDeriv's h implicit",
     "theorem qlog_logDeriv {k : Type*} [Field k] [Differential k] (q : ℚ) (h : k) (hh : h ≠ 0) :",
     "theorem qlog_logDeriv {k : Type*} [Field k] [Differential k] (q : ℚ) {h : k} (hh : h ≠ 0) :",
     "only #same_binders catches it (rfl ignores binder kinds)"),
    ("K1-L4 without hf",
     "    (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)\n    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)\n    (α : Lvl n) (hα : F.alphaSD = some α) :\n    letI : Differential (Lvl n) := ⟨T'.D⟩\n    IsQLogForm α :=\n  (_root_.Risch.QLog.alphaSD_qlog T' b0 hreg f g F hF hf α hα)",
     "    (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)\n    (α : Lvl n) (hα : F.alphaSD = some α) :\n    letI : Differential (Lvl n) := ⟨T'.D⟩\n    IsQLogForm α :=\n  (_root_.Risch.QLog.alphaSD_qlog T' b0 hreg f g F hF sorry α hα)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("binder kind: K1-L5's nS implicit",
     "    (nS : ℤ) (α : Lvl n) (hα : (expBD T' b0 F nS).alphaDB = some α) :",
     "    {nS : ℤ} (α : Lvl n) (hα : (expBD T' b0 F nS).alphaDB = some α) :",
     "only #same_binders catches it (rfl ignores binder kinds)"),
    ("K1-L5 with the unused hsd restored (the statement before the 2026-11-09 amendment)",
     "theorem alphaDB_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) {m : ℕ}\n    (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)\n    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)\n    (nS : ℤ) (α : Lvl n)",
     "theorem alphaDB_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) (orc : ElemOracleFam) {m : ℕ}\n    (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)\n    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)\n    (nS : ℤ) (qs₁ : List (PLDQ (T'.snoc (.exp b0)))) (hsd : sdStage orc T' b0 F = some (nS, qs₁)) (α : Lvl n)",
     "weaker statement (an extra hypothesis); the proof still compiles; rfl catches it, and #same_binders too"),
    ("K1-L7 without hreg (the constants of K(t) not ℚ)",
     "    (hreg : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩\n      ∀ a : Frac K, a′ = 0 → ∃ q : ℚ, a = (q : Frac K))\n    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩; IsQLogForm f)\n    (hb : ppB η₀ f g ≠ 0 ∧ (ppB η₀ f g).natDegree = (ppA f g).natDegree) :\n    IsQLogForm (ppR1 η₀ f g) :=\n  (_root_.Risch.QLog.ppR1_qlog η₀ hη f g hreg hf hb)",
     "    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩; IsQLogForm f)\n    (hb : ppB η₀ f g ≠ 0 ∧ (ppB η₀ f g).natDegree = (ppA f g).natDegree) :\n    IsQLogForm (ppR1 η₀ f g) :=\n  (_root_.Risch.QLog.ppR1_qlog η₀ hη f g sorry hf hb)",
     "weaker statement; the proof still compiles; rfl catches it, and #same_binders too"),
    ("forgery: K1-L7 about −r₁, proved by ppR1_qlog's negation",
     "    IsQLogForm (ppR1 η₀ f g) :=\n  (_root_.Risch.QLog.ppR1_qlog η₀ hη f g hreg hf hb)",
     "    IsQLogForm (-ppR1 η₀ f g) :=\n  (_root_.Risch.QLog.ppR1_qlog η₀ hη f g hreg hf hb).neg",
     "a true theorem about another value; the proof still compiles (no sorry); only rfl catches it (#same_binders passes)"),
]
# where each control must fail (see the docstring): rfl, binders, decl (the declaration itself)
EXPECT = {
    "S3 extra hypothesis": {"rfl", "binders"},
    "S4 weakened to OracleCorrect": {"rfl"},
    "S1 η and α swapped": {"rfl", "binders"},
    "R2 without hηr (draft v1's text, review H-1)": {"rfl", "binders"},
    "S7 second conjunct dropped": {"rfl", "binders"},
    "S6 for b1Fam in place of combFam": {"decl", "rfl"},
    "binder kind: b1Target_none's T implicit": {"binders"},
    "forgery: H-B1 restated for the pre-switch algorithm rischV, proved by rischV_sound": {"rfl"},
    "H-B1 extra hypothesis": {"rfl", "binders"},
    "H-B9 as v1 (the b1At conjunct only)": {"rfl"},
    "binder kind: the bridge's T explicit": {"binders"},
    "R1b without monicity": {"rfl", "binders"},
    "R1b without CharZero": {"decl", "rfl", "binders"},
    "R1d numerator unscaled": {"decl", "rfl"},
    "R1e conclusion without A c": {"rfl"},
    "R1 replaced by a weaker level-0 statement": {"rfl", "binders"},
    "binder kind: R1c's z implicit": {"binders"},
    "O2-2 with the draft's p ∣ m (false: G = 2z, y = 0, p = 3, m = 6)": {"rfl", "binders"},
    "O2-C without R ≠ 0": {"rfl", "binders"},
    "forgery: O2-C concluding about rationalRoots (the old complete search) instead": {"rfl"},
    "O2-1 with the draft's unused hp restored": {"rfl", "binders"},
    "binder kind: O2-5's B explicit": {"binders"},
    "K1-L1 without hf (false: Test/Kernel/QLogSemantic.lean, l1_needs_hf)": {"rfl", "binders"},
    "forgery: K1-S1 concluding about degreeBound, proved by runUW_qlog_degreeBound": {"rfl"},
    "K3-LD without hreg": {"rfl", "binders"},
    "forgery: K3-LD about −β, proved by qlog_log_descent's negation": {"rfl"},
    "K1-H restricted to regular towers": {"rfl", "binders"},
    "K1-B2 without hdec": {"rfl", "binders"},
    "B2-D without hη": {"decl", "rfl", "binders"},
    "K1-B1 with the dropped hreg restored": {"rfl", "binders"},
    "B2-R3 (log) with the dropped hnc restored": {"rfl", "binders"},
    "B2-D with the dropped hs restored": {"rfl", "binders"},
    "B2-C's IPP step with the dropped instances restored": {"rfl", "binders"},
    "forgery: B2-C's IPP step about p itself": {"rfl"},
    "binder kind: K1-B3's b implicit": {"binders"},
    "K1 helper without hreg": {"rfl", "binders"},
    "forgery: K1 helper concluding about T itself": {"rfl"},
    "K1-S4 without hreg": {"rfl", "binders"},
    "forgery: K1-S5 concluding about logDeriv, proved by runUW_qlog_logDeriv": {"rfl"},
    "K1-L3 for questions at every level (q.j = n dropped)": {"rfl", "binders"},
    "K1-D1 with integer coefficients": {"decl"},
    "CC-1 (log) with the dropped hγc restored": {"rfl", "binders"},
    "CC without htr": {"rfl", "binders"},
    "forgery: CC concluding only about v, proved from cc_tower": {"rfl"},
    "binder kind: CC-B's γ implicit": {"binders"},
    "CC's below with ≤": {"decl"},
    "binder kind: K1 qlog_logDeriv's h implicit": {"binders"},
    "K1-L4 without hf": {"rfl", "binders"},
    "binder kind: K1-L5's nS implicit": {"binders"},
    "K1-L5 with the unused hsd restored (the statement before the 2026-11-09 amendment)": {"rfl", "binders"},
    "K1-L7 without hreg (the constants of K(t) not ℚ)": {"rfl", "binders"},
    "forgery: K1-L7 about −r₁, proved by ppR1_qlog's negation": {"rfl"},
}

# must still pass
HONEST = [
    ("unchanged", None, None),
    ("whitespace only", "theorem notElem_exit (orc", "theorem  notElem_exit  (orc"),
    ("binder kind change with every #same_binders removed (rfl alone is blind)", "BINDER_BLIND", None),
]


DECL = re.compile(r"(?:theorem|def|lemma) (\S+)")


def perturbed_decl(text, new):
    """The declaration a perturbation lands in: the last theorem/def at or before its end."""
    end = text[:text.index(new)].count("\n") + new.count("\n")
    lines = text.split("\n")
    for k in range(end, -1, -1):
        m = DECL.match(lines[k])
        if m:
            return m.group(1)
    return None


def error_sites(text, path, out):
    """The set of (kind, declaration) of the copy's error lines (see the docstring)."""
    lines = text.split("\n")
    sites = set()
    for m in re.finditer(rf"{re.escape(str(path))}:(\d+):\d+: error", out):
        n = int(m.group(1))
        line = lines[n - 1] if 0 < n <= len(lines) else ""
        if line.startswith("example : type_of% @"):
            # the name, without universe arguments (`@risch_sound.{u}`)
            sites.add(("rfl", re.sub(r"\.\{[^}]*\}", "", line.split("@", 1)[1], count=1).split()[0]))
        elif line.startswith("#same_binders "):
            sites.add(("binders", line.split()[1]))
        else:
            decl = next((DECL.match(lines[k]).group(1) for k in range(n - 1, -1, -1)
                         if DECL.match(lines[k])), f"line {n}")
            sites.add(("decl", decl))
    return sites


def wording_problems(why, kinds):
    """The description's claims (see the docstring) that EXPECT contradicts."""
    probs = []
    claims = [("only rfl catches it", {"rfl"}), ("rfl catches it, and #same_binders too",
              {"rfl", "binders"}), ("only #same_binders catches it", {"binders"})]
    for phrase, want in claims:
        if phrase in why and kinds != want:
            probs.append(f"says '{phrase}' but EXPECT is {sorted(kinds)}")
    if "the proof still compiles" in why and "decl" in kinds:
        probs.append("says 'the proof still compiles' but EXPECT has decl")
    return probs


def location_selftest():
    """Controls for the location check itself, on synthetic copies and compiler output."""
    text = ("theorem foo (x : Nat) : x = x :=\n  rfl\n"
            "example : type_of% @foo = type_of% @_root_.foo := rfl\n#same_binders foo _root_.foo\n"
            "theorem bar : True :=\n  trivial\n"
            "example : type_of% @bar = type_of% @_root_.bar := rfl\n#same_binders bar _root_.bar\n")
    f = "/w/c.lean"
    err = lambda n: f"{f}:{n}:0: error: x\n"  # noqa: E731
    probs = []
    if error_sites(text, f, err(3) + err(4)) != {("rfl", "foo"), ("binders", "foo")}:
        probs.append("rfl and #same_binders lines not classified")
    uni = "theorem baz : True :=\n  trivial\nexample : type_of% @baz.{u} = type_of% @_root_.baz.{u} := rfl\n"
    if error_sites(uni, f, err(3)) != {("rfl", "baz")}:
        probs.append("an rfl line with universe arguments not attributed to its declaration")
    uni2 = ("theorem qux : True :=\n  trivial\n"
            "example : type_of% @qux.{u, v} = type_of% @_root_.qux.{u, v} := rfl\n")
    if error_sites(uni2, f, err(3)) != {("rfl", "qux")}:
        probs.append("an rfl line with spaced universe arguments not attributed to its declaration")
    if error_sites(text, f, err(2)) != {("decl", "foo")}:
        probs.append("an error in a proof not attributed to its declaration")
    if error_sites(text, f, err(3) + err(7)) != {("rfl", "foo"), ("rfl", "bar")}:
        probs.append("a cascade into another declaration not seen as such")
    if error_sites(text, f, f"{f}:3:0: warning: x\n"):
        probs.append("a warning counted as an error")
    if error_sites(text, "/w/other.lean", err(3)):
        probs.append("errors of another file counted")
    if perturbed_decl(text, "  trivial") != "bar" or perturbed_decl(text, "(x : Nat)") != "foo":
        probs.append("perturbed_decl wrong")
    if not wording_problems("…; only rfl catches it (#same_binders passes)", {"rfl", "binders"}):
        probs.append("'only rfl' accepted with binders expected")
    if not wording_problems("the proof still compiles; …", {"decl", "rfl"}):
        probs.append("'the proof still compiles' accepted with decl expected")
    if wording_problems("…; rfl catches it, and #same_binders too (…)", {"rfl", "binders"}):
        probs.append("a correct description rejected")
    return probs


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr7Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr, f


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr7_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = [f"location check self-test: {p}" for p in location_selftest()]
    names = [n for n, _, _, _ in PERTURB]
    if sorted(names) != sorted(EXPECT) or len(set(names)) != len(names):
        fails.append(f"EXPECT and PERTURB name different controls: "
                     f"{sorted(set(names) ^ set(EXPECT))}")
    for name, _, _, why in PERTURB:
        fails += [f"{name}: description {p}" for p in wording_problems(why, EXPECT.get(name, set()))]
    for name, old, new in HONEST:
        if old == "BINDER_BLIND":
            text = "\n".join(l for l in src.replace(KIND_A, KIND_B).split("\n")
                              if not l.startswith("#same_binders "))
            old = KIND_A
        else:
            text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out, _ = compile_copy(work, name, text)
        if rc != 0 or "error" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        text = src.replace(old, new)
        rc, out, path = compile_copy(work, name, text)
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
            continue
        decl = perturbed_decl(text, new)
        want = {(k, decl) for k in EXPECT.get(name, set())}
        got = error_sites(text, path, out)
        if got != want:
            fails.append(f"{name}: fails at {sorted(got)}, intended {sorted(want)}")
    if fails:
        print("Adr7Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr7Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls, each failing at its intended lines; location check self-test)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
