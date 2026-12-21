"""Negative control for Test/Adr65C4Statements.lean (run: python3 scripts/test_adr65c4_statements.py).

`Test/Adr65C4Statements.lean` restates ADR 0065 C4a's (with `hBs_of_run`, §28.27 (A)), C4b's and C5a's statements
(pinned 2026-12-14): sections `C4`, `C4b`, `C5a`.

Split from `scripts/test_adr65_statements.py` and `Test/Adr65Statements.lean` by stage (the lead, 2026-12-20: that
script's 306 sequential compiles of the whole file, about an hour, were in no gate). Each piece is the old file's
header, a consecutive run of its sections and its closing line, verbatim; the rows whose `old` lies in this piece
moved here unchanged. Each statement is restated verbatim, proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons; definitions are pinned by their bodies.

Each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). The driver is the old script's (logic unchanged). Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr65c4_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr65C4Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    # ADR 0065 C4a (pinned 2026-12-14, before C4a's gate)
    ("readFin_root without V monic",
     "      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) (π : PQ)\n    (hπ : π ∈ (Risch.AlgC.factorQ R.d).map (·.1))\n    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))\n    (hw : w ∈ (fibreC2 F S C B mc π).places) :\n    ∃ v, readFinC C B R (ofK w) = some v ∧\n      evalMod w.μ (resFinC C.n mc R) (nred w.μ (pC (1 / (w.e : ℚ)) * v)) = 0 := by\n  exact _root_.Risch.GC.C4.readFin_root C B mc hB R hR hVm π hπ w hw",
     "      (Polynomial.derivative (CPolynomial.toPoly R.d))) (π : PQ)\n    (hπ : π ∈ (Risch.AlgC.factorQ R.d).map (·.1))\n    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))\n    (hw : w ∈ (fibreC2 F S C B mc π).places) :\n    ∃ v, readFinC C B R (ofK w) = some v ∧\n      evalMod w.μ (resFinC C.n mc R) (nred w.μ (pC (1 / (w.e : ℚ)) * v)) = 0 := by\n  exact _root_.Risch.GC.C4.readFin_root C B mc hB R hR sorry π hπ w hw",
     "a stronger statement than the v2 text (non-monic V breaks the sampling)"),
    ("readFin_root without the 1/e factor",
     "      evalMod w.μ (resFinC C.n mc R) (nred w.μ (pC (1 / (w.e : ℚ)) * v)) = 0 := by",
     "      evalMod w.μ (resFinC C.n mc R) v = 0 := by",
     "a different, false statement (y² = x: reading 2, root 1)"),
    ("root_readFin without V monic",
     "      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic)\n    (z : AlgebraicClosure ℚ) (hz : Polynomial.aeval z (CPolynomial.toPoly (resFinC C.n mc R)) = 0) :\n    ∃ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∃ w ∈ (fibreC2 F S C B mc π).places, ∃ v,\n      readFinC C B R (ofK w) = some v ∧\n      ∃ σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* AlgebraicClosure ℚ,\n        σ (AdjoinRoot.mk _ (CPolynomial.toPoly (nred w.μ (pC (1 / (w.e : ℚ)) * v)))) = z := by\n  exact _root_.Risch.GC.C4.root_readFin C B mc hB R hR hVm z hz",
     "      (Polynomial.derivative (CPolynomial.toPoly R.d)))\n    (z : AlgebraicClosure ℚ) (hz : Polynomial.aeval z (CPolynomial.toPoly (resFinC C.n mc R)) = 0) :\n    ∃ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∃ w ∈ (fibreC2 F S C B mc π).places, ∃ v,\n      readFinC C B R (ofK w) = some v ∧\n      ∃ σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* AlgebraicClosure ℚ,\n        σ (AdjoinRoot.mk _ (CPolynomial.toPoly (nred w.μ (pC (1 / (w.e : ℚ)) * v)))) = z := by\n  exact _root_.Risch.GC.C4.root_readFin C B mc hB R hR sorry z hz",
     "a stronger statement than the v2 text"),
    ("root_readFin without the 1/e factor",
     "        σ (AdjoinRoot.mk _ (CPolynomial.toPoly (nred w.μ (pC (1 / (w.e : ℚ)) * v)))) = z := by",
     "        σ (AdjoinRoot.mk _ (CPolynomial.toPoly v)) = z := by",
     "a different, false statement"),
    ("readFin_eq_res with dX/dt off by t",
     "PowerSeries.X ^ (w.e - 1))).coeff (-1) =\n      AdjoinRoot.mk _ (CPolynomial.toPoly v) := by",
     "PowerSeries.X ^ w.e)).coeff (-1) =\n      AdjoinRoot.mk _ (CPolynomial.toPoly v) := by",
     "a different, false statement"),
    ("readInf_eq_res without the basis at infinity",
     "    (hBi : checkMax C.atInf Bi mci = true) (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)\n    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))\n    (hw : w ∈ (fibreC2 F S C.atInf Bi mci pX).places) [Fact (Irreducible (CPolynomial.toPoly w.μ))] (v : PQ)\n    (hv : readInfC C B R (ofK w) = some v)\n    (ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))\n    (hε : Risch.GC.K.IsExpansion C.atInf w (RingEquiv.refl _) ε) :\n    res (ε (phiInf C (vecL B C R.c / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly R.d))) *\n      ld (HahnSeries.single (w.e : ℤ) (ev w.μ w.c))⁻¹) = AdjoinRoot.mk _ (CPolynomial.toPoly v) := by\n  exact _root_.Risch.GC.C4.readInf_eq_res C B mc hB Bi mci hBi hn R hd w hw v hv ε hε",
     "    (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)\n    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))\n    (hw : w ∈ (fibreC2 F S C.atInf Bi mci pX).places) [Fact (Irreducible (CPolynomial.toPoly w.μ))] (v : PQ)\n    (hv : readInfC C B R (ofK w) = some v)\n    (ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))\n    (hε : Risch.GC.K.IsExpansion C.atInf w (RingEquiv.refl _) ε) :\n    res (ε (phiInf C (vecL B C R.c / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly R.d))) *\n      ld (HahnSeries.single (w.e : ℤ) (ev w.μ w.c))⁻¹) = AdjoinRoot.mk _ (CPolynomial.toPoly v) := by\n  exact _root_.Risch.GC.C4.readInf_eq_res C B mc hB Bi mci sorry hn R hd w hw v hv ε hε",
     "a stronger statement than signed off"),
    ("hermC_V without g.d ≠ 0",
     "theorem hermC_V (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :\n    (tp (hermC C B g).r.d).Monic ∧\n      IsCoprime (tp (hermC C B g).r.d) (derivative (tp (hermC C B g).r.d)) := by\n  exact _root_.Risch.GC.C4.hermC_V hB g hg",
     "theorem hermC_V (hB : checkMax C B mc = true) (g : BElt) :\n    (tp (hermC C B g).r.d).Monic ∧\n      IsCoprime (tp (hermC C B g).r.d) (derivative (tp (hermC C B g).r.d)) := by\n  exact _root_.Risch.GC.C4.hermC_V hB g sorry",
     "a stronger statement than proved"),
    ("resZeroC_iff without the curve-validity hypotheses",
     "theorem resZeroC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)\n    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :\n    resZeroC C B mc R = true ↔\n      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,\n        readFinC C B R (ofK w) = some 0) ∧\n      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by\n  exact _root_.Risch.GC.C4.resZeroC_iff hB hn hl R hR hVm",
     "theorem resZeroC_iff (hB : checkMax C B mc = true) (R : BElt)\n    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :\n    resZeroC C B mc R = true ↔\n      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,\n        readFinC C B R (ofK w) = some 0) ∧\n      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by\n  exact _root_.Risch.GC.C4.resZeroC_iff hB sorry sorry R hR hVm",
     "a stronger statement than the v3 text"),
    ("resZeroC_iff without V monic",
     "    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :\n    resZeroC C B mc R = true ↔\n      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,\n        readFinC C B R (ofK w) = some 0) ∧\n      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by\n  exact _root_.Risch.GC.C4.resZeroC_iff hB hn hl R hR hVm",
     "    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) :\n    resZeroC C B mc R = true ↔\n      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,\n        readFinC C B R (ofK w) = some 0) ∧\n      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by\n  exact _root_.Risch.GC.C4.resZeroC_iff hB hn hl R hR sorry",
     "a stronger statement than the v3 text"),
    ("resZeroC_iff without the readings at infinity",
     "        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by",
     "        True := by",
     "a different, false statement (residues at infinity ignored)"),
    ("resRatC_iff without the curve-validity hypotheses",
     "theorem resRatC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)\n    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :\n    resRatC C B mc R = true ↔\n      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,\n        ∃ q : ℚ, readFinC C B R (ofK w) = some (pC q)) ∧\n      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, ∃ q : ℚ, readInfC C B R (ofK w) = some (pC q) := by\n  exact _root_.Risch.GC.C4.resRatC_iff hB hn hl R hR hVm",
     "theorem resRatC_iff (hB : checkMax C B mc = true) (R : BElt)\n    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :\n    resRatC C B mc R = true ↔\n      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,\n        ∃ q : ℚ, readFinC C B R (ofK w) = some (pC q)) ∧\n      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, ∃ q : ℚ, readInfC C B R (ofK w) = some (pC q) := by\n  exact _root_.Risch.GC.C4.resRatC_iff hB sorry sorry R hR hVm",
     "a stronger statement than the v3 text"),
    ("resRatC_iff with zero readings at infinity",
     "        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, ∃ q : ℚ, readInfC C B R (ofK w) = some (pC q) := by",
     "        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by",
     "a different, false statement"),
    ("resDivC_spec without rational residues",
     "(hVm : (tp R.d).Monic)\n    (hrat : resRatC C B mc R = true) :\n    ∃ m s mD Bi mci, resDivC C B mc R = some (m, s, mD) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n      s.fins = (Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1) ∧\n      s.inf = fibreC2 F S C.atInf Bi mci pX ∧\n      1 ≤ m ∧ Risch.GC.K.checkSuppK S C B mc Bi mci s = true ∧ Risch.GC.K.checkMults s mD = true ∧\n      (∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)),\n        Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal →\n          ∃ q : ℚ, readFinC C B R (ofK s.fins[k].places[i]) = some (pC q) ∧\n            (Risch.GC.K.wdivFun C s mD (.inl v) : ℚ) = m * q) ∧\n      (∀ i (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C),\n        Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal →\n          ∃ q : ℚ, readInfC C B R (ofK s.inf.places[i]) = some (pC q) ∧\n            (Risch.GC.K.wdivFun C s mD (.inr w) : ℚ) = m * q) ∧\n      (∀ v : HeightOneSpectrum (Risch.GC.K.OC C),\n        algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal →\n          ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,\n            Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal) := by\n  exact _root_.Risch.GC.C4.resDivC_spec hB hn hl R hR hVm hrat",
     "(hVm : (tp R.d).Monic) :\n    ∃ m s mD Bi mci, resDivC C B mc R = some (m, s, mD) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧\n      s.fins = (Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1) ∧\n      s.inf = fibreC2 F S C.atInf Bi mci pX ∧\n      1 ≤ m ∧ Risch.GC.K.checkSuppK S C B mc Bi mci s = true ∧ Risch.GC.K.checkMults s mD = true ∧\n      (∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)),\n        Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal →\n          ∃ q : ℚ, readFinC C B R (ofK s.fins[k].places[i]) = some (pC q) ∧\n            (Risch.GC.K.wdivFun C s mD (.inl v) : ℚ) = m * q) ∧\n      (∀ i (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C),\n        Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal →\n          ∃ q : ℚ, readInfC C B R (ofK s.inf.places[i]) = some (pC q) ∧\n            (Risch.GC.K.wdivFun C s mD (.inr w) : ℚ) = m * q) ∧\n      (∀ v : HeightOneSpectrum (Risch.GC.K.OC C),\n        algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal →\n          ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,\n            Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal) := by\n  exact _root_.Risch.GC.C4.resDivC_spec hB hn hl R hR hVm sorry",
     "a stronger, false statement (irrational readings have no entries)"),
    ("resDivC_spec without the factor m",
     "            (Risch.GC.K.wdivFun C s mD (.inl v) : ℚ) = m * q) ∧",
     "            (Risch.GC.K.wdivFun C s mD (.inl v) : ℚ) = q) ∧",
     "a different, false statement (the conic: m = 2)"),
    ("resDivC_spec without the completeness conjunct",
     "            (Risch.GC.K.wdivFun C s mD (.inr w) : ℚ) = m * q) ∧\n      (∀ v : HeightOneSpectrum (Risch.GC.K.OC C),\n        algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal →\n          ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,\n            Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal) := by\n  exact _root_.Risch.GC.C4.resDivC_spec",
     "            (Risch.GC.K.wdivFun C s mD (.inr w) : ℚ) = m * q) := by\n  exact _root_.Risch.GC.C4.resDivC_spec",
     "a weaker statement than signed off"),
    ("resDivC_spec with R explicit-to-implicit",
     "theorem resDivC_spec (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)",
     "theorem resDivC_spec (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {R : BElt}",
     "a binder kind (only #same_binders catches it)"),
    # ADR 0065 C4b (pinned 2026-12-14, before C4b's gate)
    ("sysC_sound without checkMax",
     "theorem sysC_sound {mc : MaxCert} {δ : List ℤ} (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0)\n    (cs : List ℚ) (h : (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) :\n    (algPartC C B (sysC C.n (derivC C B) (hermC C B g).r δ).2 cs)′ = BElt.val C B (hermC C B g).r := by\n  exact _root_.Risch.GC.C4b.sysC_sound hB g hg cs h",
     "theorem sysC_sound {mc : MaxCert} {δ : List ℤ} (g : BElt) (hg : g.d ≠ 0)\n    (cs : List ℚ) (h : (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) :\n    (algPartC C B (sysC C.n (derivC C B) (hermC C B g).r δ).2 cs)′ = BElt.val C B (hermC C B g).r := by\n  exact _root_.Risch.GC.C4b.sysC_sound sorry g hg cs h",
     "a stronger statement than signed off"),
    ("sysC_sound with w′ = 0 claimed",
     "    (algPartC C B (sysC C.n (derivC C B) (hermC C B g).r δ).2 cs)′ = BElt.val C B (hermC C B g).r := by",
     "    (algPartC C B (sysC C.n (derivC C B) (hermC C B g).r δ).2 cs)′ = 0 := by",
     "a different, false statement"),
    ("algPart_of_deriv without the acceptance certificate (any basis)",
     "    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)\n    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) (w : FF C) (hw : w′ = BElt.val C B (hermC C B g).r) :\n    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧\n      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by\n  exact _root_.Risch.GC.C4b.algPart_of_deriv hA hn hl g hg w hw",
     "    (hn : 2 ≤ C.n)\n    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) (w : FF C) (hw : w′ = BElt.val C B (hermC C B g).r) :\n    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧\n      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by\n  exact _root_.Risch.GC.C4b.algPart_of_deriv sorry hn hl g hg w hw",
     "a stronger, false statement (δ unrelated to the basis: the bound fails)"),
    ("algPart_of_deriv without the curve-validity hypotheses",
     "    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)\n    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) (w : FF C) (hw : w′ = BElt.val C B (hermC C B g).r) :\n    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧\n      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by\n  exact _root_.Risch.GC.C4b.algPart_of_deriv hA hn hl g hg w hw",
     "    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)\n    (g : BElt) (hg : g.d ≠ 0) (w : FF C) (hw : w′ = BElt.val C B (hermC C B g).r) :\n    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧\n      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by\n  exact _root_.Risch.GC.C4b.algPart_of_deriv hA sorry sorry g hg w hw",
     "a stronger statement than signed off"),
    ("algPart_of_deriv with the bound K − 1",
     "    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧\n      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by",
     "    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ - 1) δ).length ∧\n      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ - 1) δ) cs := by",
     "a stronger, false statement ((y)′ on y² = x³ + 1 needs K = 2)"),
    ("sysC_iff without g.d ≠ 0",
     "    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) :\n    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) ↔\n      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by\n  exact _root_.Risch.GC.C4b.sysC_iff hA hn hl g hg",
     "    (hl : C.low.length = C.n) (g : BElt) :\n    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) ↔\n      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by\n  exact _root_.Risch.GC.C4b.sysC_iff hA hn hl g sorry",
     "a stronger statement than signed off"),
    ("sysC_iff one direction only",
     "    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) ↔\n      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by",
     "    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) →\n      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by",
     "a weaker statement than signed off"),
    ("sysC_iff with g explicit-to-implicit",
     "    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) :\n    (∃ cs, (sysC",
     "    (hl : C.low.length = C.n) {g : BElt} (hg : g.d ≠ 0) :\n    (∃ cs, (sysC",
     "a binder kind (only #same_binders catches it)"),
    # ADR 0065 C5a (pinned before C5a's gate)
    ("goodRedC_sound without the irreducibility conjunct",
     "      Irreducible (C'.toPoly.map (Polynomial.mapRingHom (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))))) ∧\n      B'.spanR C'",
     "      B'.spanR C'",
     "a weaker statement than signed off"),
    ("goodRedC_sound with irreducibility over 𝔽_q only",
     "      Irreducible (C'.toPoly.map (Polynomial.mapRingHom (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))))) ∧",
     "      Irreducible C'.toPoly ∧",
     "a weaker statement than signed off (not absolute irreducibility)"),
    ("goodRedC_sound with q implicit",
     "theorem goodRedC_sound (q : ℕ) [Fact q.Prime] (C : Curve ℚ)",
     "theorem goodRedC_sound {q : ℕ} [Fact q.Prime] (C : Curve ℚ)",
     "a binder kind (only #same_binders catches it)"),
    ("goodRedC_of_not_dvd without checkAccept",
     "    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (q : ℕ) [Fact q.Prime]\n    (hq : ¬ q ∣ badBound C B mc Bi mci) : goodRedC q C B mc Bi mci δ = true := by\n  exact _root_.Risch.GC.C5.goodRedC_of_not_dvd C B mc Bi mci δ hA q hq",
     "    (δ : List ℤ) (q : ℕ) [Fact q.Prime]\n    (hq : ¬ q ∣ badBound C B mc Bi mci) : goodRedC q C B mc Bi mci δ = true := by\n  exact _root_.Risch.GC.C5.goodRedC_of_not_dvd C B mc Bi mci δ sorry q hq",
     "a stronger, false statement (a rejected certificate is good nowhere)"),
    ("goodRedC_of_not_dvd with q ∣ badBound",
     "    (hq : ¬ q ∣ badBound C B mc Bi mci) : goodRedC q C B mc Bi mci δ = true := by",
     "    (hq : q ∣ badBound C B mc Bi mci) : goodRedC q C B mc Bi mci δ = true := by",
     "a different, false statement (q = 2 divides every badBound; Cell is bad at 2)"),
    ("goodRedC_of_not_dvd with q explicit-to-implicit",
     "    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (q : ℕ) [Fact q.Prime]\n    (hq : ¬ q ∣ badBound",
     "    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) {q : ℕ} [Fact q.Prime]\n    (hq : ¬ q ∣ badBound",
     "a binder kind (only #same_binders catches it)"),
    ("primeSearchC_spec without q ≠ 2",
     "    ∃ q, primeSearchC C B mc Bi mci δ = some q ∧ ∃ hq : q.Prime, q ≠ 2 ∧",
     "    ∃ q, primeSearchC C B mc Bi mci δ = some q ∧ ∃ hq : q.Prime,",
     "a weaker statement than signed off"),
    ("primeSearchC_spec without good reduction",
     "      (haveI : Fact q.Prime := ⟨hq⟩; goodRedC q C B mc Bi mci δ = true) := by\n  exact _root_.Risch.GC.C5.primeSearchC_spec",
     "      True := by\n  exact _root_.Risch.GC.C5.primeSearchC_spec",
     "a weaker statement than signed off"),
    ("primeSearchC_spec without checkAccept",
     "    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :\n    ∃ q, primeSearchC C B mc Bi mci δ = some q ∧ ∃ hq : q.Prime, q ≠ 2 ∧\n      (haveI : Fact q.Prime := ⟨hq⟩; goodRedC q C B mc Bi mci δ = true) := by\n  exact _root_.Risch.GC.C5.primeSearchC_spec C B mc Bi mci δ hA",
     "    (δ : List ℤ) :\n    ∃ q, primeSearchC C B mc Bi mci δ = some q ∧ ∃ hq : q.Prime, q ≠ 2 ∧\n      (haveI : Fact q.Prime := ⟨hq⟩; goodRedC q C B mc Bi mci δ = true) := by\n  exact _root_.Risch.GC.C5.primeSearchC_spec C B mc Bi mci δ sorry",
     "a stronger, false statement (a rejected certificate: the search finds nothing)"),
    ('hBs_of_run without the checkMaxAt conjunct',
     '    ∃ Bs mcs, Risch.GC.R2.finite C.atInf = some (Bs, mcs) ∧ checkMaxAt C.atInf Bs mcs = true := by\n  exact _root_.Risch.GC.C4.hBs_of_run',
     '    ∃ Bs mcs, Risch.GC.R2.finite C.atInf = some (Bs, mcs) := by\n  exact _root_.Risch.GC.C4.hBs_of_run',
     'a weaker statement than signed off (hBs is the checkMaxAt conjunct)'),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem readFin_root ', 'theorem  readFin_root ')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65C4Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65c4_statements-", dir=SCRATCH))
    src = SRC.read_text(encoding="utf-8")
    fails = []
    for name, old, new in HONEST:
        text = src if old is None else src.replace(old, new)
        if old is not None and src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times")
            continue
        rc, out = compile_copy(work, name, text)
        if rc != 0 or "error" in out:
            fails.append(f"{name}: expected to compile, got rc={rc}: {out[:300]}")
    for name, old, new, why in PERTURB:
        if src.count(old) != 1:
            fails.append(f"{name}: pattern occurs {src.count(old)} times (the file changed?)")
            continue
        rc, out = compile_copy(work, name, src.replace(old, new))
        if rc == 0 and "error" not in out:
            fails.append(f"{name}: perturbed copy compiled ({why})")
    if fails:
        print("Adr65C4Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65C4Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
