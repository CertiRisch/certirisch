"""Negative control for Test/Adr65Statements.lean (run: python3 scripts/test_adr65_statements.py).

`Test/Adr65Statements.lean` restates ADR 0065 C1's, C2's, C3's, C4a's, C4b's, C5a's and C5b's statements (C2's to C5a's pinned 2026-12-14, C5b's T1 and D1–D7 bodies 2026-12-15) verbatim, each proved by the
repository lemma of the same name, with `type_of%` `rfl` and `#same_binders` comparisons. This script shows the
check has teeth (CLAUDE.md rules 9, 9b): each perturbed copy below must **fail** to compile, and the unmodified copy
(and a whitespace-only change) must pass. A copy of `scripts/test_adr25_statements.py`'s driver. Copies are compiled
from the repo root in a fresh per-run directory ~/scratch/test_adr65_statements-XXXXXXXX/ (rule 8), removed when the
run passes and kept for inspection when it fails.
"""

import os
import shutil
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Test" / "Adr65Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("round2_total without the discriminant hypothesis",
     "    (hd : discOf C (powBasis C.n) ≠ 0) : ∃ B c, finite C = some (B, c) ∧ checkMax C B c = true := by",
     "    : ∃ B c, finite C = some (B, c) ∧ checkMax C B c = true := by",
     "a stronger, false statement (Δ = 0: (y − x)²(y + 1))"),
    ("round2_total with a weaker conclusion (checkMaxAt instead of checkMax)",
     "∃ B c, finite C = some (B, c) ∧ checkMax C B c = true := by",
     "∃ B c, finite C = some (B, c) ∧ checkMaxAt C B c = true := by",
     "a weaker statement than proposed"),
    ("round2_total with C explicit",
     "theorem round2_total [CharZero K] {C : Curve K}",
     "theorem round2_total [CharZero K] (C : Curve K)",
     "a binder kind (only #same_binders catches it)"),
    ("round2_total_at at the finite curve",
     "    ∃ B c, atInfinity C = some (B, c) ∧ checkMaxAt C.atInf B c = true := by",
     "    ∃ B c, atInfinity C = some (B, c) ∧ checkMaxAt C B c = true := by",
     "a different, false statement"),
    ("checkConstants_sound concluding AbsIrr",
     "theorem checkConstants_sound (C : Curve K) (c : List (CPolynomial K)) (m : CPolynomial K) (h : checkConstants C c m = true) :\n    ¬ AbsIrr C := by",
     "theorem checkConstants_sound (C : Curve K) (c : List (CPolynomial K)) (m : CPolynomial K) (h : checkConstants C c m = true) :\n    AbsIrr C := by",
     "the opposite, false statement"),
    ("checkConstants_sound without its certificate",
     "(m : CPolynomial K) (h : checkConstants C c m = true) :",
     "(m : CPolynomial K) :",
     "a stronger, false statement"),
    ("accept_sound without its certificate",
     "(mci : MaxCert K) (δ : List ℤ) (h : AC.checkAccept C B mc Bi mci δ = true) : AbsIrr C := by",
     "(mci : MaxCert K) (δ : List ℤ) : AbsIrr C := by",
     "a stronger, false statement (y² − 2x²)"),
    ("accept_sound without CharZero",
     "theorem accept_sound [CharZero K] (C : Curve K)",
     "theorem accept_sound (C : Curve K)",
     "a stronger statement than proposed"),
    ("span_eq_integralClosure_red with checkMaxAt",
     "    (h : checkMax C B c = true) :\n    B.spanR C = (integralClosure",
     "    (h : checkMaxAt C B c = true) :\n    B.spanR C = (integralClosure",
     "a stronger, false statement (local only)"),
    ("span_eq_integralClosure_red as an inclusion",
     "    B.spanR C = (integralClosure (Polynomial K) (FF C)).toSubmodule := by",
     "    B.spanR C ≤ (integralClosure (Polynomial K) (FF C)).toSubmodule := by",
     "a weaker statement than proposed"),
    ("discOf_powBasis_ne_zero without AbsIrr",
     "theorem discOf_powBasis_ne_zero {C : Curve K} [CharZero K] (hA : AbsIrr C) (hn : 2 ≤ C.n)",
     "theorem discOf_powBasis_ne_zero {C : Curve K} [CharZero K] (hn : 2 ≤ C.n)",
     "a stronger, false statement"),
    ("checkMax_map as one implication",
     "    checkMax (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ c) = checkMax C B c := by",
     "    (checkMax C B c = true → checkMax (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ c) = true) := by",
     "a weaker statement than proposed"),
    ("checkMaxAt_atInf_map without atInf on the left",
     "    checkMaxAt (CM.mapC φ C).atInf (CM.mapB φ B) (CM.mapMC φ c) = checkMaxAt C.atInf B c := by",
     "    checkMaxAt (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ c) = checkMaxAt C.atInf B c := by",
     "a different, false statement"),
]

PERTURB += [
    ("absIrrDecide_complete without AbsIrr",
     "theorem absIrrDecide_complete {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (hA : AbsIrr C) :",
     "theorem absIrrDecide_complete {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n) :",
     "a stronger, false statement (y² − 2x² is refused)"),
    ("absIrrDecide_complete without the certificate check",
     "absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true := by",
     "absIrrDecide C = .accept B mc Bi mci δ := by",
     "a weaker statement than signed off"),
    ("absIrrDecide_complete with C explicit",
     "theorem absIrrDecide_complete {C : Curve K}",
     "theorem absIrrDecide_complete (C : Curve K)",
     "a binder kind (only #same_binders catches it)"),
]

# ADR 0065 C2 (pinned 2026-12-14, the lead's decision 2)
PERTURB += [
    ("det_smul_mem_adjoin without the index",
     "    b.det (fun i : Fin n => θ ^ (i : ℕ)) • s ∈ Algebra.adjoin R {θ} := by",
     "    s ∈ Algebra.adjoin R {θ} := by",
     "a stronger, false statement (R[θ] ≠ S in general)"),
    ("conductor_sup_eq_top without the index hypothesis",
     "    (hd : b.det (fun i : Fin n => θ ^ (i : ℕ)) ∉ p) :\n    (conductor R θ).comap",
     "    :\n    (conductor R θ).comap",
     "a stronger, false statement (θ = 0)"),
    ("kd_prime with pS ≤ P^(e+1)",
     "      p.map (algebraMap R S) ≤ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ e := by",
     "      p.map (algebraMap R S) ≤ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ (e + 1) := by",
     "a stronger, false statement (unramified p)"),
    ("kd_prime without the conductor hypothesis",
     "theorem kd_prime (p : Ideal R) [hp : p.IsMaximal] (hp0 : p ≠ ⊥) {θ : S}\n    (hx : (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤) (hθ",
     "theorem kd_prime (p : Ideal R) [hp : p.IsMaximal] (hp0 : p ≠ ⊥) {θ : S}\n    (hθ",
     "a stronger, false statement (θ with p dividing the index)"),
    ("dedekind_unif with e ≥ 1",
     "(g h F₁ : R[X]) (e : ℕ) (he : 2 ≤ e)",
     "(g h F₁ : R[X]) (e : ℕ) (he : 1 ≤ e)",
     "a stronger statement than signed off"),
    ("dedekind_unif without coprimality",
     "    (hcop : IsCoprime (g.map (Ideal.Quotient.mk p)) (h.map (Ideal.Quotient.mk p)))\n",
     "",
     "a stronger, false statement (h = g)"),
    ("thetaAt_isSome without irreducibility",
     "    (hπ : (CPolynomial.toPoly π).Monic) (hirr : Irreducible (CPolynomial.toPoly π)) :\n    (thetaAt",
     "    (hπ : (CPolynomial.toPoly π).Monic) :\n    (thetaAt",
     "a stronger statement than signed off"),
    ("checkFibre_fibreC2 without irreducibility of π",
     "    (hπm : π.leadingCoeff = 1) (hπi : Irreducible (CPolynomial.toPoly π)) :\n    Risch.GC.K.checkFibreK",
     "    (hπm : π.leadingCoeff = 1) :\n    Risch.GC.K.checkFibreK",
     "a stronger, false statement (π = x²)"),
    ("checkFibre_fibreC2 with C explicit",
     "theorem checkFibre_fibreC2 (F : FactorDeliverable) (S : IrrCertSystem ℚ W) {C : Curve ℚ}",
     "theorem checkFibre_fibreC2 (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ)",
     "a binder kind (only #same_binders catches it)"),
    ("supportC2_total without F irreducible",
     "theorem supportC2_total (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ)\n    [hC : Fact (Irreducible C.toPolyK)] (hn",
     "theorem supportC2_total (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ)\n    (hn",
     "a stronger, false statement (a reducible F)"),
    ("supportC2_total without the checker conjunct",
     "    ∃ B mc Bi mci s, supportC2 F S C = some (B, mc, Bi, mci, s) ∧\n      Risch.GC.K.checkSuppK S C B mc Bi mci s = true := by",
     "    ∃ B mc Bi mci s, supportC2 F S C = some (B, mc, Bi, mci, s) := by",
     "a weaker statement than signed off"),
    ("supportC2_total with 1 ≤ n",
     "    [hC : Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) :",
     "    [hC : Fact (Irreducible C.toPolyK)] (hn : 1 ≤ C.n) (hl : C.low.length = C.n) :",
     "a stronger statement than signed off"),
]

# ADR 0065 C3 (pinned 2026-12-14, D-C3-3)
PERTURB += [
    ("checkDeriv_derivC without checkMax",
     "theorem checkDeriv_derivC (hB : checkMax C B mc = true) : checkDeriv C B (derivC C B) = true := by",
     "theorem checkDeriv_derivC : checkDeriv C B (derivC C B) = true := by",
     "a stronger, false statement (an empty basis)"),
    ("squarefree_derivC_E with E² squarefree claimed as E·x",
     "theorem squarefree_derivC_E (hB : checkMax C B mc = true) : Squarefree (CPolynomial.toPoly (derivC C B).E) := by",
     "theorem squarefree_derivC_E (hB : checkMax C B mc = true) :\n    Squarefree (CPolynomial.toPoly (derivC C B).E * Polynomial.X ^ 2) := by",
     "a different, false statement"),
    ("val_deriv without the order hypothesis",
     "    (hz : HeightOneSpectrum.valuation (FF C) P z ≠ 1) (hz0 : z ≠ 0) :",
     "    (hz0 : z ≠ 0) :",
     "a stronger, false statement (z a unit at P)"),
    ("val_deriv without the curve-validity hypotheses",
     "theorem val_deriv (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (P",
     "theorem val_deriv (P",
     "a stronger statement than the v2 text"),
    ("val_deriv with the exponent negated",
     "        WithZero.coe (Multiplicative.ofAdd (P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ)) := by",
     "        WithZero.coe (Multiplicative.ofAdd (-(P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ))) := by",
     "a different, false statement"),
    ("dvd_of_trager_C without k ≥ 1",
     "    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by",
     "    (k : ℕ) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by",
     "a stronger, false statement (k = 0)"),
    ("dvd_of_trager_C without the derivative-matrix identity",
     "    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)\n    (k : ℕ) (hk : 1 ≤ k) (hZ",
     "    (k : ℕ) (hk : 1 ≤ k) (hZ",
     "a stronger, false statement (M arbitrary)"),
    ("dvd_of_trager_C without V squarefree",
     "theorem dvd_of_trager_C (hB : checkMax C B mc = true) (Bv : Fin C.n → ℚ[X]) (U V T E : ℚ[X]) (hV0 : V ≠ 0)\n    (hVsq : IsCoprime V (derivative V)) (hUV",
     "theorem dvd_of_trager_C (hB : checkMax C B mc = true) (Bv : Fin C.n → ℚ[X]) (U V T E : ℚ[X]) (hV0 : V ≠ 0)\n    (hUV",
     "a stronger statement than signed off"),
    ("det_coprime_C without U coprime to V",
     "theorem det_coprime_C (hB : checkMax C B mc = true) (U V T E : ℚ[X]) (hV0 : V ≠ 0)\n    (hVsq : IsCoprime V (derivative V)) (hUV : IsCoprime U V) (hTE",
     "theorem det_coprime_C (hB : checkMax C B mc = true) (U V T E : ℚ[X]) (hV0 : V ≠ 0)\n    (hVsq : IsCoprime V (derivative V)) (hTE",
     "a stronger, false statement (U = V)"),
    ("checkHerm_hermC without g.d ≠ 0",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) :",
     "a stronger, false statement (checkHerm requires g.d ≠ 0)"),
    ("checkHerm_hermC without checkMax",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :",
     "theorem checkHerm_hermC (g : BElt) (hg : g.d ≠ 0) :",
     "a stronger statement than signed off"),
    ("checkHerm_hermC with g explicit-to-implicit",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) (hg",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) {g : BElt} (hg",
     "a binder kind (only #same_binders catches it)"),
]

# ADR 0065 C4a (pinned 2026-12-14, before C4a's gate)
PERTURB += [
    ("readFin_root without V monic",
     "      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) (π : PQ)",
     "      (Polynomial.derivative (CPolynomial.toPoly R.d))) (π : PQ)",
     "a stronger statement than the v2 text (non-monic V breaks the sampling)"),
    ("readFin_root without the 1/e factor",
     "      evalMod w.μ (resFinC C.n mc R) (nred w.μ (pC (1 / (w.e : ℚ)) * v)) = 0 := by",
     "      evalMod w.μ (resFinC C.n mc R) v = 0 := by",
     "a different, false statement (y² = x: reading 2, root 1)"),
    ("root_readFin without V monic",
     "      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic)\n    (z : AlgebraicClosure ℚ)",
     "      (Polynomial.derivative (CPolynomial.toPoly R.d)))\n    (z : AlgebraicClosure ℚ)",
     "a stronger statement than the v2 text"),
    ("root_readFin without the 1/e factor",
     "        σ (AdjoinRoot.mk _ (CPolynomial.toPoly (nred w.μ (pC (1 / (w.e : ℚ)) * v)))) = z := by",
     "        σ (AdjoinRoot.mk _ (CPolynomial.toPoly v)) = z := by",
     "a different, false statement"),
    ("readFin_eq_res with dX/dt off by t",
     "PowerSeries.X ^ (w.e - 1))).coeff (-1) =",
     "PowerSeries.X ^ w.e)).coeff (-1) =",
     "a different, false statement"),
    ("readInf_eq_res without the basis at infinity",
     "    (hBi : checkMax C.atInf Bi mci = true) (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)",
     "    (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)",
     "a stronger statement than signed off"),
    ("hermC_V without g.d ≠ 0",
     "theorem hermC_V (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :",
     "theorem hermC_V (hB : checkMax C B mc = true) (g : BElt) :",
     "a stronger statement than proved"),
    ("resZeroC_iff without the curve-validity hypotheses",
     "theorem resZeroC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)",
     "theorem resZeroC_iff (hB : checkMax C B mc = true) (R : BElt)",
     "a stronger statement than the v3 text"),
    ("resZeroC_iff without V monic",
     "    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :\n    resZeroC",
     "    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) :\n    resZeroC",
     "a stronger statement than the v3 text"),
    ("resZeroC_iff without the readings at infinity",
     "        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by",
     "        True := by",
     "a different, false statement (residues at infinity ignored)"),
    ("resRatC_iff without the curve-validity hypotheses",
     "theorem resRatC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)",
     "theorem resRatC_iff (hB : checkMax C B mc = true) (R : BElt)",
     "a stronger statement than the v3 text"),
    ("resRatC_iff with zero readings at infinity",
     "        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, ∃ q : ℚ, readInfC C B R (ofK w) = some (pC q) := by",
     "        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by",
     "a different, false statement"),
    ("resDivC_spec without rational residues",
     "(hVm : (tp R.d).Monic)\n    (hrat : resRatC C B mc R = true) :",
     "(hVm : (tp R.d).Monic) :",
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
]

# ADR 0065 C4b (pinned 2026-12-14, before C4b's gate)
PERTURB += [
    ("sysC_sound without checkMax",
     "theorem sysC_sound {mc : MaxCert} {δ : List ℤ} (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0)",
     "theorem sysC_sound {mc : MaxCert} {δ : List ℤ} (g : BElt) (hg : g.d ≠ 0)",
     "a stronger statement than signed off"),
    ("sysC_sound with w′ = 0 claimed",
     "    (algPartC C B (sysC C.n (derivC C B) (hermC C B g).r δ).2 cs)′ = BElt.val C B (hermC C B g).r := by",
     "    (algPartC C B (sysC C.n (derivC C B) (hermC C B g).r δ).2 cs)′ = 0 := by",
     "a different, false statement"),
    ("algPart_of_deriv without the acceptance certificate (any basis)",
     "    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)\n    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) (w : FF C)",
     "    (hn : 2 ≤ C.n)\n    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) (w : FF C)",
     "a stronger, false statement (δ unrelated to the basis: the bound fails)"),
    ("algPart_of_deriv without the curve-validity hypotheses",
     "    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)\n    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) (w : FF C)",
     "    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)\n    (g : BElt) (hg : g.d ≠ 0) (w : FF C)",
     "a stronger statement than signed off"),
    ("algPart_of_deriv with the bound K − 1",
     "    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧\n      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by",
     "    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ - 1) δ).length ∧\n      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ - 1) δ) cs := by",
     "a stronger, false statement ((y)′ on y² = x³ + 1 needs K = 2)"),
    ("sysC_iff without g.d ≠ 0",
     "    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) :\n    (∃ cs, (sysC",
     "    (hl : C.low.length = C.n) (g : BElt) :\n    (∃ cs, (sysC",
     "a stronger statement than signed off"),
    ("sysC_iff one direction only",
     "    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) ↔\n      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by",
     "    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) →\n      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by",
     "a weaker statement than signed off"),
    ("sysC_iff with g explicit-to-implicit",
     "    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) :\n    (∃ cs, (sysC",
     "    (hl : C.low.length = C.n) {g : BElt} (hg : g.d ≠ 0) :\n    (∃ cs, (sysC",
     "a binder kind (only #same_binders catches it)"),
]

# ADR 0065 C5a (pinned before C5a's gate)
PERTURB += [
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
     "    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (q : ℕ) [Fact q.Prime]\n    (hq : ¬ q ∣ badBound",
     "    (δ : List ℤ) (q : ℕ) [Fact q.Prime]\n    (hq : ¬ q ∣ badBound",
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
     "    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :\n    ∃ q, primeSearchC",
     "    (δ : List ℤ) :\n    ∃ q, primeSearchC",
     "a stronger, false statement (a rejected certificate: the search finds nothing)"),
]

# ADR 0065 C5b (T1 and the bodies of D1–D7, pinned before C5b-3's gate)
PERTURB += [
    ("ckPrime without HC6 (D(x_A) ≠ 0)",
     "    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD : (discB C.n mc).eval xA ≠ 0)\n",
     "    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n",
     "a stronger statement than signed off"),
    ("ckPrime without HC10 (checkTube)",
     "    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)\n    (E : Risch.GC.K.Divisor C)",
     "    (ε : List (ZMod R.p))\n    (E : Risch.GC.K.Divisor C)",
     "a stronger statement than signed off"),
    ("ckPrime without the separator (checkSep)",
     "    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix",
     "    (η : List (ZMod R.p))\n    (hix",
     "a stronger statement than signed off"),
    ("ckPrime without HC8 (E ≠ d·A)",
     "    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)\n",
     "",
     "a stronger, false statement (E = d·A: X_E = 0 is principal)"),
    ("ckPrime without HC9 (the left inverse)",
     "    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)\n    (N : ℕ) (hN : 1 ≤ N) :",
     "    (L : List (List ℚ))\n    (N : ℕ) (hN : 1 ≤ N) :",
     "a stronger statement than signed off"),
    ("ckPrime without HC3 (p ≠ 2)",
     "(hR : R.Realizes σ) (hp2 : R.p ≠ 2)\n    (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD",
     "(hR : R.Realizes σ)\n    (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD",
     "a stronger statement than signed off"),
    ("ckPrime without good reduction",
     "    (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)\n    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD",
     "    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)\n    (ha : ∀ i, pIntK R (a.getD i 0) = true)\n    (hD",
     "a stronger statement than signed off"),
    ("ckPrime with N = 0 allowed",
     "    (N : ℕ) (hN : 1 ≤ N) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime",
     "    (N : ℕ) :\n    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime",
     "a stronger, false statement (0·X_E is principal)"),
    ("ckPrime without check (i) for θ",
     "(hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA",
     "(hix : CheckI R (normCoord C E (xOC C)) xA d)\n    (hDA",
     "a stronger statement than signed off"),
    ("ckPrime without E affine",
     "(hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA",
     "(hE0 : 0 ≤ E) (d : ℕ) (hd : 1 ≤ d)\n    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)\n    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)\n    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)\n    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)\n    (hDA",
     "a stronger statement than signed off"),
    ("ckPrime with a weaker conclusion (φ = 1 only)",
     "    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by\n  exact _root_.Risch.GC.C5b.ckPrime",
     "    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ ∧ φ = 1 := by\n  exact _root_.Risch.GC.C5b.ckPrime",
     "a weaker statement than signed off"),
    ("ckPrime with C implicit",
     "theorem ckPrime (C : Curve ℚ)",
     "theorem ckPrime {C : Curve ℚ}",
     "a binder kind (only #same_binders catches it)"),
    ("checkTube without ε̄ ≠ 0",
     "    ε.length == n && ε.any (· != 0) && fibMul R n mc xA ε ε == ε &&",
     "    ε.length == n && fibMul R n mc xA ε ε == ε &&",
     "a weaker check (ε̄ = 0 passes: HC10 vacuous)"),
    ("checkSep without θ's p-integrality",
     "    θ.length == n && θ.all (fun t => (List.range (t.natDegree + 1)).all fun j => pIntK R (t.coeff j)) &&\n",
     "    θ.length == n &&\n",
     "a weaker check than signed off"),
    ("checkPtA without a₀ = 1",
     "    a.length == n && a.getD 0 0 == 1 &&",
     "    a.length == n &&",
     "a weaker check (a = 0 passes)"),
    ("IsPlaceA without x − x_A ∈ v",
     "    algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal ∧\n      ∀ (i : Fin C.n) (z : Risch.GC.K.OC C), (z : FF C) = B.elemR C i - algebraMap ℚ (FF C) (a.getD i 0) →\n        z ∈ v.asIdeal := rfl",
     "      ∀ (i : Fin C.n) (z : Risch.GC.K.OC C), (z : FF C) = B.elemR C i - algebraMap ℚ (FF C) (a.getD i 0) →\n        z ∈ v.asIdeal := rfl",
     "a different definition"),
    ("holoIdxC with a ≤ δᵢ − 1",
     "(List.range (δ.getD i 0 - 1).toNat).map fun a => (i, a) := rfl",
     "(List.range (δ.getD i 0).toNat).map fun a => (i, a) := rfl",
     "a different definition (one differential too many: not holomorphic)"),
    ("taylorC without D⁻¹",
     "          branchC n mc xA a j else 0) * (atA xA (tp (discB n mc)))⁻¹) := rfl",
     "          branchC n mc xA a j else 0)) := rfl",
     "a different definition (not the dual basis)"),
    ("fibMul with the table transposed",
     "      u.getD i 0 * v.getD j 0 * R.res ((m3 mc i j k).eval xA)).sum := rfl",
     "      u.getD i 0 * v.getD j 0 * R.res ((m3 mc j i k).eval xA)).sum := rfl",
     "a different body (equal only under the table's symmetry)"),
]

HONEST = [('unchanged', None, None),
          ('whitespace only', 'theorem round2_total [CharZero K] {C', 'theorem  round2_total [CharZero K] {C')]


def compile_copy(work, name, text):
    d = work / name.replace(" ", "_").replace("/", "_").replace("·", "")
    d.mkdir(parents=True, exist_ok=True)
    f = d / "Adr65Statements.lean"
    f.write_text(text, encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT, timeout=900)
    return r.returncode, r.stdout + r.stderr


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="test_adr65_statements-", dir=SCRATCH))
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
        print("Adr65Statements negative control FAILED:")
        print("\n".join("  " + f for f in fails))
        print(f"copies kept in {work}")
        return 1
    shutil.rmtree(work, ignore_errors=True)
    print(f"Adr65Statements negative control passed ({len(HONEST)} positive, {len(PERTURB)} "
          f"negative controls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
