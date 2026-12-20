"""Negative control for Test/Adr65Statements.lean (run: python3 scripts/test_adr65_statements.py).

`Test/Adr65Statements.lean` restates ADR 0065 C1's, C2's and C3's statements (C1's pinned 2026-12-13, C2's and C3's
2026-12-14): sections `K`, `L1`, `T9`, `C2Abs`, `C2K`, `C2Q`, `C3`. The other stages' pins are in
`Test/Adr65C4Statements.lean` (C4a, C4b, C5a), `Test/Adr65C5bStatements.lean` (C5b, C5c-1, C5c-4, C6-7b's P1–P3),
`Test/Adr65C6aStatements.lean` (C6-7b's `C6de`, C6a, C6a-3, C6a-4), `Test/Adr65C6cStatements.lean` (C6c-1+2, C6c-6),
`Test/Adr65C6c4Statements.lean` (C6c-4, C6c-3), `Test/Adr65C6c4bStatements.lean` (C6c-4b) and
`Test/Adr65C6c5Statements.lean` (C6c-3b, C6c-5), each with its own script.

Split from `scripts/test_adr65_statements.py` and `Test/Adr65Statements.lean` by stage (the lead, 2026-12-20: that
script's 306 sequential compiles of the whole file, about an hour, were in no gate). Each piece is the old file's
header, a consecutive run of its sections and its closing line, verbatim; the rows whose `old` lies in this piece
moved here unchanged. Each statement is restated verbatim, proved by the repository lemma of the same name, with
`type_of%` `rfl` and `#same_binders` comparisons; definitions are pinned by their bodies.

Each perturbed copy below must **fail** to compile, and the unmodified copy (and a whitespace-only change) must pass
(CLAUDE.md rules 9, 9b). The driver is the old script's (logic unchanged). Copies are compiled from the repo root in a
fresh per-run directory ~/scratch/test_adr65_statements-XXXXXXXX/ (rule 8), removed when the run passes and kept for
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
SRC = ROOT / "Test" / "Adr65Statements.lean"
SCRATCH = Path(os.path.expanduser("~/scratch"))

# (name, old, new, why it must fail)
PERTURB = [
    ("round2_total without the discriminant hypothesis",
     "    (hd : discOf C (powBasis C.n) ≠ 0) : ∃ B c, finite C = some (B, c) ∧ checkMax C B c = true := by\n  exact _root_.Risch.GC.R2.round2_total hn hl hd",
     "    : ∃ B c, finite C = some (B, c) ∧ checkMax C B c = true := by\n  exact _root_.Risch.GC.R2.round2_total hn hl sorry",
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
     "(m : CPolynomial K) (h : checkConstants C c m = true) :\n    ¬ AbsIrr C := by\n  exact _root_.Risch.GC.R2.checkConstants_sound C c m h",
     "(m : CPolynomial K) :\n    ¬ AbsIrr C := by\n  exact _root_.Risch.GC.R2.checkConstants_sound C c m sorry",
     "a stronger, false statement"),
    ("accept_sound without its certificate",
     "(mci : MaxCert K) (δ : List ℤ) (h : AC.checkAccept C B mc Bi mci δ = true) : AbsIrr C := by\n  exact _root_.Risch.GC.AC.accept_sound C B mc Bi mci δ h",
     "(mci : MaxCert K) (δ : List ℤ) : AbsIrr C := by\n  exact _root_.Risch.GC.AC.accept_sound C B mc Bi mci δ sorry",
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
     "theorem discOf_powBasis_ne_zero {C : Curve K} [CharZero K] (hA : AbsIrr C) (hn : 2 ≤ C.n)\n    (hl : C.low.length = C.n) : discOf C (powBasis C.n) ≠ 0 := by\n  exact _root_.Risch.GC.R2.discOf_powBasis_ne_zero hA hn hl",
     "theorem discOf_powBasis_ne_zero {C : Curve K} [CharZero K] (hn : 2 ≤ C.n)\n    (hl : C.low.length = C.n) : discOf C (powBasis C.n) ≠ 0 := by\n  exact _root_.Risch.GC.R2.discOf_powBasis_ne_zero sorry hn hl",
     "a stronger, false statement"),
    ("checkMax_map as one implication",
     "    checkMax (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ c) = checkMax C B c := by",
     "    (checkMax C B c = true → checkMax (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ c) = true) := by",
     "a weaker statement than proposed"),
    ("checkMaxAt_atInf_map without atInf on the left",
     "    checkMaxAt (CM.mapC φ C).atInf (CM.mapB φ B) (CM.mapMC φ c) = checkMaxAt C.atInf B c := by",
     "    checkMaxAt (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ c) = checkMaxAt C.atInf B c := by",
     "a different, false statement"),
    ("absIrrDecide_complete without AbsIrr",
     "theorem absIrrDecide_complete {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (hA : AbsIrr C) :\n    ∃ B mc Bi mci δ, absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true := by\n  exact _root_.Risch.GC.R2.absIrrDecide_complete hn hl hA",
     "theorem absIrrDecide_complete {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n) :\n    ∃ B mc Bi mci δ, absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true := by\n  exact _root_.Risch.GC.R2.absIrrDecide_complete hn hl sorry",
     "a stronger, false statement (y² − 2x² is refused)"),
    ("absIrrDecide_complete without the certificate check",
     "absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true := by",
     "absIrrDecide C = .accept B mc Bi mci δ := by",
     "a weaker statement than signed off"),
    ("absIrrDecide_complete with C explicit",
     "theorem absIrrDecide_complete {C : Curve K}",
     "theorem absIrrDecide_complete (C : Curve K)",
     "a binder kind (only #same_binders catches it)"),
    # ADR 0065 C2 (pinned 2026-12-14, the lead's decision 2)
    ("det_smul_mem_adjoin without the index",
     "    b.det (fun i : Fin n => θ ^ (i : ℕ)) • s ∈ Algebra.adjoin R {θ} := by",
     "    s ∈ Algebra.adjoin R {θ} := by",
     "a stronger, false statement (R[θ] ≠ S in general)"),
    ("conductor_sup_eq_top without the index hypothesis",
     "    (hd : b.det (fun i : Fin n => θ ^ (i : ℕ)) ∉ p) :\n    (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤ := by\n  exact _root_.Risch.GC.C2.conductor_sup_eq_top b θ p hd",
     "    :\n    (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤ := by\n  exact _root_.Risch.GC.C2.conductor_sup_eq_top b θ p sorry",
     "a stronger, false statement (θ = 0)"),
    ("kd_prime with pS ≤ P^(e+1)",
     "      p.map (algebraMap R S) ≤ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ e := by",
     "      p.map (algebraMap R S) ≤ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ (e + 1) := by",
     "a stronger, false statement (unramified p)"),
    ("kd_prime without the conductor hypothesis",
     "theorem kd_prime (p : Ideal R) [hp : p.IsMaximal] (hp0 : p ≠ ⊥) {θ : S}\n    (hx : (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤) (hθ : IsIntegral R θ) (g : R[X]) (e : ℕ)\n    (he : 1 ≤ e) (hgm : (g.map (Ideal.Quotient.mk p)).Monic) (hgi : Irreducible (g.map (Ideal.Quotient.mk p)))\n    (hge : (g.map (Ideal.Quotient.mk p)) ^ e ∣ (minpoly R θ).map (Ideal.Quotient.mk p)) :\n    (Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g})).IsPrime ∧\n      Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ≠ ⊥ ∧\n      p.map (algebraMap R S) ≤ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ e := by\n  exact _root_.Risch.GC.C2.kd_prime p hp0 hx hθ g e he hgm hgi hge",
     "theorem kd_prime (p : Ideal R) [hp : p.IsMaximal] (hp0 : p ≠ ⊥) {θ : S}\n    (hθ : IsIntegral R θ) (g : R[X]) (e : ℕ)\n    (he : 1 ≤ e) (hgm : (g.map (Ideal.Quotient.mk p)).Monic) (hgi : Irreducible (g.map (Ideal.Quotient.mk p)))\n    (hge : (g.map (Ideal.Quotient.mk p)) ^ e ∣ (minpoly R θ).map (Ideal.Quotient.mk p)) :\n    (Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g})).IsPrime ∧\n      Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ≠ ⊥ ∧\n      p.map (algebraMap R S) ≤ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ e := by\n  exact _root_.Risch.GC.C2.kd_prime p hp0 sorry hθ g e he hgm hgi hge",
     "a stronger, false statement (θ with p dividing the index)"),
    ("dedekind_unif with e ≥ 1",
     "(g h F₁ : R[X]) (e : ℕ) (he : 2 ≤ e)",
     "(g h F₁ : R[X]) (e : ℕ) (he : 1 ≤ e)",
     "a stronger statement than signed off"),
    ("dedekind_unif without coprimality",
     "    (hcop : IsCoprime (g.map (Ideal.Quotient.mk p)) (h.map (Ideal.Quotient.mk p)))\n    (hΦ : minpoly R θ = g ^ e * h + C π * F₁) :\n    aeval θ g ∉ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ 2 ∧\n      aeval θ F₁ ∉ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) := by\n  exact _root_.Risch.GC.C2.dedekind_unif p hp0 hx hθ π hπ g h F₁ e he hgm hgi hcop hΦ",
     "    (hΦ : minpoly R θ = g ^ e * h + C π * F₁) :\n    aeval θ g ∉ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ 2 ∧\n      aeval θ F₁ ∉ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) := by\n  exact _root_.Risch.GC.C2.dedekind_unif p hp0 hx hθ π hπ g h F₁ e he hgm hgi sorry hΦ",
     "a stronger, false statement (h = g)"),
    ("thetaAt_isSome without irreducibility",
     "    (hπ : (CPolynomial.toPoly π).Monic) (hirr : Irreducible (CPolynomial.toPoly π)) :\n    (thetaAt C.n mc π).isSome := by\n  exact _root_.Risch.GC.C2.thetaAt_isSome hmax hspan hπ hirr",
     "    (hπ : (CPolynomial.toPoly π).Monic) :\n    (thetaAt C.n mc π).isSome := by\n  exact _root_.Risch.GC.C2.thetaAt_isSome hmax hspan hπ sorry",
     "a stronger statement than signed off"),
    ("checkFibre_fibreC2 without irreducibility of π",
     "    (hπm : π.leadingCoeff = 1) (hπi : Irreducible (CPolynomial.toPoly π)) :\n    Risch.GC.K.checkFibreK S C B (fibreC2 F S C B mc π) = true := by\n  exact _root_.Risch.GC.C2.checkFibre_fibreC2 F S hB hmax hspan π hπm hπi",
     "    (hπm : π.leadingCoeff = 1) :\n    Risch.GC.K.checkFibreK S C B (fibreC2 F S C B mc π) = true := by\n  exact _root_.Risch.GC.C2.checkFibre_fibreC2 F S hB hmax hspan π hπm sorry",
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
    # ADR 0065 C3 (pinned 2026-12-14, D-C3-3)
    ("checkDeriv_derivC without checkMax",
     "theorem checkDeriv_derivC (hB : checkMax C B mc = true) : checkDeriv C B (derivC C B) = true := by\n  exact _root_.Risch.GC.C3.checkDeriv_derivC hB",
     "theorem checkDeriv_derivC : checkDeriv C B (derivC C B) = true := by\n  exact _root_.Risch.GC.C3.checkDeriv_derivC sorry",
     "a stronger, false statement (an empty basis)"),
    ("squarefree_derivC_E with E² squarefree claimed as E·x",
     "theorem squarefree_derivC_E (hB : checkMax C B mc = true) : Squarefree (CPolynomial.toPoly (derivC C B).E) := by",
     "theorem squarefree_derivC_E (hB : checkMax C B mc = true) :\n    Squarefree (CPolynomial.toPoly (derivC C B).E * Polynomial.X ^ 2) := by",
     "a different, false statement"),
    ("val_deriv without the order hypothesis",
     "    (hz : HeightOneSpectrum.valuation (FF C) P z ≠ 1) (hz0 : z ≠ 0) :\n    HeightOneSpectrum.valuation (FF C) P z′ =\n      HeightOneSpectrum.valuation (FF C) P z *\n        WithZero.coe (Multiplicative.ofAdd (P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ)) := by\n  exact _root_.Risch.GC.C3.val_deriv hn hl P hz hz0",
     "    (hz0 : z ≠ 0) :\n    HeightOneSpectrum.valuation (FF C) P z′ =\n      HeightOneSpectrum.valuation (FF C) P z *\n        WithZero.coe (Multiplicative.ofAdd (P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ)) := by\n  exact _root_.Risch.GC.C3.val_deriv hn hl P sorry hz0",
     "a stronger, false statement (z a unit at P)"),
    ("val_deriv without the curve-validity hypotheses",
     "theorem val_deriv (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (P : HeightOneSpectrum (Risch.GC.K.OC C)) {z : FF C}\n    (hz : HeightOneSpectrum.valuation (FF C) P z ≠ 1) (hz0 : z ≠ 0) :\n    HeightOneSpectrum.valuation (FF C) P z′ =\n      HeightOneSpectrum.valuation (FF C) P z *\n        WithZero.coe (Multiplicative.ofAdd (P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ)) := by\n  exact _root_.Risch.GC.C3.val_deriv hn hl P hz hz0",
     "theorem val_deriv (P : HeightOneSpectrum (Risch.GC.K.OC C)) {z : FF C}\n    (hz : HeightOneSpectrum.valuation (FF C) P z ≠ 1) (hz0 : z ≠ 0) :\n    HeightOneSpectrum.valuation (FF C) P z′ =\n      HeightOneSpectrum.valuation (FF C) P z *\n        WithZero.coe (Multiplicative.ofAdd (P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ)) := by\n  exact _root_.Risch.GC.C3.val_deriv sorry sorry P hz hz0",
     "a stronger statement than the v2 text"),
    ("val_deriv with the exponent negated",
     "        WithZero.coe (Multiplicative.ofAdd (P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ)) := by",
     "        WithZero.coe (Multiplicative.ofAdd (-(P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ))) := by",
     "a different, false statement"),
    ("dvd_of_trager_C without k ≥ 1",
     "    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by\n  exact _root_.Risch.GC.C3.dvd_of_trager_C hB Bv U V T E hV0 hVsq hUV hTE M hM k hk hZ",
     "    (k : ℕ) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by\n  exact _root_.Risch.GC.C3.dvd_of_trager_C hB Bv U V T E hV0 hVsq hUV hTE M hM k sorry hZ",
     "a stronger, false statement (k = 0)"),
    ("dvd_of_trager_C without the derivative-matrix identity",
     "    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)\n    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by\n  exact _root_.Risch.GC.C3.dvd_of_trager_C hB Bv U V T E hV0 hVsq hUV hTE M hM k hk hZ",
     "    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by\n  exact _root_.Risch.GC.C3.dvd_of_trager_C hB Bv U V T E hV0 hVsq hUV hTE M sorry k hk hZ",
     "a stronger, false statement (M arbitrary)"),
    ("dvd_of_trager_C without V squarefree",
     "theorem dvd_of_trager_C (hB : checkMax C B mc = true) (Bv : Fin C.n → ℚ[X]) (U V T E : ℚ[X]) (hV0 : V ≠ 0)\n    (hVsq : IsCoprime V (derivative V)) (hUV : IsCoprime U V) (hTE : T * E = U * V)\n    (M : Fin C.n → Fin C.n → ℚ[X])\n    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)\n    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by\n  exact _root_.Risch.GC.C3.dvd_of_trager_C hB Bv U V T E hV0 hVsq hUV hTE M hM k hk hZ",
     "theorem dvd_of_trager_C (hB : checkMax C B mc = true) (Bv : Fin C.n → ℚ[X]) (U V T E : ℚ[X]) (hV0 : V ≠ 0)\n    (hUV : IsCoprime U V) (hTE : T * E = U * V)\n    (M : Fin C.n → Fin C.n → ℚ[X])\n    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)\n    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by\n  exact _root_.Risch.GC.C3.dvd_of_trager_C hB Bv U V T E hV0 sorry hUV hTE M hM k hk hZ",
     "a stronger statement than signed off"),
    ("det_coprime_C without U coprime to V",
     "theorem det_coprime_C (hB : checkMax C B mc = true) (U V T E : ℚ[X]) (hV0 : V ≠ 0)\n    (hVsq : IsCoprime V (derivative V)) (hUV : IsCoprime U V) (hTE : T * E = U * V)\n    (M : Fin C.n → Fin C.n → ℚ[X])\n    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)\n    (k : ℕ) (hk : 1 ≤ k) : IsCoprime (Risch.AlgC.M4.P3.trMat U V T M k).det V := by\n  exact _root_.Risch.GC.C3.det_coprime_C hB U V T E hV0 hVsq hUV hTE M hM k hk",
     "theorem det_coprime_C (hB : checkMax C B mc = true) (U V T E : ℚ[X]) (hV0 : V ≠ 0)\n    (hVsq : IsCoprime V (derivative V)) (hTE : T * E = U * V)\n    (M : Fin C.n → Fin C.n → ℚ[X])\n    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)\n    (k : ℕ) (hk : 1 ≤ k) : IsCoprime (Risch.AlgC.M4.P3.trMat U V T M k).det V := by\n  exact _root_.Risch.GC.C3.det_coprime_C hB U V T E hV0 hVsq sorry hTE M hM k hk",
     "a stronger, false statement (U = V)"),
    ("checkHerm_hermC without g.d ≠ 0",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :\n    checkHerm C B (derivC C B) g (hermC C B g) = true := by\n  exact _root_.Risch.GC.C3.checkHerm_hermC hB g hg",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) :\n    checkHerm C B (derivC C B) g (hermC C B g) = true := by\n  exact _root_.Risch.GC.C3.checkHerm_hermC hB g sorry",
     "a stronger, false statement (checkHerm requires g.d ≠ 0)"),
    ("checkHerm_hermC without checkMax",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :\n    checkHerm C B (derivC C B) g (hermC C B g) = true := by\n  exact _root_.Risch.GC.C3.checkHerm_hermC hB g hg",
     "theorem checkHerm_hermC (g : BElt) (hg : g.d ≠ 0) :\n    checkHerm C B (derivC C B) g (hermC C B g) = true := by\n  exact _root_.Risch.GC.C3.checkHerm_hermC sorry g hg",
     "a stronger statement than signed off"),
    ("checkHerm_hermC with g explicit-to-implicit",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) (hg",
     "theorem checkHerm_hermC (hB : checkMax C B mc = true) {g : BElt} (hg",
     "a binder kind (only #same_binders catches it)"),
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
