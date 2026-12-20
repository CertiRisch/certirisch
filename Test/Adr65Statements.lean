import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65_statements.py`. Docstrings are not compared.
-/

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"


namespace Adr65Check

open Risch.GC CompPoly Risch.GC.R2

section K
variable {K : Type} [Field K] [DecidableEq K]

-- round2_total (§11.7, T1–T6): proposed for sign-off
theorem round2_total [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hd : discOf C (powBasis C.n) ≠ 0) : ∃ B c, finite C = some (B, c) ∧ checkMax C B c = true := by
  exact _root_.Risch.GC.R2.round2_total hn hl hd

example : type_of% @round2_total = type_of% @_root_.Risch.GC.R2.round2_total := rfl
#same_binders round2_total _root_.Risch.GC.R2.round2_total

-- round2_total_at (§11.7, T7): proposed for sign-off
theorem round2_total_at [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hd : discOf C.atInf (powBasis C.n) ≠ 0) :
    ∃ B c, atInfinity C = some (B, c) ∧ checkMaxAt C.atInf B c = true := by
  exact _root_.Risch.GC.R2.round2_total_at hn hl hd

example : type_of% @round2_total_at = type_of% @_root_.Risch.GC.R2.round2_total_at := rfl
#same_binders round2_total_at _root_.Risch.GC.R2.round2_total_at

-- checkConstants_sound (§11.5, refusal row): proposed for sign-off
theorem checkConstants_sound (C : Curve K) (c : List (CPolynomial K)) (m : CPolynomial K) (h : checkConstants C c m = true) :
    ¬ AbsIrr C := by
  exact _root_.Risch.GC.R2.checkConstants_sound C c m h

example : type_of% @checkConstants_sound = type_of% @_root_.Risch.GC.R2.checkConstants_sound := rfl
#same_binders checkConstants_sound _root_.Risch.GC.R2.checkConstants_sound

-- accept_sound (§11.5, acceptance row): proposed for sign-off
theorem accept_sound [CharZero K] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (δ : List ℤ) (h : AC.checkAccept C B mc Bi mci δ = true) : AbsIrr C := by
  exact _root_.Risch.GC.AC.accept_sound C B mc Bi mci δ h

example : type_of% @accept_sound = type_of% @_root_.Risch.GC.AC.accept_sound := rfl
#same_binders accept_sound _root_.Risch.GC.AC.accept_sound

-- span_eq_integralClosure_red (L2, D-C1-3): proposed for sign-off
theorem span_eq_integralClosure_red (C : Curve K) (B : OrderBasis K) (c : MaxCert K)
    (h : checkMax C B c = true) :
    B.spanR C = (integralClosure (Polynomial K) (FF C)).toSubmodule := by
  exact _root_.Risch.GC.KR.span_eq_integralClosure_red C B c h

example : type_of% @span_eq_integralClosure_red = type_of% @_root_.Risch.GC.KR.span_eq_integralClosure_red := rfl
#same_binders span_eq_integralClosure_red _root_.Risch.GC.KR.span_eq_integralClosure_red

-- discOf_powBasis_ne_zero (T9's Step 0): proposed for sign-off
theorem discOf_powBasis_ne_zero {C : Curve K} [CharZero K] (hA : AbsIrr C) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) : discOf C (powBasis C.n) ≠ 0 := by
  exact _root_.Risch.GC.R2.discOf_powBasis_ne_zero hA hn hl

example : type_of% @discOf_powBasis_ne_zero = type_of% @_root_.Risch.GC.R2.discOf_powBasis_ne_zero := rfl
#same_binders discOf_powBasis_ne_zero _root_.Risch.GC.R2.discOf_powBasis_ne_zero

end K

section L1
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L] (φ : K →+* L)

-- checkMax_map (L1): proposed for sign-off
theorem checkMax_map (C : Curve K) (B : OrderBasis K) (c : MaxCert K) :
    checkMax (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ c) = checkMax C B c := by
  exact _root_.Risch.GC.CM.checkMax_map φ C B c

example : type_of% @checkMax_map = type_of% @_root_.Risch.GC.CM.checkMax_map := rfl
#same_binders checkMax_map _root_.Risch.GC.CM.checkMax_map

-- checkMaxAt_atInf_map (L1 at infinity): proposed for sign-off
theorem checkMaxAt_atInf_map (C : Curve K) (B : OrderBasis K) (c : MaxCert K) :
    checkMaxAt (CM.mapC φ C).atInf (CM.mapB φ B) (CM.mapMC φ c) = checkMaxAt C.atInf B c := by
  exact _root_.Risch.GC.CM.checkMaxAt_atInf_map φ C B c

example : type_of% @checkMaxAt_atInf_map = type_of% @_root_.Risch.GC.CM.checkMaxAt_atInf_map := rfl
#same_binders checkMaxAt_atInf_map _root_.Risch.GC.CM.checkMaxAt_atInf_map

end L1

section T9
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

-- absIrrDecide_complete (§11.4 T9; pinned before C1's gate, the lead's condition of 2026-12-13)
theorem absIrrDecide_complete {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (hA : AbsIrr C) :
    ∃ B mc Bi mci δ, absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true := by
  exact _root_.Risch.GC.R2.absIrrDecide_complete hn hl hA

example : type_of% @absIrrDecide_complete = type_of% @_root_.Risch.GC.R2.absIrrDecide_complete := rfl
#same_binders absIrrDecide_complete _root_.Risch.GC.R2.absIrrDecide_complete

end T9

/-! ## ADR 0065 C2 (amendment A), pinned before the merge of its statement check (the lead, 2026-12-14)

A-S1, A-S2 (v2, abstract form), A-S3 (v2), A-S6 (v2), A-S5 (`thetaAt_isSome`), the finite-fibre producer's totality
(`checkFibre_fibreC2`) and C2's totality over `ℚ` (`supportC2_total`, P5′–P6′).

**Limitation (universes).** The four abstract lemmas (A-S1, A-S2, A-S3, A-S6) are stated in the repository for
`R S : Type*` (universe-polymorphic). Here they are restated with `R S : Type` and compared with the repository's
constants instantiated at universe 0 (`.{0, 0}`). A change that only narrows or widens their universe generality is
therefore **not** caught by this file; every other change to their hypotheses, conclusions or binders is. (Recorded at
the lead's request, 2026-12-14.) -/

section C2Abs
open Polynomial
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

-- A-S1 (§12.7.4 v2)
theorem det_smul_mem_adjoin {n : ℕ} (b : Module.Basis (Fin n) R S) (θ : S) (s : S) :
    b.det (fun i : Fin n => θ ^ (i : ℕ)) • s ∈ Algebra.adjoin R {θ} := by
  exact _root_.Risch.GC.C2.det_smul_mem_adjoin b θ s

example : type_of% @det_smul_mem_adjoin = type_of% @_root_.Risch.GC.C2.det_smul_mem_adjoin.{0, 0} := rfl
#same_binders det_smul_mem_adjoin _root_.Risch.GC.C2.det_smul_mem_adjoin

-- A-S2 (§12.7.4 v2)
theorem conductor_sup_eq_top {n : ℕ} (b : Module.Basis (Fin n) R S) (θ : S) (p : Ideal R) [hp : p.IsMaximal]
    (hd : b.det (fun i : Fin n => θ ^ (i : ℕ)) ∉ p) :
    (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤ := by
  exact _root_.Risch.GC.C2.conductor_sup_eq_top b θ p hd

example : type_of% @conductor_sup_eq_top = type_of% @_root_.Risch.GC.C2.conductor_sup_eq_top.{0, 0} := rfl
#same_binders conductor_sup_eq_top _root_.Risch.GC.C2.conductor_sup_eq_top

variable [IsDomain R] [IsIntegrallyClosed R] [IsDedekindDomain S] [Module.IsTorsionFree R S]

-- A-S3 (§12.7.4 v2)
theorem kd_prime (p : Ideal R) [hp : p.IsMaximal] (hp0 : p ≠ ⊥) {θ : S}
    (hx : (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤) (hθ : IsIntegral R θ) (g : R[X]) (e : ℕ)
    (he : 1 ≤ e) (hgm : (g.map (Ideal.Quotient.mk p)).Monic) (hgi : Irreducible (g.map (Ideal.Quotient.mk p)))
    (hge : (g.map (Ideal.Quotient.mk p)) ^ e ∣ (minpoly R θ).map (Ideal.Quotient.mk p)) :
    (Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g})).IsPrime ∧
      Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ≠ ⊥ ∧
      p.map (algebraMap R S) ≤ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ e := by
  exact _root_.Risch.GC.C2.kd_prime p hp0 hx hθ g e he hgm hgi hge

example : type_of% @kd_prime = type_of% @_root_.Risch.GC.C2.kd_prime.{0, 0} := rfl
#same_binders kd_prime _root_.Risch.GC.C2.kd_prime

-- A-S6 (§12.7.4 v2)
theorem dedekind_unif (p : Ideal R) [hp : p.IsMaximal] (hp0 : p ≠ ⊥) {θ : S}
    (hx : (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤) (hθ : IsIntegral R θ) (π : R)
    (hπ : p = Ideal.span {π}) (g h F₁ : R[X]) (e : ℕ) (he : 2 ≤ e)
    (hgm : (g.map (Ideal.Quotient.mk p)).Monic) (hgi : Irreducible (g.map (Ideal.Quotient.mk p)))
    (hcop : IsCoprime (g.map (Ideal.Quotient.mk p)) (h.map (Ideal.Quotient.mk p)))
    (hΦ : minpoly R θ = g ^ e * h + C π * F₁) :
    aeval θ g ∉ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ 2 ∧
      aeval θ F₁ ∉ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) := by
  exact _root_.Risch.GC.C2.dedekind_unif p hp0 hx hθ π hπ g h F₁ e he hgm hgi hcop hΦ

example : type_of% @dedekind_unif = type_of% @_root_.Risch.GC.C2.dedekind_unif.{0, 0} := rfl
#same_binders dedekind_unif _root_.Risch.GC.C2.dedekind_unif

end C2Abs

section C2K
open Risch.GC.C2
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

-- A-S5 (§12.7.4)
theorem thetaAt_isSome (hmax : Risch.GC.K.BasisFacts C B mc)
    (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) {π : Risch.Poly K}
    (hπ : (CPolynomial.toPoly π).Monic) (hirr : Irreducible (CPolynomial.toPoly π)) :
    (thetaAt C.n mc π).isSome := by
  exact _root_.Risch.GC.C2.thetaAt_isSome hmax hspan hπ hirr

example : type_of% @thetaAt_isSome = type_of% @_root_.Risch.GC.C2.thetaAt_isSome := rfl
#same_binders thetaAt_isSome _root_.Risch.GC.C2.thetaAt_isSome

end C2K

section C2Q
open Risch.GC.C2
open Risch.AlgC (IrrCertSystem FactorDeliverable)
variable {W : Type} [Inhabited W]

-- P3′–P4′ assembled: the finite-fibre producer always passes `checkFibreK` (§12.8 progress 5)
theorem checkFibre_fibreC2 (F : FactorDeliverable) (S : IrrCertSystem ℚ W) {C : Curve ℚ}
    [Fact (Irreducible C.toPolyK)] {B : OrderBasis ℚ} {mc : MaxCert ℚ} (hB : checkMax C B mc = true)
    (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) (π : Risch.GC.PQ)
    (hπm : π.leadingCoeff = 1) (hπi : Irreducible (CPolynomial.toPoly π)) :
    Risch.GC.K.checkFibreK S C B (fibreC2 F S C B mc π) = true := by
  exact _root_.Risch.GC.C2.checkFibre_fibreC2 F S hB hmax hspan π hπm hπi

example : type_of% @checkFibre_fibreC2 = type_of% @_root_.Risch.GC.C2.checkFibre_fibreC2 := rfl
#same_binders checkFibre_fibreC2 _root_.Risch.GC.C2.checkFibre_fibreC2

-- P5′–P6′: C2's totality over `ℚ` (§12.8 progress 5; scope: `ℚ` only, known-debt 47)
theorem supportC2_total (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ)
    [hC : Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) :
    ∃ B mc Bi mci s, supportC2 F S C = some (B, mc, Bi, mci, s) ∧
      Risch.GC.K.checkSuppK S C B mc Bi mci s = true := by
  exact _root_.Risch.GC.C2.supportC2_total F S C hn hl

example : type_of% @supportC2_total = type_of% @_root_.Risch.GC.C2.supportC2_total := rfl
#same_binders supportC2_total _root_.Risch.GC.C2.supportC2_total

end C2Q

/-! ## ADR 0065 C3 (Hermite on the integral basis), pinned before C3's gate (the lead, 2026-12-14; D-C3-3)

C3-S1, S2, S4, S5, S6 as signed off (§14.4), and C3-S3 v2 (§14.8: with the curve-validity hypotheses `hn`, `hl`). -/

section C3
open Polynomial Risch.GCInt Risch.GC.C3 IsDedekindDomain
open scoped Differential Risch

/-- GI-D6's local instance (ADR 0032): `FF C` carries the extension of `d/dx`. -/
local instance instFactMonicPin (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

-- C3-S1
theorem checkDeriv_derivC (hB : checkMax C B mc = true) : checkDeriv C B (derivC C B) = true := by
  exact _root_.Risch.GC.C3.checkDeriv_derivC hB

example : type_of% @checkDeriv_derivC = type_of% @_root_.Risch.GC.C3.checkDeriv_derivC := rfl
#same_binders checkDeriv_derivC _root_.Risch.GC.C3.checkDeriv_derivC

-- C3-S2 (Trager, Lemma [1])
theorem squarefree_derivC_E (hB : checkMax C B mc = true) : Squarefree (CPolynomial.toPoly (derivC C B).E) := by
  exact _root_.Risch.GC.C3.squarefree_derivC_E hB

example : type_of% @squarefree_derivC_E = type_of% @_root_.Risch.GC.C3.squarefree_derivC_E := rfl
#same_binders squarefree_derivC_E _root_.Risch.GC.C3.squarefree_derivC_E

-- C3-S3 v2 (Trager, Lemma [2]; §14.8)
theorem val_deriv (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (P : HeightOneSpectrum (Risch.GC.K.OC C)) {z : FF C}
    (hz : HeightOneSpectrum.valuation (FF C) P z ≠ 1) (hz0 : z ≠ 0) :
    HeightOneSpectrum.valuation (FF C) P z′ =
      HeightOneSpectrum.valuation (FF C) P z *
        WithZero.coe (Multiplicative.ofAdd (P.asIdeal.ramificationIdx (Polynomial ℚ) : ℤ)) := by
  exact _root_.Risch.GC.C3.val_deriv hn hl P hz hz0

example : type_of% @val_deriv = type_of% @_root_.Risch.GC.C3.val_deriv := rfl
#same_binders val_deriv _root_.Risch.GC.C3.val_deriv

-- C3-S4 (Trager, pp. 46–47)
theorem dvd_of_trager_C (hB : checkMax C B mc = true) (Bv : Fin C.n → ℚ[X]) (U V T E : ℚ[X]) (hV0 : V ≠ 0)
    (hVsq : IsCoprime V (derivative V)) (hUV : IsCoprime U V) (hTE : T * E = U * V)
    (M : Fin C.n → Fin C.n → ℚ[X])
    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)
    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by
  exact _root_.Risch.GC.C3.dvd_of_trager_C hB Bv U V T E hV0 hVsq hUV hTE M hM k hk hZ

example : type_of% @dvd_of_trager_C = type_of% @_root_.Risch.GC.C3.dvd_of_trager_C := rfl
#same_binders dvd_of_trager_C _root_.Risch.GC.C3.dvd_of_trager_C

-- C3-S5 (Trager, p. 48)
theorem det_coprime_C (hB : checkMax C B mc = true) (U V T E : ℚ[X]) (hV0 : V ≠ 0)
    (hVsq : IsCoprime V (derivative V)) (hUV : IsCoprime U V) (hTE : T * E = U * V)
    (M : Fin C.n → Fin C.n → ℚ[X])
    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)
    (k : ℕ) (hk : 1 ≤ k) : IsCoprime (Risch.AlgC.M4.P3.trMat U V T M k).det V := by
  exact _root_.Risch.GC.C3.det_coprime_C hB U V T E hV0 hVsq hUV hTE M hM k hk

example : type_of% @det_coprime_C = type_of% @_root_.Risch.GC.C3.det_coprime_C := rfl
#same_binders det_coprime_C _root_.Risch.GC.C3.det_coprime_C

-- C3-S6 (C3's totality)
theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C B (derivC C B) g (hermC C B g) = true := by
  exact _root_.Risch.GC.C3.checkHerm_hermC hB g hg

example : type_of% @checkHerm_hermC = type_of% @_root_.Risch.GC.C3.checkHerm_hermC := rfl
#same_binders checkHerm_hermC _root_.Risch.GC.C3.checkHerm_hermC

end C3

/-! ## ADR 0065 C4a (residues), pinned before C4a's gate (the lead, 2026-12-14)

C4-S1, S2 as v2 (`hVm`, §15.10), S3 finite and at infinity (§15.5), S4 and S5 as v3 (`hVm`; `hn`, `hl`; §15.11), S6 as
signed off (§15.11), and `hermC_V`, the C3 → C4 link the monic-`V` sign-off asks for. -/

section C4
open Polynomial Risch.GCInt Risch.GC.C2 Risch.GC.C3 Risch.GC.C4 IsDedekindDomain Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

-- C4-S1 v2 (Trager p. 57; the `e_P` factor)
theorem readFin_root (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) (π : PQ)
    (hπ : π ∈ (Risch.AlgC.factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) :
    ∃ v, readFinC C B R (ofK w) = some v ∧
      evalMod w.μ (resFinC C.n mc R) (nred w.μ (pC (1 / (w.e : ℚ)) * v)) = 0 := by
  exact _root_.Risch.GC.C4.readFin_root C B mc hB R hR hVm π hπ w hw

example : type_of% @readFin_root = type_of% @_root_.Risch.GC.C4.readFin_root := rfl
#same_binders readFin_root _root_.Risch.GC.C4.readFin_root

-- C4-S2 v2 (the converse)
theorem root_readFin (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic)
    (z : AlgebraicClosure ℚ) (hz : Polynomial.aeval z (CPolynomial.toPoly (resFinC C.n mc R)) = 0) :
    ∃ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∃ w ∈ (fibreC2 F S C B mc π).places, ∃ v,
      readFinC C B R (ofK w) = some v ∧
      ∃ σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* AlgebraicClosure ℚ,
        σ (AdjoinRoot.mk _ (CPolynomial.toPoly (nred w.μ (pC (1 / (w.e : ℚ)) * v)))) = z := by
  exact _root_.Risch.GC.C4.root_readFin C B mc hB R hR hVm z hz

example : type_of% @root_readFin = type_of% @_root_.Risch.GC.C4.root_readFin := rfl
#same_binders root_readFin _root_.Risch.GC.C4.root_readFin

-- C4-S3 (the reading is the residue), finite
theorem readFin_eq_res (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (π : PQ) (hπ : π ∈ (Risch.AlgC.factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) [Fact (Irreducible (CPolynomial.toPoly w.μ))] (v : PQ)
    (hv : readFinC C B R (ofK w) = some v)
    (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε) :
    (ε (BElt.val C B R) * HahnSeries.ofPowerSeries ℤ _
      (PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly (pC (w.e : ℚ) * w.c))) * PowerSeries.X ^ (w.e - 1))).coeff (-1) =
      AdjoinRoot.mk _ (CPolynomial.toPoly v) := by
  exact _root_.Risch.GC.C4.readFin_eq_res C B mc hB R hR π hπ w hw v hv ε hε

example : type_of% @readFin_eq_res = type_of% @_root_.Risch.GC.C4.readFin_eq_res := rfl
#same_binders readFin_eq_res _root_.Risch.GC.C4.readFin_eq_res

-- C4-S3 at infinity
theorem readInf_eq_res (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMax C.atInf Bi mci = true) (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C.atInf Bi mci pX).places) [Fact (Irreducible (CPolynomial.toPoly w.μ))] (v : PQ)
    (hv : readInfC C B R (ofK w) = some v)
    (ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)))
    (hε : Risch.GC.K.IsExpansion C.atInf w (RingEquiv.refl _) ε) :
    res (ε (phiInf C (vecL B C R.c / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly R.d))) *
      ld (HahnSeries.single (w.e : ℤ) (ev w.μ w.c))⁻¹) = AdjoinRoot.mk _ (CPolynomial.toPoly v) := by
  exact _root_.Risch.GC.C4.readInf_eq_res C B mc hB Bi mci hBi hn R hd w hw v hv ε hε

example : type_of% @readInf_eq_res = type_of% @_root_.Risch.GC.C4.readInf_eq_res := rfl
#same_binders readInf_eq_res _root_.Risch.GC.C4.readInf_eq_res

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

-- the C3 → C4 link: `hermC`'s `V` is monic and squarefree
theorem hermC_V (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :
    (tp (hermC C B g).r.d).Monic ∧
      IsCoprime (tp (hermC C B g).r.d) (derivative (tp (hermC C B g).r.d)) := by
  exact _root_.Risch.GC.C4.hermC_V hB g hg

example : type_of% @hermC_V = type_of% @_root_.Risch.GC.C4.hermC_V := rfl
#same_binders hermC_V _root_.Risch.GC.C4.hermC_V

-- C4-S4 v3
theorem resZeroC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :
    resZeroC C B mc R = true ↔
      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        readFinC C B R (ofK w) = some 0) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by
  exact _root_.Risch.GC.C4.resZeroC_iff hB hn hl R hR hVm

example : type_of% @resZeroC_iff = type_of% @_root_.Risch.GC.C4.resZeroC_iff := rfl
#same_binders resZeroC_iff _root_.Risch.GC.C4.resZeroC_iff

-- C4-S5 v3
theorem resRatC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :
    resRatC C B mc R = true ↔
      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        ∃ q : ℚ, readFinC C B R (ofK w) = some (pC q)) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, ∃ q : ℚ, readInfC C B R (ofK w) = some (pC q) := by
  exact _root_.Risch.GC.C4.resRatC_iff hB hn hl R hR hVm

example : type_of% @resRatC_iff = type_of% @_root_.Risch.GC.C4.resRatC_iff := rfl
#same_binders resRatC_iff _root_.Risch.GC.C4.resRatC_iff

-- C4-S6 (the residue divisor, algebraic)
theorem resDivC_spec (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d))) (hVm : (tp R.d).Monic)
    (hrat : resRatC C B mc R = true) :
    ∃ m s mD Bi mci, resDivC C B mc R = some (m, s, mD) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      s.fins = (Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1) ∧
      s.inf = fibreC2 F S C.atInf Bi mci pX ∧
      1 ≤ m ∧ Risch.GC.K.checkSuppK S C B mc Bi mci s = true ∧ Risch.GC.K.checkMults s mD = true ∧
      (∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)),
        Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal →
          ∃ q : ℚ, readFinC C B R (ofK s.fins[k].places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inl v) : ℚ) = m * q) ∧
      (∀ i (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C),
        Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal →
          ∃ q : ℚ, readInfC C B R (ofK s.inf.places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inr w) : ℚ) = m * q) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
        algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal →
          ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
            Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal) := by
  exact _root_.Risch.GC.C4.resDivC_spec hB hn hl R hR hVm hrat

example : type_of% @resDivC_spec = type_of% @_root_.Risch.GC.C4.resDivC_spec := rfl
#same_binders resDivC_spec _root_.Risch.GC.C4.resDivC_spec

-- `hBs_of_run` (new, §28.27 (A), signed off with the two-pair amendment, lead 2026-12-19): the run discharges
-- C6c-4b's `hBs` (the support pair's `checkMaxAt`)
theorem hBs_of_run (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (g : BElt)
    (hg : g.d ≠ 0) (hrat : resRatC C B mc (hermC C B g).r = true) :
    ∃ Bs mcs, Risch.GC.R2.finite C.atInf = some (Bs, mcs) ∧ checkMaxAt C.atInf Bs mcs = true := by
  exact _root_.Risch.GC.C4.hBs_of_run hB hn hl g hg hrat

example : type_of% @hBs_of_run = type_of% @_root_.Risch.GC.C4.hBs_of_run := rfl
#same_binders hBs_of_run _root_.Risch.GC.C4.hBs_of_run

end C4

/-! ## ADR 0065 C4b (the residue-free path), pinned before C4b's gate (the lead, 2026-12-14)

C4b-S1, S2, S3 as signed off (§16.4, §16.9). -/

section C4b
open Polynomial Risch.GCInt Risch.GC.C3 Risch.GC.C4b
open scoped Differential Risch

/-- GI-D6's local instance (ADR 0032): `FF C` carries the extension of `d/dx`. -/
local instance instFactMonicPinB (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis}

-- C4b-S1 (soundness)
theorem sysC_sound {mc : MaxCert} {δ : List ℤ} (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0)
    (cs : List ℚ) (h : (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) :
    (algPartC C B (sysC C.n (derivC C B) (hermC C B g).r δ).2 cs)′ = BElt.val C B (hermC C B g).r := by
  exact _root_.Risch.GC.C4b.sysC_sound hB g hg cs h

example : type_of% @sysC_sound = type_of% @_root_.Risch.GC.C4b.sysC_sound := rfl
#same_binders sysC_sound _root_.Risch.GC.C4b.sysC_sound

-- C4b-S2 (the bound; Trager's Lemmas [2] and [3], thesis pp. 46–49)
theorem algPart_of_deriv {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) (w : FF C) (hw : w′ = BElt.val C B (hermC C B g).r) :
    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧
      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by
  exact _root_.Risch.GC.C4b.algPart_of_deriv hA hn hl g hg w hw

example : type_of% @algPart_of_deriv = type_of% @_root_.Risch.GC.C4b.algPart_of_deriv := rfl
#same_binders algPart_of_deriv _root_.Risch.GC.C4b.algPart_of_deriv

-- C4b-S3 (the decision)
theorem sysC_iff {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) :
    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) ↔
      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by
  exact _root_.Risch.GC.C4b.sysC_iff hA hn hl g hg

example : type_of% @sysC_iff = type_of% @_root_.Risch.GC.C4b.sysC_iff := rfl
#same_binders sysC_iff _root_.Risch.GC.C4b.sysC_iff

end C4b

/-! ## ADR 0065 C5a (good reduction and the prime search), pinned before C5a's gate

C5a-S1, S2, S3 as signed off (§17.5, §17.9), verbatim from the frozen draft (`draft-v1-frozen/Draft.lean`, sha256
`2b2c475b…`). -/

section C5a
open Risch.GC.C5

-- C5a-S1 (good reduction: absolutely irreducible, and the reduced basis is the normalization)
theorem goodRedC_sound (q : ℕ) [Fact q.Prime] (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ)
    (mci : MaxCert ℚ) (δ : List ℤ) (h : goodRedC q C B mc Bi mci δ = true) :
    ∃ C' B' mc', redC q C = some C' ∧ redB q B = some B' ∧ redMC q mc = some mc' ∧
      Irreducible (C'.toPoly.map (Polynomial.mapRingHom (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))))) ∧
      B'.spanR C' = (integralClosure (Polynomial (ZMod q)) (FF C')).toSubmodule := by
  exact _root_.Risch.GC.C5.goodRedC_sound q C B mc Bi mci δ h

example : type_of% @goodRedC_sound = type_of% @_root_.Risch.GC.C5.goodRedC_sound := rfl
#same_binders goodRedC_sound _root_.Risch.GC.C5.goodRedC_sound

-- C5a-S2 (G1, the reduction case: reduction is good outside `badBound`)
theorem goodRedC_of_not_dvd (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ)
    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (q : ℕ) [Fact q.Prime]
    (hq : ¬ q ∣ badBound C B mc Bi mci) : goodRedC q C B mc Bi mci δ = true := by
  exact _root_.Risch.GC.C5.goodRedC_of_not_dvd C B mc Bi mci δ hA q hq

example : type_of% @goodRedC_of_not_dvd = type_of% @_root_.Risch.GC.C5.goodRedC_of_not_dvd := rfl
#same_binders goodRedC_of_not_dvd _root_.Risch.GC.C5.goodRedC_of_not_dvd

-- C5a-S3 (the prime search is total and sound)
theorem primeSearchC_spec (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ)
    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ q, primeSearchC C B mc Bi mci δ = some q ∧ ∃ hq : q.Prime, q ≠ 2 ∧
      (haveI : Fact q.Prime := ⟨hq⟩; goodRedC q C B mc Bi mci δ = true) := by
  exact _root_.Risch.GC.C5.primeSearchC_spec C B mc Bi mci δ hA

example : type_of% @primeSearchC_spec = type_of% @_root_.Risch.GC.C5.primeSearchC_spec := rfl
#same_binders primeSearchC_spec _root_.Risch.GC.C5.primeSearchC_spec

end C5a

/-! ## ADR 0065 C5b (Theorem CK′), pinned before C5b-3's gate

C5b-T1 as signed off (§18.8, D-C5b-1), verbatim from the frozen draft (`draft-v1-frozen/Draft.lean`, sha256
`90e89ad6…`); and the bodies of D1–D7, which T1's text names (a drift in a body changes T1's meaning without changing its
type), each checked by `rfl` against the draft's text. -/

section C5b
open Risch Risch.GC.C5b CompPoly Polynomial IsDedekindDomain
open Risch.GC.K (DegOnePrime pIntK leftInvPK)
open Risch.AlgC.M4 (CheckI normCoord xOC resPoly)

local notation "tp" => CPolynomial.toPoly

-- C5b-T1 (Theorem CK′ over ℚ)
theorem ckPrime (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)
    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discB C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by
  exact _root_.Risch.GC.C5b.ckPrime C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO
    hθO η hsep hix hiθ hDA L hL N hN

example : type_of% @ckPrime = type_of% @_root_.Risch.GC.C5b.ckPrime := rfl
#same_binders ckPrime _root_.Risch.GC.C5b.ckPrime

-- C5b-D1 `discB`
example : @discB = fun (n : ℕ) (mc : MaxCert ℚ) => mdet (Risch.GC.C5.trM mc n) n := rfl

-- C5b-D2 `checkPtA`
example : @checkPtA = fun (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) =>
    a.length == n && a.getD 0 0 == 1 &&
    (List.range n).all fun i => (List.range n).all fun j =>
      a.getD i 0 * a.getD j 0 == ((List.range n).map fun k => (m3 mc i j k).eval xA * a.getD k 0).sum := rfl

-- C5b-D3 `IsPlaceA`
example : @IsPlaceA = fun (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (B : OrderBasis ℚ)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (xA : ℚ) (a : List ℚ) =>
    algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal ∧
      ∀ (i : Fin C.n) (z : Risch.GC.K.OC C), (z : FF C) = B.elemR C i - algebraMap ℚ (FF C) (a.getD i 0) →
        z ∈ v.asIdeal := rfl

-- C5b-D4 `checkTube` (with `fibMul`, `fibE`)
example : @fibMul = fun (R : DegOnePrime ℚ) (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (u v : List (ZMod R.p)) =>
    (List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
      u.getD i 0 * v.getD j 0 * R.res ((m3 mc i j k).eval xA)).sum := rfl
example : @fibE = fun (R : DegOnePrime ℚ) (n : ℕ) (i : ℕ) =>
    ((List.range n).map fun k => if k = i then 1 else 0 : List (ZMod R.p)) := rfl
example : @checkTube = fun (R : DegOnePrime ℚ) (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (ε : List (ZMod R.p)) =>
    ε.length == n && ε.any (· != 0) && fibMul R n mc xA ε ε == ε &&
    (List.range n).all fun i => fibMul R n mc xA (fibE R n i) ε == ε.map (R.res (a.getD i 0) * ·) := rfl

-- C5b-D5 `checkSep` (with `thetaA`)
example : @thetaA = fun (n : ℕ) (xA : ℚ) (θ : List (Poly ℚ)) (a : List ℚ) =>
    ((List.range n).map fun i => (lget θ i).eval xA * a.getD i 0).sum := rfl
example : @checkSep = fun (R : DegOnePrime ℚ) (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (ε : List (ZMod R.p))
    (θ : List (Poly ℚ)) (η : List (ZMod R.p)) =>
    θ.length == n && θ.all (fun t => (List.range (t.natDegree + 1)).all fun j => pIntK R (t.coeff j)) &&
    fibMul R n mc xA ((List.range n).map fun i => R.res ((lget θ i).eval xA) -
      if i = 0 then R.res (thetaA n xA θ a) else 0) η ==
      (List.range n).map fun i => (if i = 0 then 1 else 0) - ε.getD i 0 := rfl

-- C5b-D6 `holoIdxC`
example : @holoIdxC = fun (n : ℕ) (δ : List ℤ) =>
    (List.range n).flatMap fun i => if i = 0 then [] else (List.range (δ.getD i 0 - 1).toNat).map fun a => (i, a) := rfl

-- C5b-D7 `taylorC` (with `atA`, `branchC`)
example : @atA = fun (xA : ℚ) (c : Polynomial ℚ) =>
    c.eval₂ PowerSeries.C (PowerSeries.C xA + PowerSeries.X) := rfl
open Classical in
example : @branchC = fun (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) =>
    if h : ∃ W : Fin n → PowerSeries ℚ, (∀ i, PowerSeries.constantCoeff (W i) = a.getD i 0) ∧
        (∀ h0 : 0 < n, W ⟨0, h0⟩ = 1) ∧
        ∀ i j : Fin n, W i * W j = ∑ k : Fin n, atA xA (tp (m3 mc i j k)) * W k then h.choose else 0 := rfl
example : @taylorC = fun (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (δ : List ℤ) (d : ℕ) =>
    (holoIdxC n δ).map fun ia => (List.range d).map fun k =>
      PowerSeries.coeff k ((PowerSeries.C xA + PowerSeries.X) ^ ia.2 *
        (∑ j : Fin n, if h : ia.1 < n then atA xA ((Risch.GC.K.toMat (Risch.GC.C5.trM mc n) n).adjugate ⟨ia.1, h⟩ j) *
          branchC n mc xA a j else 0) * (atA xA (tp (discB n mc)))⁻¹) := rfl

end C5b

/-! ## C5c-1 (ADR 0065 §19, D-C5c-1 to D-C5c-3; for the lead's sign-off)

L0 and the reduced curve's instances, as statements; the C5c definitions named in `torsion_iff_red_C`'s draft text
(§19.7), as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17). -/

section C5c1

open Risch Risch.GC Risch.GC.C5 Risch.GC.C5c CompPoly IsDedekindDomain

-- L0 (§19.3): a passing `checkMax` gives separability, in any characteristic
theorem isSeparable_of_checkMax {K : Type} [Field K] [DecidableEq K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K) (c : MaxCert K) (h : checkMax C B c = true) : Algebra.IsSeparable (RatFunc K) (FF C) := by
  exact _root_.Risch.GC.K.isSeparable_of_checkMax C B c h

example : type_of% @isSeparable_of_checkMax = type_of% @_root_.Risch.GC.K.isSeparable_of_checkMax := rfl
#same_binders isSeparable_of_checkMax _root_.Risch.GC.K.isSeparable_of_checkMax

-- the reduced curve's instances from `goodRedC` (§19.5)
theorem fact_redCurve (p : ℕ) [Fact p.Prime] (C : Curve ℚ) {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (h : goodRedC p C B mc Bi mci δ = true) : Irreducible (redCurve p C).toPolyK := by
  exact _root_.Risch.GC.C5c.fact_redCurve p C h

example : type_of% @fact_redCurve = type_of% @_root_.Risch.GC.C5c.fact_redCurve := rfl
#same_binders fact_redCurve _root_.Risch.GC.C5c.fact_redCurve

theorem sep_redCurve (p : ℕ) [Fact p.Prime] (C : Curve ℚ) {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (h : goodRedC p C B mc Bi mci δ = true) [Fact (Irreducible (redCurve p C).toPolyK)] :
    Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C)) := by
  exact _root_.Risch.GC.C5c.sep_redCurve p C h

example : type_of% @sep_redCurve = type_of% @_root_.Risch.GC.C5c.sep_redCurve := rfl
#same_binders sep_redCurve _root_.Risch.GC.C5c.sep_redCurve

-- C5c-D1 `Kbar`, `redCurve`, `redBasis`
example : @Kbar = fun (p : ℕ) (_ : Fact p.Prime) => AlgebraicClosure (ZMod p) := rfl
example : @instDecEqKbar = fun (p : ℕ) (_ : Fact p.Prime) => (Classical.decEq (AlgebraicClosure (ZMod p))) := rfl
example : @redCurve = fun (p : ℕ) (_ : Fact p.Prime) (C : Curve ℚ) =>
    match C5.redC p C with
    | some C' => CM.mapC (algebraMap (ZMod p) (Kbar p)) C'
    | none => default := rfl
example : @redBasis = fun (p : ℕ) (_ : Fact p.Prime) (B : OrderBasis ℚ) =>
    match C5.redB p B with
    | some B' => CM.mapB (algebraMap (ZMod p) (Kbar p)) B'
    | none => default := rfl

-- C5c-D2 `placeDeg`, `Divisor.deg`
example {F : Type} [Field F] [DecidableEq F] (C : Curve F) [Fact (Irreducible C.toPolyK)] (P : K.Place C) :
    placeDeg C P = match P with
      | .inl v => Module.finrank F (K.OC C ⧸ v.asIdeal)
      | .inr w => Module.finrank F (K.OC C.atInf ⧸ w.1.asIdeal) := by
  rcases P with v | w <;> rfl
example {F : Type} [Field F] [DecidableEq F] (C : Curve F) [Fact (Irreducible C.toPolyK)] (D : K.Divisor C) :
    Divisor.deg C D = D.sum fun P m => m * (placeDeg C P : ℤ) := rfl

-- C5c-D3 `genusC`
example : @genusC = fun (δ : List ℤ) => ((δ.drop 1).map fun d => (d - 1).toNat).sum := rfl

-- C5c-D4 `redDiv` (with `factorsFin`, `factorsInf`, the lattices, `redIdeal`, `redIdealInf`, `redPlace`)
open Classical in
example {T : Type} [Field T] [DecidableEq T] (D : Curve T) [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (K.OC D)) :
    factorsFin D J = ((UniqueFactorizationMonoid.normalizedFactors J).map fun Q =>
      if h : Q.IsPrime ∧ Q ≠ ⊥ then Finsupp.single (Sum.inl (⟨Q, h.1, h.2⟩ : HeightOneSpectrum (K.OC D))) (1 : ℤ)
      else 0).sum := rfl
open Classical in
example {T : Type} [Field T] [DecidableEq T] (D : Curve T) [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (K.OC D.atInf)) :
    factorsInf D J = ((UniqueFactorizationMonoid.normalizedFactors J).map fun Q =>
      if h : Q.IsPrime ∧ Q ≠ ⊥ ∧ algebraMap (Polynomial T) (K.OC D.atInf) Polynomial.X ∈ Q then
        Finsupp.single (Sum.inr (⟨⟨Q, h.1, h.2.1⟩, h.2.2⟩ : K.InfPlace D)) (1 : ℤ)
      else 0).sum := rfl

section Red
variable (p : ℕ) [Fact p.Prime] (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis ℚ)
  [Fact (Irreducible (redCurve p C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C))]

example (c : Fin C.n → Polynomial ℤ) : latQ C B c =
    ∑ i, algebraMap (Polynomial ℚ) (FF C) (Polynomial.mapRingHom (Int.castRingHom ℚ) (c i)) * B.elemR C i := rfl
example (c : Fin C.n → Polynomial ℤ) : latK p C B c =
    ∑ i : Fin C.n, if h : (i : ℕ) < (redCurve p C).n then
      algebraMap (Polynomial (Kbar p)) (FF (redCurve p C)) (Polynomial.mapRingHom (Int.castRingHom (Kbar p)) (c i)) *
        (redBasis p B).elemR (redCurve p C) ⟨i, h⟩ else 0 := rfl
example (c : Fin C.atInf.n → Polynomial ℤ) : latQi C Bi c =
    ∑ i, algebraMap (Polynomial ℚ) (FF C.atInf) (Polynomial.mapRingHom (Int.castRingHom ℚ) (c i)) *
      Bi.elemR C.atInf i := rfl
example (c : Fin C.atInf.n → Polynomial ℤ) : latKi p C Bi c =
    ∑ i : Fin C.atInf.n, if h : (i : ℕ) < (redCurve p C).atInf.n then
      algebraMap (Polynomial (Kbar p)) (FF (redCurve p C).atInf)
        (Polynomial.mapRingHom (Int.castRingHom (Kbar p)) (c i)) *
        (redBasis p Bi).elemR (redCurve p C).atInf ⟨i, h⟩ else 0 := rfl
example (P : K.Place C) : redIdeal p C B P =
    Ideal.span {u : K.OC (redCurve p C) | ∃ c, K.Place.val C P (latQ C B c) < 1 ∧
      (u : FF (redCurve p C)) = latK p C B c} := rfl
example (P : K.Place C) : redIdealInf p C Bi P =
    Ideal.span {u : K.OC (redCurve p C).atInf | ∃ c, K.Place.val C P ((K.phiInf C).symm (latQi C Bi c)) < 1 ∧
      (u : FF (redCurve p C).atInf) = latKi p C Bi c} := rfl
open Classical in
example (v : HeightOneSpectrum (K.OC C)) : redPlace p C B Bi (.inl v) =
    factorsFin (redCurve p C) (redIdeal p C B (.inl v)) +
      if algebraMap (Polynomial ℚ) (K.OC C) Polynomial.X ∈ v.asIdeal then 0
      else factorsInf (redCurve p C) (redIdealInf p C Bi (.inl v)) := rfl
example (w : K.InfPlace C) : redPlace p C B Bi (.inr w) = factorsInf (redCurve p C) (redIdealInf p C Bi (.inr w)) := rfl
example (E : K.Divisor C) : redDiv p C B Bi E = E.sum fun P m => m • redPlace p C B Bi P := rfl
end Red

end C5c1

/-! ## C5c-4 (ADR 0065 §19.26–§19.28): the headline, built

`torsion_iff_red_C` as frozen at C5c-1 (sha256 `77974a1d…`), checked against the library's proved statement. -/

section C5c4

open Risch CompPoly Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.C5c IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

theorem torsion_iff_red_C (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : goodRedC R.p C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurve R.p C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]
    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)
    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)
    (hD : (discB C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)
    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurve R.p C),
      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  exact _root_.Risch.GC.C5c.torsion_iff_red_C C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep
    Lg hLg D hdeg N hN hred

example : type_of% @torsion_iff_red_C = type_of% @_root_.Risch.GC.C5c.torsion_iff_red_C := rfl
#same_binders torsion_iff_red_C _root_.Risch.GC.C5c.torsion_iff_red_C

end C5c4

/-! ## ADR 0065 C6-7b (§23.4, §23.7–§23.9): C5b over `K`, built

C6-7b-T1 `ckPrime_K` and the pins C6b-P1 (`descent_nsmul`, `descent_nsmul_deg`) and C6b-P2 (`ckPrime_ofK`) as signed
off (§23.7; final at §23.8), verbatim from the frozen draft (`~/scratch/adr65/c67b/draft-v1-frozen/Draft.lean`,
sha256 `c0b1f577…`); and the bodies of the `K`-definitions T1 names, each checked by `rfl` against the draft's text
(`holoIdxC` is C5b's, pinned above). -/

section C6b
open Risch CompPoly Risch.GC Risch.GC.K Risch.AlgC.M4 Polynomial IsDedekindDomain Risch.GC.C5b.OverK
open Risch.GC.C5b (holoIdxC)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

-- C6-7b-T1 (Theorem CK′ over `K`)
theorem ckPrime_K [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaAK C.n xA θ a) d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (L : List (List K)) (hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by
  exact _root_.Risch.GC.C5b.OverK.ckPrime_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d
    hd θ θO hθO η hsep hix hiθ hDA L hL N hN

example : type_of% @ckPrime_K = type_of% @_root_.Risch.GC.C5b.OverK.ckPrime_K := rfl
#same_binders ckPrime_K _root_.Risch.GC.C5b.OverK.ckPrime_K

-- C6-7b's definitions (C5b-D1–D7 over `K`, with C5's `trM` and C5b's `InB`)
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (trMK (K := K)) = fun (c : MaxCert K) (n : ℕ) =>
    ((List.map (fun i => List.map (fun j => (List.map (fun k => m3 c i j k *
        lget (List.map (fun k => (List.map (fun j => m3 c k j j) (List.range n)).sum) (List.range n)) k)
          (List.range n)).sum) (List.range n)) (List.range n)) : Mat K) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (discBK (K := K)) = fun (n : ℕ) (mc : MaxCert K) =>
    ((mdet (trMK mc n) n) : Poly K) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (checkPtAK (K := K)) = fun (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
    ((a.length == n && a.getD 0 0 == 1 &&
      (List.range n).all fun i => (List.range n).all fun j =>
        a.getD i 0 * a.getD j 0 == ((List.range n).map fun k => (m3 mc i j k).eval xA * a.getD k 0).sum) : Bool) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (IsPlaceAK (K := K)) = fun (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (xA : K) (a : List K) =>
    ((algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal ∧
        ∀ (i : Fin C.n) (z : Risch.GC.K.OC C), (z : FF C) = B.elemR C i - algebraMap K (FF C) (a.getD i 0) → z ∈ v.asIdeal) : Prop) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (fibMulK (K := K)) = fun (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (u v : List (ZMod R.p)) =>
    (((List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
        u.getD i 0 * v.getD j 0 * R.res ((m3 mc i j k).eval xA)).sum) : List (ZMod R.p)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (fibEK (K := K)) = fun (R : DegOnePrime K) (n : ℕ) (i : ℕ) =>
    (((List.range n).map fun k => if k = i then 1 else 0) : List (ZMod R.p)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (checkTubeK (K := K)) = fun (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (ε : List (ZMod R.p)) =>
    ((ε.length == n && ε.any (· != 0) && fibMulK R n mc xA ε ε == ε &&
      (List.range n).all fun i => fibMulK R n mc xA (fibEK R n i) ε == ε.map (R.res (a.getD i 0) * ·)) : Bool) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (thetaAK (K := K)) = fun (n : ℕ) (xA : K) (θ : List (Poly K)) (a : List K) =>
    ((((List.range n).map fun i => (lget θ i).eval xA * a.getD i 0).sum) : K) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (checkSepK (K := K)) = fun (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (ε : List (ZMod R.p)) (θ : List (Poly K)) (η : List (ZMod R.p)) =>
    ((θ.length == n && θ.all (fun t => (List.range (t.natDegree + 1)).all fun j => pIntK R (t.coeff j)) &&
      fibMulK R n mc xA ((List.range n).map fun i => R.res ((lget θ i).eval xA) - if i = 0 then R.res (thetaAK n xA θ a) else 0)
        η == (List.range n).map fun i => (if i = 0 then 1 else 0) - ε.getD i 0) : Bool) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (atAK (K := K)) = fun (xA : K) (c : Polynomial K) =>
    ((c.eval₂ PowerSeries.C (PowerSeries.C xA + PowerSeries.X)) : PowerSeries K) := rfl
open Classical in
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (branchCK (K := K)) = fun (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
    ((if h : ∃ W : Fin n → PowerSeries K, (∀ i, PowerSeries.constantCoeff (W i) = a.getD i 0) ∧
          (∀ h0 : 0 < n, W ⟨0, h0⟩ = 1) ∧
          ∀ i j : Fin n, W i * W j = ∑ k : Fin n, atAK xA (tp (m3 mc i j k)) * W k then h.choose else 0) : Fin n → PowerSeries K) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (taylorCK (K := K)) = fun (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (d : ℕ) =>
    (((holoIdxC n δ).map fun ia => (List.range d).map fun k =>
        PowerSeries.coeff k ((PowerSeries.C xA + PowerSeries.X) ^ ia.2 *
          (∑ j : Fin n, if h : ia.1 < n then atAK xA ((Risch.GC.K.toMat (trMK mc n) n).adjugate ⟨ia.1, h⟩ j) *
            branchCK n mc xA a j else 0) * (atAK xA (tp (discBK n mc)))⁻¹)) : List (List K)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (InBK (K := K)) = fun (C : Curve K) (B : OrderBasis K) (z : FF C) (b : Fin C.n → Polynomial K) =>
    ((z = ∑ i : Fin C.n, b i • B.elemR C i) : Prop) := rfl

-- C6b-P2: `ckPrime_ofK` has `ckPrime`'s text (§23.3): its type is the pinned copy's (section `C5b` above)
example : type_of% @_root_.Risch.GC.C5b.OverK.ckPrime_ofK = type_of% @ckPrime := rfl
#same_binders _root_.Risch.GC.C5b.OverK.ckPrime_ofK ckPrime

-- C6b-P1: descent of `n·D` along `K ⊆ K′` (the stronger form), and the lead's `[K′:K]·n·D` form
theorem descent_nsmul {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
    (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (C' : Curve K') [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) (n : ℕ)
    (h : ∃ a, Risch.GC.K.PrincipalRel C' (n • Risch.AlgC.M2.divBCK ι C C' D) 0 a) :
    ∃ a, Risch.GC.K.PrincipalRel C (n • D) 0 a := by
  exact _root_.Risch.GC.C6.descent_nsmul hK ι C C' hC D n h

example : type_of% @descent_nsmul = type_of% @_root_.Risch.GC.C6.descent_nsmul := rfl
#same_binders descent_nsmul _root_.Risch.GC.C6.descent_nsmul

/-- The lead's literal form: `[K′:K]·n·D` principal over `K`. -/
theorem descent_nsmul_deg {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
    [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι)) (D : Risch.GC.K.Divisor C) (n : ℕ)
    (h : ∃ a, Risch.GC.K.PrincipalRel C' (n • Risch.AlgC.M2.divBCK ι C C' D) 0 a) :
    letI : Algebra K K' := ι.toAlgebra
    ∃ a, Risch.GC.K.PrincipalRel C ((Module.finrank K K' * n) • D) 0 a := by
  exact _root_.Risch.GC.C6.descent_nsmul_deg hK ι C C' hC D n h

example : type_of% @descent_nsmul_deg = type_of% @_root_.Risch.GC.C6.descent_nsmul_deg := rfl
#same_binders descent_nsmul_deg _root_.Risch.GC.C6.descent_nsmul_deg

end C6b

section C6c
open Risch CompPoly Risch.GC Risch.GC.K Polynomial IsDedekindDomain Risch.GC.C5c Risch.GC.C5b.OverK Risch.GC.C5c.OverK

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

-- C6-7c-T1 (the torsion theorem for class C over `K`; the signed draft's text, §24.3)
theorem torsion_iff_red_C_K [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (Lg : List (List K)) (hLg : leftInvPK R Lg (taylorCK C.n mc xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurveK R C),
      Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO
    hθO η hsep Lg hLg D hdeg N hN hred

example : type_of% @torsion_iff_red_C_K = type_of% @_root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K := rfl
#same_binders torsion_iff_red_C_K _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_K

-- C6-7c's definitions (§24.2; body pins)
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redCurveK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) =>
    ((match Risch.GC.C6.redCK R C with
      | some C' => CM.mapC (algebraMap (ZMod R.p) (Kbar R.p)) C'
      | none => default) : Curve (Kbar R.p)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redBasisK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (B : OrderBasis K) =>
    ((match Risch.GC.C6.redBK R B with
      | some B' => CM.mapB (algebraMap (ZMod R.p) (Kbar R.p)) B'
      | none => default) : OrderBasis (Kbar R.p)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (resKbar (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (r : K[X]) =>
    ((∑ i ∈ Finset.range (r.natDegree + 1),
      Polynomial.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res (r.coeff i))) * X ^ i) : (Kbar R.p)[X]) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (IntK (K := K)) =
    fun (R : DegOnePrime K) {n : ℕ} (c : Fin n → K[X]) =>
    ((∀ i k, R.isInt ((c i).coeff k) = true) : Prop) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (latQK (K := K)) =
    fun (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (c : Fin C.n → K[X]) =>
    ((∑ i, algebraMap K[X] (FF C) (c i) * B.elemR C i) : FF C) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (latKK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] (c : Fin C.n → K[X]) =>
    ((∑ i : Fin C.n, if h : (i : ℕ) < (redCurveK R C).n then
      algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (resKbar R (c i)) *
        (redBasisK R B).elemR (redCurveK R C) ⟨i, h⟩ else 0) : FF (redCurveK R C)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (latQKi (K := K)) =
    fun (C : Curve K) [Fact (Irreducible C.toPolyK)] (Bi : OrderBasis K) (c : Fin C.atInf.n → K[X]) =>
    ((∑ i, algebraMap K[X] (FF C.atInf) (c i) * Bi.elemR C.atInf i) : FF C.atInf) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (latKKi (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (Bi : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] (c : Fin C.atInf.n → K[X]) =>
    ((∑ i : Fin C.atInf.n, if h : (i : ℕ) < (redCurveK R C).atInf.n then
      algebraMap (Kbar R.p)[X] (FF (redCurveK R C).atInf) (resKbar R (c i)) *
        (redBasisK R Bi).elemR (redCurveK R C).atInf ⟨i, h⟩ else 0) : FF (redCurveK R C).atInf) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redIdealK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] (P : Risch.GC.K.Place C) =>
    ((Ideal.span {u | ∃ c, IntK R c ∧ Risch.GC.K.Place.val C P (latQK C B c) < 1 ∧
      (u : FF (redCurveK R C)) = latKK R C B c}) : Ideal (Risch.GC.K.OC (redCurveK R C))) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redIdealInfK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (Bi : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] (P : Risch.GC.K.Place C) =>
    ((Ideal.span {u | ∃ c, IntK R c ∧ Risch.GC.K.Place.val C P ((Risch.GC.K.phiInf C).symm (latQKi C Bi c)) < 1 ∧
      (u : FF (redCurveK R C).atInf) = latKKi R C Bi c}) : Ideal (Risch.GC.K.OC (redCurveK R C).atInf)) := rfl
open Classical in
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redPlaceK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
      (P : Risch.GC.K.Place C) =>
    ((match P with
      | .inl v => factorsFin (redCurveK R C) (redIdealK R C B (.inl v)) +
          if algebraMap (Polynomial K) (Risch.GC.K.OC C) Polynomial.X ∈ v.asIdeal then 0
          else factorsInf (redCurveK R C) (redIdealInfK R C Bi (.inl v))
      | .inr w => factorsInf (redCurveK R C) (redIdealInfK R C Bi (.inr w))) : Risch.GC.K.Divisor (redCurveK R C)) := rfl
example (K : Type) [Field K] [DecidableEq K] [CharZero K] : (redDivK (K := K)) =
    fun (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis K)
      [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
      (E : Risch.GC.K.Divisor C) =>
    ((E.sum fun P m => m • redPlaceK R C B Bi P) : Risch.GC.K.Divisor (redCurveK R C)) := rfl

-- C6b-P3: `torsion_iff_red_C_ofK` has `torsion_iff_red_C`'s text (§23.3): its type is the pinned copy's (section C5c)
example : type_of% @_root_.Risch.GC.C5c.torsion_iff_red_C_ofK = type_of% @torsion_iff_red_C := rfl
#same_binders _root_.Risch.GC.C5c.torsion_iff_red_C_ofK torsion_iff_red_C

end C6c

section C6de
open Risch CompPoly Risch.GC Risch.GC.K Risch.GC.C5c Risch.GC.C5b.OverK Risch.GC.C5c.OverK IsDedekindDomain Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK)
open Risch.AlgC.M2 (divBCK)

local notation "tp" => CPolynomial.toPoly

-- C6-7de-T1 (the signed draft's text, §25.8, `a64cde01…`)
theorem torsion_iff_red_C_ext {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
    [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    (R : DegOnePrime K') [Fact R.p.Prime] (σ : K' →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C6.goodRedCK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ
      = true)
    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]
    (xA : K') (a : List K') (hPA : checkPtAK C.n (CM.mapMC ι mc) xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n (CM.mapMC ι mc)).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC ι C))) (hvA : IsPlaceAK (CM.mapC ι C) (CM.mapB ι B) vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n (CM.mapMC ι mc) xA a ε = true)
    (θ : List (Poly K')) (θO : Risch.GC.K.OC (CM.mapC ι C))
    (hθO : (θO : FF (CM.mapC ι C)) = ∑ i : Fin (CM.mapC ι C).n,
      algebraMap (Polynomial K') (FF (CM.mapC ι C)) (tp (lget θ i)) * (CM.mapB ι B).elemR (CM.mapC ι C) i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n (CM.mapMC ι mc) xA a ε θ η = true)
    (Lg : List (List K'))
    (hLg : leftInvPK R Lg (taylorCK C.n (CM.mapMC ι mc) xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurveK R (CM.mapC ι C)),
      Risch.GC.K.PrincipalRel (redCurveK R (CM.mapC ι C))
        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  exact _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_ext hK ι C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep Lg hLg D N hN hred

example : type_of% @torsion_iff_red_C_ext = type_of% @_root_.Risch.GC.C5c.OverK.torsion_iff_red_C_ext := rfl
#same_binders torsion_iff_red_C_ext _root_.Risch.GC.C5c.OverK.torsion_iff_red_C_ext

-- C6-7de-E1 (the signed draft's text, §25.8, `a64cde01…`)
theorem exists_nonWeierCK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ Rp : K[X], Rp ≠ 0 ∧ ∀ {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K') (x₀ : K)
      (a : List K'), Rp.eval x₀ ≠ 0 → checkPtAK C.n (CM.mapMC ι mc) (ι x₀) a = true →
        (discBK C.n (CM.mapMC ι mc)).eval (ι x₀) ≠ 0 ∧
          Risch.GC.K.detK (taylorCK C.n (CM.mapMC ι mc) (ι x₀) a δ (genusC δ)) ≠ 0 := by
  exact _root_.Risch.GC.C5c.OverK.exists_nonWeierCK C hn hl hA

example : type_of% @exists_nonWeierCK = type_of% @_root_.Risch.GC.C5c.OverK.exists_nonWeierCK := rfl
#same_binders exists_nonWeierCK _root_.Risch.GC.C5c.OverK.exists_nonWeierCK

-- C6-7de-E2 (the signed draft's text, §25.8, `a64cde01…`)
theorem exists_basePointK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (x₀ : K) :
    ∃ (K' : Type) (_ : Field K') (_ : DecidableEq K') (_ : CharZero K') (ι : K →+* K'),
      (letI := ι.toAlgebra; Module.Finite K K') ∧
        ∃ a : List K', checkPtAK C.n (CM.mapMC ι mc) (ι x₀) a = true := by
  exact _root_.Risch.GC.C5c.OverK.exists_basePointK C hA x₀

example : type_of% @exists_basePointK = type_of% @_root_.Risch.GC.C5c.OverK.exists_basePointK := rfl
#same_binders exists_basePointK _root_.Risch.GC.C5c.OverK.exists_basePointK

-- C6-7de-E3 (the signed draft's text, §25.8, `a64cde01…`)
theorem exists_placeAK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) :
    ∃ vA : HeightOneSpectrum (Risch.GC.K.OC C), IsPlaceAK C B vA xA a := by
  exact _root_.Risch.GC.C5c.OverK.exists_placeAK C hA xA a hPA

example : type_of% @exists_placeAK = type_of% @_root_.Risch.GC.C5c.OverK.exists_placeAK := rfl
#same_binders exists_placeAK _root_.Risch.GC.C5c.OverK.exists_placeAK

-- C6-7de-E4 (the signed draft's text, §25.8, `a64cde01…`)
theorem exists_leftInv_cofinite {K : Type} [Field K] [DecidableEq K] [CharZero K] (Dsys : DegOnePrimeSystem K)
    (m n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (hδ : δ.length = n)
    (hdet : Risch.GC.K.detK (taylorCK n mc xA a δ (genusC δ)) ≠ 0) :
    ∃ B₀ : ℕ, ∀ b, B₀ ≤ b → ∃ L, leftInvPK (Dsys.find b m) L (taylorCK n mc xA a δ (genusC δ)) (genusC δ) = true := by
  exact _root_.Risch.GC.C5c.OverK.exists_leftInv_cofinite Dsys m n mc xA a δ hδ hdet

example : type_of% @exists_leftInv_cofinite = type_of% @_root_.Risch.GC.C5c.OverK.exists_leftInv_cofinite := rfl
#same_binders exists_leftInv_cofinite _root_.Risch.GC.C5c.OverK.exists_leftInv_cofinite

-- C6-7de-E5′ (the signed draft's text, §25.8, `a64cde01…`)
theorem deg_divBCK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
    (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (C' : Curve K') [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) :
    Divisor.deg C' (divBCK ι C C' D) = Divisor.deg C D := by
  exact _root_.Risch.GC.C5c.OverK.deg_divBCK hK ι C hA C' hC D

example : type_of% @deg_divBCK = type_of% @_root_.Risch.GC.C5c.OverK.deg_divBCK := rfl
#same_binders deg_divBCK _root_.Risch.GC.C5c.OverK.deg_divBCK

end C6de

section C6a
open CompPoly Risch Risch.NumField Polynomial Risch.GC.C6a
local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ}

-- C6a-1 soundness (the signed draft's text, §26.9, `64b5cfcf…`)
theorem checkFlat_sound [Fact (Irreducible P.poly)] (q : Poly (NF P)) (f : Flat) (h : checkFlat q f = true) :
    Fact (Irreducible (flatField f).poly) ∧
      ∃ ι : NF P →+* NF (flatField f), (∀ x, ι x = embNF (NF.ofCPoly f.β) x) ∧
        ι NF.gen = NF.ofCPoly f.β ∧ ((tp q).map ι).eval (NF.ofCPoly f.α) = 0 := by
  exact _root_.Risch.GC.C6a.checkFlat_sound q f h

example : type_of% @checkFlat_sound = type_of% @_root_.Risch.GC.C6a.checkFlat_sound := rfl
#same_binders checkFlat_sound _root_.Risch.GC.C6a.checkFlat_sound

-- C6a-1 completeness (D-C6a-3) (the signed draft's text, §26.9, `64b5cfcf…`)
theorem checkFlat_flattenNF [Fact (Irreducible P.poly)] (q : Poly (NF P)) (hm : q.leadingCoeff = 1)
    (hirr : Irreducible (tp q)) : checkFlat q (flattenNF q) = true := by
  exact _root_.Risch.GC.C6a.checkFlat_flattenNF q hm hirr

example : type_of% @checkFlat_flattenNF = type_of% @_root_.Risch.GC.C6a.checkFlat_flattenNF := rfl
#same_binders checkFlat_flattenNF _root_.Risch.GC.C6a.checkFlat_flattenNF

end C6a

section C6aT
open CompPoly Risch Risch.NumField Polynomial Risch.GC.C6a
open Risch.GC.C5b.OverK Risch.GC.C5c.OverK Risch.AlgC.M4.P2 Risch.G5.K Risch.GC.K
open Risch.GC.C5b (holoIdxC)
local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

-- C6a-2 (the signed draft's text, §26.9, `64b5cfcf…`)
theorem yA_eq_of_check {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (yA' : K) (hy : checkYA C B xA a yA' = true)
    (hg : genericA C B mc xA yA' = true) : yA' = yA hA xA a hPA := by
  exact _root_.Risch.GC.C6a.yA_eq_of_check hA xA a hPA yA' hy hg

example : type_of% @yA_eq_of_check = type_of% @_root_.Risch.GC.C6a.yA_eq_of_check := rfl
#same_binders yA_eq_of_check _root_.Risch.GC.C6a.yA_eq_of_check

-- C6a-2 (C6-8) (the signed draft's text, §26.9, `64b5cfcf…`)
theorem taylorCKc_eq {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (yA' : K) (hy : checkYA C B xA a yA' = true)
    (hg : genericA C B mc xA yA' = true) (d : ℕ) :
    taylorCKc C B mc xA yA' δ d = taylorCK C.n mc xA a δ d := by
  exact _root_.Risch.GC.C6a.taylorCKc_eq hA xA a hPA yA' hy hg d

example : type_of% @taylorCKc_eq = type_of% @_root_.Risch.GC.C6a.taylorCKc_eq := rfl
#same_binders taylorCKc_eq _root_.Risch.GC.C6a.taylorCKc_eq

-- C6a-2 (the signed draft's text, §26.9, `64b5cfcf…`)
theorem genericA_of_nonWeier {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ Rg : K[X], Rg ≠ 0 ∧ ∀ (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true), Rg.eval xA ≠ 0 →
      genericA C B mc xA (yA hA xA a hPA) = true ∧ checkYA C B xA a (yA hA xA a hPA) = true := by
  exact _root_.Risch.GC.C6a.genericA_of_nonWeier hA

example : type_of% @genericA_of_nonWeier = type_of% @_root_.Risch.GC.C6a.genericA_of_nonWeier := rfl
#same_binders genericA_of_nonWeier _root_.Risch.GC.C6a.genericA_of_nonWeier

end C6aT

/-! C6a's definitions, as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17): the ten C6a
definitions the five pinned theorems name or unfold to (`evalQ`, `embNF`, `mapNF`, `flatField`, `checkFlat`,
`flattenNF`, `madjK`, `checkYA`, `genericA`, `taylorCKc`), and the K-level class C definitions their statements name
(`trMK`, `discBK`, `checkPtAK`, `atAK`, `branchCK`, `taylorCK`, `yA`). -/
section C6aBody
open CompPoly Risch Risch.NumField Polynomial Risch.GC.C6a
open Risch.GC.C5b.OverK Risch.GC.C5c.OverK Risch.AlgC.M4.P2 Risch.G5.K Risch.GC.K Risch.GC
open Risch.GC.C5b (holoIdxC TabAlg)
local notation "tp" => CPolynomial.toPoly

example : @_root_.Risch.GC.C6a.evalQ = fun  {Q : CompPoly.Extension.ExtensionParams ℚ} (p : PQ) (β : NF Q) =>
  ((((List.range (p.natDegree + 1)).map fun i => NF.ofRat (p.coeff i) * β ^ i).sum) : NF Q) := rfl

example : @_root_.Risch.GC.C6a.embNF = fun {P : CompPoly.Extension.ExtensionParams ℚ} {Q : CompPoly.Extension.ExtensionParams ℚ} (β : NF Q) (x : NF P) =>
  ((evalQ x.toCPoly β) : NF Q) := rfl

example : @_root_.Risch.GC.C6a.mapNF = fun {P : CompPoly.Extension.ExtensionParams ℚ} {Q : CompPoly.Extension.ExtensionParams ℚ} (β : NF Q) (q : Poly (NF P)) =>
  ((((List.range (q.natDegree + 1)).map fun k => CPolynomial.C (embNF β (q.coeff k)) * (CPolynomial.X : Poly (NF Q)) ^ k).sum) : Poly (NF Q)) := rfl

example : @_root_.Risch.GC.C6a.flatField = fun  (f : Flat) =>
  ((if h : 2 ≤ f.M.natDegree then nfParams f.M h else nfParams (pX ^ 2 + 1) Risch.AlgC.M2.two_le_natDegree_sq_add_one) : CompPoly.Extension.ExtensionParams ℚ) := rfl

example : @_root_.Risch.GC.C6a.checkFlat = fun {P : CompPoly.Extension.ExtensionParams ℚ} (q : Poly (NF P)) (f : Flat) =>
  ((decide (2 ≤ f.M.natDegree) && f.M.leadingCoeff == 1 && checkIrrZ f.M (Risch.AlgC.zcertOf f.M) &&
    evalQ (modulusC P) (NF.ofCPoly f.β : NF (flatField f)) == 0 &&
    (mapNF (NF.ofCPoly f.β : NF (flatField f)) q).eval (NF.ofCPoly f.α) == 0) : Bool) := rfl

example : @_root_.Risch.GC.C6a.flattenNF = fun {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (q : Poly (NF P)) =>
  ((let s : ℕ := Risch.AlgC.F2.findShift q (Risch.AlgC.F2.shiftBound q)
  let M := Risch.AlgC.F2.normQ (Risch.AlgC.F2.shiftNF (s : ℚ) q)
  if hM : 2 ≤ M.natDegree ∧ checkIrrZ M (Risch.AlgC.zcertOf M) = true then
    haveI : Fact (Irreducible (nfParams M hM.1).poly) := fact_irreducible_of_checkIrrZ M hM.1 _ hM.2
    let γ : NF (nfParams M hM.1) := NF.gen
    let liftW : PQ → Poly (NF (nfParams M hM.1)) := fun p =>
      ((List.range (p.natDegree + 1)).map fun i => CPolynomial.C (NF.ofRat (p.coeff i) : NF (nfParams M hM.1)) * (CPolynomial.X : Poly (NF (nfParams M hM.1))) ^ i).sum
    let lin : Poly (NF (nfParams M hM.1)) := CPolynomial.C γ - CPolynomial.C (NF.ofRat (s : ℚ) : NF (nfParams M hM.1)) * (CPolynomial.X : Poly (NF (nfParams M hM.1)))
    let qW := ((List.range (q.natDegree + 1)).map fun k => liftW (q.coeff k).toCPoly * lin ^ k).sum
    let g := (CPolynomial.normXgcd (liftW (modulusC P)) qW).1
    let β : NF (nfParams M hM.1) := -(g.coeff 0) / g.coeff 1
    ⟨M, β.toCPoly, (γ - NF.ofRat (s : ℚ) * β).toCPoly⟩
  else ⟨M, 0, 0⟩) : Flat) := rfl

example : @_root_.Risch.GC.C6a.madjK = fun {K : Type} [Field K] [DecidableEq K] (A : Mat K) (n i j : ℕ) =>
  (((if (i + j) % 2 = 0 then (1 : Poly K) else -1) * detAux (mget A) ((List.range n).erase j) ((List.range n).erase i)) : Poly K) := rfl

example : @_root_.Risch.GC.C6a.checkYA = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) (xA : K) (a : List K) (yA : K) =>
  (((Risch.AlgC.M4.P2.evalK (csC C) xA yA == 0) &&
  (List.range C.n).all fun i =>
    (lget B.den i).eval xA * a.getD i 0 ==
      ((List.range C.n).map fun r => (lget (B.num.getD i []) r).eval xA * yA ^ r).sum) : Bool) := rfl

example : @_root_.Risch.GC.C6a.genericA = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (xA yA : K) =>
  (((List.range C.n).all (fun j => (lget B.den j).eval xA != 0) && (discBK C.n mc).eval xA != 0 &&
    sgetK (sBivK 1 (csD (csC C)) (xsK xA) [yA]) 0 != 0) : Bool) := rfl

example : @_root_.Risch.GC.C6a.taylorCKc = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (xA yA : K) (δ : List ℤ) (d : ℕ) =>
  ((let n := C.n
  let xs := xsK xA
  let fy := sgetK (sBivK 1 (csD (csC C)) xs [yA]) 0
  let Y := branchK d (csC C) xA yA fy
  let W : ℕ → List K := fun j =>
    sMulK d ((List.range n).foldl (fun acc r =>
        sAddK d acc (sMulK d (sPolyK d (lget (B.num.getD j []) r) xs) (sPowK d Y r))) (sConstK d 0))
      (sInvK d (sPolyK d (lget B.den j) xs))
  let Dinv := sInvK d (sPolyK d (discBK n mc) xs)
  (holoIdxC n δ).map fun ia => (List.range d).map fun k =>
    sgetK (sMulK d (sMulK d (sPowK d xs ia.2)
      ((List.range n).foldl (fun acc j => sAddK d acc (sMulK d (sPolyK d (madjK (trMK mc n) n ia.1 j) xs) (W j)))
        (sConstK d 0))) Dinv) k) : List (List K)) := rfl

example : @_root_.Risch.GC.C5b.OverK.trMK = fun {K : Type} [Field K] [DecidableEq K] (c : MaxCert K) (n : ℕ) =>
  ((List.map (fun i => List.map (fun j => (List.map (fun k => m3 c i j k *
    lget (List.map (fun k => (List.map (fun j => m3 c k j j) (List.range n)).sum) (List.range n)) k)
      (List.range n)).sum) (List.range n)) (List.range n)) : Mat K) := rfl

example : @_root_.Risch.GC.C5b.OverK.discBK = fun {K : Type} [Field K] [DecidableEq K] (n : ℕ) (mc : MaxCert K) =>
  ((mdet (trMK mc n) n) : Poly K) := rfl

example : @_root_.Risch.GC.C5b.OverK.checkPtAK = fun {K : Type} [Field K] [DecidableEq K] (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
  ((a.length == n && a.getD 0 0 == 1 &&
  (List.range n).all fun i => (List.range n).all fun j =>
    a.getD i 0 * a.getD j 0 == ((List.range n).map fun k => (m3 mc i j k).eval xA * a.getD k 0).sum) : Bool) := rfl

example : @_root_.Risch.GC.C5b.OverK.atAK = fun {K : Type} [Field K] (xA : K) (c : Polynomial K) =>
  ((c.eval₂ PowerSeries.C (PowerSeries.C xA + PowerSeries.X)) : PowerSeries K) := rfl

open Classical in
example : @_root_.Risch.GC.C5b.OverK.branchCK = fun {K : Type} [Field K] (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
  ((if h : ∃ W : Fin n → PowerSeries K, (∀ i, PowerSeries.constantCoeff (W i) = a.getD i 0) ∧
      (∀ h0 : 0 < n, W ⟨0, h0⟩ = 1) ∧
      ∀ i j : Fin n, W i * W j = ∑ k : Fin n, atAK xA (tp (m3 mc i j k)) * W k then h.choose else 0) : Fin n → PowerSeries K) := rfl

example : @_root_.Risch.GC.C5b.OverK.taylorCK = fun {K : Type} [Field K] [DecidableEq K] (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (d : ℕ) =>
  (((holoIdxC n δ).map fun ia => (List.range d).map fun k =>
    PowerSeries.coeff k ((PowerSeries.C xA + PowerSeries.X) ^ ia.2 *
      (∑ j : Fin n, if h : ia.1 < n then atAK xA ((Risch.GC.K.toMat (trMK mc n) n).adjugate ⟨ia.1, h⟩ j) *
        branchCK n mc xA a j else 0) * (atAK xA (tp (discBK n mc)))⁻¹)) : List (List K)) := rfl

example : @_root_.Risch.GC.C5c.OverK.yA = fun {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) =>
  ((chiA hA xA a hPA ⟨yF C, yF_mem_OC⟩) : K) := rfl

end C6aBody

section C6a3
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open IsDedekindDomain Risch.NumField Risch.GC.C6a Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem mapC_rat (C : Curve) : CM.mapC (Rat.castHom K) C = C.baseChange K := by
  exact _root_.Risch.GC.C6a.mapC_rat C

example : type_of% @mapC_rat = type_of% @_root_.Risch.GC.C6a.mapC_rat := rfl
#same_binders mapC_rat _root_.Risch.GC.C6a.mapC_rat

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem mapB_rat (B : OrderBasis) : CM.mapB (Rat.castHom K) B = OrderBasis.bc (K := K) B := by
  exact _root_.Risch.GC.C6a.mapB_rat B

example : type_of% @mapB_rat = type_of% @_root_.Risch.GC.C6a.mapB_rat := rfl
#same_binders mapB_rat _root_.Risch.GC.C6a.mapB_rat

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem mapMC_rat (mc : MaxCert) : CM.mapMC (Rat.castHom K) mc = MaxCert.bc (K := K) mc := by
  exact _root_.Risch.GC.C6a.mapMC_rat mc

example : type_of% @mapMC_rat = type_of% @_root_.Risch.GC.C6a.mapMC_rat := rfl
#same_binders mapMC_rat _root_.Risch.GC.C6a.mapMC_rat

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem basisFacts_bcC (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {B Bi : OrderBasis} {mc mci : MaxCert} (hB : checkMax C B mc = true)
    (hBi : checkMaxAt C.atInf Bi mci = true) :
    Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc) ∧
      Risch.GC.K.BasisFacts (C.baseChange K).atInf (OrderBasis.bc Bi) (MaxCert.bc mci) := by
  exact _root_.Risch.GC.C6a.basisFacts_bcC C hB hBi

example : type_of% @basisFacts_bcC = type_of% @_root_.Risch.GC.C6a.basisFacts_bcC := rfl
#same_binders basisFacts_bcC _root_.Risch.GC.C6a.basisFacts_bcC

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem span_bcC (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {B : OrderBasis} {mc : MaxCert} (hB : checkMax C B mc = true) :
    (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule := by
  exact _root_.Risch.GC.C6a.span_bcC C hB

example : type_of% @span_bcC = type_of% @_root_.Risch.GC.C6a.span_bcC := rfl
#same_binders span_bcC _root_.Risch.GC.C6a.span_bcC

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem place_complete_C (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hsp : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule) :
    CompleteBC S₀ S C B := by
  exact _root_.Risch.GC.C6a.place_complete_C hK S₀ S C B mc hmax hsp hmaxK hspK

example : type_of% @place_complete_C = type_of% @_root_.Risch.GC.C6a.place_complete_C := rfl
#same_binders place_complete_C _root_.Risch.GC.C6a.place_complete_C

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem place_distinct_C (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hsp : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule) :
    DistinctBC S₀ S C B := by
  exact _root_.Risch.GC.C6a.place_distinct_C hK S₀ S C B mc hmax hsp hmaxK hspK

example : type_of% @place_distinct_C = type_of% @_root_.Risch.GC.C6a.place_distinct_C := rfl
#same_binders place_distinct_C _root_.Risch.GC.C6a.place_distinct_C

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem b2_local_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) :
    (∀ μk ∈ μs, ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' ↔ Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q'.asIdeal) ∧
    (∀ μk ∈ μs, ∀ μk' ∈ μs, ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (πj μk')) Q' → μk = μk') := by
  exact _root_.Risch.GC.C6a.b2_local_gen hK S₀ S C B mc hmax hmaxK hc hd hspK π w hw P hP μs hprod hcop πj hμk hμkirr hπj hπjirr hroot

example : type_of% @b2_local_gen = type_of% @_root_.Risch.GC.C6a.b2_local_gen := rfl
#same_binders b2_local_gen _root_.Risch.GC.C6a.b2_local_gen

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem b2_local_w_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal) :
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' ↔
            Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ b2_facs Fs (mapP w.μ), Risch.GC.K.PlaceIs (C.baseChange K)
          (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q'.asIdeal) ∧
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∀ μk' ∈ b2_facs Fs (mapP w.μ),
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (b2_piOf Fs π w.α μk')) Q' →
          μk = μk') := by
  exact _root_.Risch.GC.C6a.b2_local_w_gen hK S₀ S Fs C B mc hmax hmaxK hc hd hspK π w hw P hP

example : type_of% @b2_local_w_gen = type_of% @_root_.Risch.GC.C6a.b2_local_w_gen := rfl
#same_binders b2_local_w_gen _root_.Risch.GC.C6a.b2_local_w_gen

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem b2_fibre_ok_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis) (mc : MaxCert) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (fw : Risch.GC.K.FibreWK ℚ W₀) (ms : List ℤ) (hlen : ms.length = fw.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B fw = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP fw.π)) :
    ∃ sep, Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc B)
      ⟨πj, (b2_H S Fs (fw, ms) πj).map Prod.fst, sep⟩ = true := by
  exact _root_.Risch.GC.C6a.b2_fibre_ok_gen hK S₀ S Fs C hn B mc hB0 hBK hc hd hspK fw ms hlen hfw πj hπj

example : type_of% @b2_fibre_ok_gen = type_of% @_root_.Risch.GC.C6a.b2_fibre_ok_gen := rfl
#same_binders b2_fibre_ok_gen _root_.Risch.GC.C6a.b2_fibre_ok_gen

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem sepFK_fibre_ok_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis) (mc : MaxCert) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B z.1 = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP z.1.π)) :
    Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc B)
      ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepFK Fs C.n (MaxCert.bc mc) z πj⟩ = true := by
  exact _root_.Risch.GC.C6a.sepFK_fibre_ok_gen hK S₀ S Fs C hn B mc hB0 hBK hc hd hspK z hlen hfw πj hπj

example : type_of% @sepFK_fibre_ok_gen = type_of% @_root_.Risch.GC.C6a.sepFK_fibre_ok_gen := rfl
#same_binders sepFK_fibre_ok_gen _root_.Risch.GC.C6a.sepFK_fibre_ok_gen

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem suppFacts_bcSupp (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) :
    Risch.GC.K.SuppFacts (F P).toIrrCert (C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc)
      (OrderBasis.bc Bi) (MaxCert.bc mci) (bcSupp F P C mc mci s) := by
  exact _root_.Risch.GC.C6a.suppFacts_bcSupp F P S₀ C hn hB hBi s hs

example : type_of% @suppFacts_bcSupp = type_of% @_root_.Risch.GC.C6a.suppFacts_bcSupp := rfl
#same_binders suppFacts_bcSupp _root_.Risch.GC.C6a.suppFacts_bcSupp

-- C6a-3 (the signed draft's text, §27.9, `4f4df082…`)
theorem listed_bcSupp (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) (g : PQ)
    (hcov : ∀ v : HeightOneSpectrum (Risch.GC.OC C),
      algebraMap (Polynomial ℚ) (Risch.GC.OC C) (CPolynomial.toPoly g) ∈ v.asIdeal →
        ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF P))))
    (hQ' : algebraMap (Polynomial (NF P)) (Risch.GC.K.OC (C.baseChange (NF P)))
      ((CPolynomial.toPoly g).map (algebraMap ℚ (NF P))) ∈ Q'.asIdeal) :
    ∃ fK ∈ (bcSupp F P C mc mci s).fins, ∃ wK ∈ fK.places,
      Risch.GC.K.PlaceIs (C.baseChange (NF P)) wK Q'.asIdeal := by
  exact _root_.Risch.GC.C6a.listed_bcSupp F P S₀ C hn hB hBi s hs g hcov Q' hQ'

example : type_of% @listed_bcSupp = type_of% @_root_.Risch.GC.C6a.listed_bcSupp := rfl
#same_binders listed_bcSupp _root_.Risch.GC.C6a.listed_bcSupp

end C6a3

/-! C6a-3's definitions, as body pins (the body-pinning rule, §18.17). -/
section C6a3Body
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open IsDedekindDomain Risch.NumField Risch.GC.C6a Risch

example : @_root_.Risch.GC.C6a.CompleteBC = fun {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} {W₀ : Type} (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)] (B : OrderBasis) =>
  ((∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀), Risch.GC.K.checkPlaceK S₀ C B π w = true →
    ∀ (P : HeightOneSpectrum (Risch.GC.OC C)), Risch.GC.K.PlaceIs C w P.asIdeal →
    ∀ (μs : List (Poly K)), CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod →
    ∀ (πj : Poly K → Poly K),
      (∀ μk ∈ μs, μk.leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk)) →
      (∀ μk ∈ μs, (πj μk).leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk))) →
      (∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) →
    ∀ (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))),
      (∀ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal) →
    ∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
      LiesOver C K (.inl Q') (.inl P) e → ∃ μk ∈ μs, Q' = Q μk) : Prop) := rfl

example : @_root_.Risch.GC.C6a.DistinctBC = fun {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} {W₀ : Type} (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)] (B : OrderBasis) =>
  ((∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀), Risch.GC.K.checkPlaceK S₀ C B π w = true →
    ∀ (P : HeightOneSpectrum (Risch.GC.OC C)), Risch.GC.K.PlaceIs C w P.asIdeal →
    ∀ (μs : List (Poly K)), CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod →
      (∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) →
    ∀ (πj : Poly K → Poly K),
      (∀ μk ∈ μs, μk.leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk)) →
      (∀ μk ∈ μs, (πj μk).leadingCoeff = 1) → (∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk))) →
      (∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) →
    ∀ (Q : Poly K → HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))),
      (∀ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) (Q μk).asIdeal) →
    ∀ {μk μk' : Poly K}, μk ∈ μs → μk' ∈ μs → μk ≠ μk' → Q μk ≠ Q μk') : Prop) := rfl

example : @_root_.Risch.GC.C6a.bcSupp = fun {W₀ : Type} [Inhabited W₀] (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (mc mci : MaxCert) (s : Risch.GC.K.WSuppK ℚ W₀) =>
  ((let Fs := F P
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := C.n
  let m0 := zeroOnK s
  let πI := (b2_facs Fs (mapP s.inf.π)).headD pXK
  ⟨(b2_G S Fs (sepFK Fs n (MaxCert.bc mc)) (s.fins.zip m0.fin)).map Prod.fst,
    ⟨πI, (b2_H S Fs (s.inf, m0.inf) πI).map Prod.fst, sepFK Fs n (MaxCert.bc mci) (s.inf, m0.inf) πI⟩⟩) : Risch.GC.K.WSuppK (NF P) Unit) := rfl

end C6a3Body

section C6a4
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GC.C2 Risch.GC.C4 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent Risch.GCInt Risch.GC.C6a Risch
local notation "tp" => CPolynomial.toPoly

-- C6a-4 (the signed draft's text, §27.11, `a29b966b…`)
theorem readFin_bcAt (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d)))
    (π : PQ) (hπ : π ∈ (factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) (v : PQ) (hv : readFinC C B R (ofK w) = some v)
    (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)]
    (μk : Poly (NF P)) (hμk : μk ∈ b2_facs (F P) (mapP w.μ))
    (ε : FF (C.baseChange (NF P)) →+* LaurentSeries (AdjoinRoot (tp μk)))
    (hε : Risch.GC.K.IsExpansion (C.baseChange (NF P))
      (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) π w.α μk)) (RingEquiv.refl _) ε) :
    (ε (bcMap (NF P) C (BElt.val C B R)) * HahnSeries.ofPowerSeries ℤ _
      (PowerSeries.C (AdjoinRoot.mk _ (tp (mapP (pC (w.e : ℚ) * w.c)))) * PowerSeries.X ^ (w.e - 1))).coeff (-1) =
      AdjoinRoot.mk _ (tp (mapP v)) := by
  exact _root_.Risch.GC.C6a.readFin_bcAt C B mc hB R hR π hπ w hw v hv P μk hμk ε hε

example : type_of% @readFin_bcAt = type_of% @_root_.Risch.GC.C6a.readFin_bcAt := rfl
#same_binders readFin_bcAt _root_.Risch.GC.C6a.readFin_bcAt

-- C6a-4 (the signed draft's text, §27.11, `a29b966b…`)
theorem readInf_bcAt (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMax C.atInf Bi mci = true) (hn : 0 < C.n) (R : BElt) (hd : R.d ≠ 0)
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C.atInf Bi mci pX).places) (v : PQ) (hv : readInfC C B R (ofK w) = some v)
    (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible (C.atInf.baseChange (NF P)).toPolyK)]
    (μk : Poly (NF P)) (hμk : μk ∈ b2_facs (F P) (mapP w.μ)) [Fact (Irreducible (tp μk))]
    (ε : FF (C.atInf.baseChange (NF P)) →+* LaurentSeries (AdjoinRoot (tp μk)))
    (hε : Risch.GC.K.IsExpansion (C.atInf.baseChange (NF P))
      (PlaceWK.bcAt (F P).toIrrCert w μk (b2_piOf (F P) pX w.α μk)) (RingEquiv.refl _) ε) :
    res (ε (bcMap (NF P) C.atInf (phiInf C (vecL B C R.c / algebraMap (Polynomial ℚ) (FF C) (tp R.d)))) *
      ld (HahnSeries.single (w.e : ℤ) (Risch.GC.K.ev μk (mapP w.c)))⁻¹) = AdjoinRoot.mk _ (tp (mapP v)) := by
  exact _root_.Risch.GC.C6a.readInf_bcAt C B mc hB Bi mci hBi hn R hd w hw v hv P μk hμk ε hε

example : type_of% @readInf_bcAt = type_of% @_root_.Risch.GC.C6a.readInf_bcAt := rfl
#same_binders readInf_bcAt _root_.Risch.GC.C6a.readInf_bcAt

-- C6a-4 (the signed draft's text, §27.11, `a29b966b…`)
theorem resDivCK_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d))) (hVm : (tp R.d).Monic) (i : ℕ)
    (hi : i < (resFactorsC C B mc R).length) (h2 : 2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree)
    [Fact (Irreducible (resFieldC C B mc R i).poly)]
    [Fact (Irreducible (C.baseChange (NF (resFieldC C B mc R i))).toPolyK)] :
    ∃ m s mDs Bi mci, resDivCK C B mc R i = some (m, s, mDs) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      1 ≤ m ∧
      Risch.GC.K.SuppFacts (F (resFieldC C B mc R i)).toIrrCert (C.baseChange (NF (resFieldC C B mc R i)))
        (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) s ∧
      mDs.length = ((resFactorsC C B mc R).getD i 0).natDegree ∧
      (∀ k < mDs.length, Risch.GC.K.checkMults s (mDs.getD k default) = true) ∧
      (∀ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)),
        π ∈ (factorQ R.d).map (·.1) → w ∈ (fibreC2 F S C B mc π).places →
        ∀ μk ∈ b2_facs (F (resFieldC C B mc R i)) (mapP w.μ),
        ∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),
          Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i)))
            (PlaceWK.bcAt (F (resFieldC C B mc R i)).toIrrCert w μk
              (b2_piOf (F (resFieldC C B mc R i)) π w.α μk)) v.asIdeal →
          ∃ r : PQ, readFinC C B R (ofK w) = some r ∧ ∀ k < mDs.length,
            ((Risch.GC.K.wdivFun (C.baseChange (NF (resFieldC C B mc R i))) s (mDs.getD k default) (.inl v) : ℤ) : ℚ)
              = (m : ℚ) * crdK (resFieldC C B mc R i)
                (trK μk (nred μk (mapP r)) / (μk.natDegree : NF (resFieldC C B mc R i))) k) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i)))),
        algebraMap (Polynomial (NF (resFieldC C B mc R i))) (Risch.GC.K.OC (C.baseChange (NF (resFieldC C B mc R i))))
            ((tp R.d).map (algebraMap ℚ (NF (resFieldC C B mc R i)))) ∈ v.asIdeal →
          ∃ fK ∈ s.fins, ∃ wK ∈ fK.places,
            Risch.GC.K.PlaceIs (C.baseChange (NF (resFieldC C B mc R i))) wK v.asIdeal) := by
  exact _root_.Risch.GC.C6a.resDivCK_spec C B mc hB hn hl R hR hVm i hi h2

example : type_of% @resDivCK_spec = type_of% @_root_.Risch.GC.C6a.resDivCK_spec := rfl
#same_binders resDivCK_spec _root_.Risch.GC.C6a.resDivCK_spec

end C6a4

/-! C6a-4's definitions and the C4 definitions its statements and bodies name, as body pins (§18.17). -/
section C6a4Body
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GC.C2 Risch.GC.C4 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent Risch.GCInt Risch.GC.C6a Risch
local notation "tp" => CPolynomial.toPoly

example : @_root_.Risch.GC.C6a.resPolyC = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) =>
  (((resInfC C B R).map (resFinC C.n mc R * ·)) : Option PQ) := rfl

example : @_root_.Risch.GC.C6a.resFactorsC = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) =>
  ((match resPolyC C B mc R with
  | some p => (factorQ p).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1
  | none => []) : List PQ) := rfl

example : @_root_.Risch.GC.C6a.resFieldC = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) (i : ℕ) =>
  ((if h : 2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree then nfParams ((resFactorsC C B mc R).getD i 0) h
  else nfParams (pX ^ 2 + 1) two_le_natDegree_sq_add_one) : CompPoly.Extension.ExtensionParams ℚ) := rfl

example : @_root_.Risch.GC.C6a.avgFinC = fun  {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] (Fs : FactorSystem K) (C : Curve) (B : OrderBasis)
    (R : BElt) (z : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)) (πj : Poly K) =>
  (((z.places.mapM fun w => readFinC C B R (ofK w)).map fun rs => M3.avgInfK Fs z rs πj) : Option (List K)) := rfl

example : @_root_.Risch.GC.C6a.avgInfC = fun  {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] (Fs : FactorSystem K) (C : Curve) (B : OrderBasis)
    (R : BElt) (z : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)) (πj : Poly K) =>
  (((z.places.mapM fun w => readInfC C B R (ofK w)).map fun rs => M3.avgInfK Fs z rs πj) : Option (List K)) := rfl

example : @_root_.Risch.GC.C6a.resDivCK = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) (i : ℕ)
    [Fact (Irreducible (resFieldC C B mc R i).poly)] =>
  ((do
  let P := resFieldC C B mc R i
  let Fs := F P
  let dR := ((resFactorsC C B mc R).getD i 0).natDegree
  let (_, mci) ← Risch.GC.R2.finite C.atInf
  let s' ← resSuppC C B mc R
  let s := Risch.GC.C6a.bcSupp F P C mc mci s'
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  let avg ← (s'.fins.mapM fun z => (b2_facs Fs (mapP z.π)).mapM fun πj => avgFinC Fs C B R z πj).map
    List.flatten
  let avgI ← avgInfC Fs C B R s'.inf πI
  let m := M1.denLcmL ((avg.flatten ++ avgI).flatMap fun a => (List.range dR).map (crdK P a))
  pure (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)) : Option (ℕ × Risch.GC.K.WSuppK (NF (resFieldC C B mc R i)) Unit × List Mults)) := rfl

example : @_root_.Risch.GC.C4.resFinC = fun  (n : ℕ) (c : MaxCert) (r : BElt) =>
  ((let D := n * r.d.natDegree
  let p := CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
    (fun i => rFinC n c r (i : ℚ))
  pC (p.leadingCoeff)⁻¹ * p) : PQ) := rfl

example : @_root_.Risch.GC.C4.readFinC = fun  (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) =>
  ((let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let q := smul' w.μ T num (sinvT w.μ T (den.drop o))
  resFinAt C B R w q) : Option PQ) := rfl

example : @_root_.Risch.GC.C4.readInfC = fun  (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) =>
  ((let ic := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let wl := Risch.GC.C6c.liftWN C.atInf (Risch.GC.K.PlaceW.toK w)
    (((w.e : ℤ) + w.e * ic.1 + 1 - w.ys.length).toNat)
  let w : PlaceW := { w with ys := wl.ys, M := wl.M, z0 := wl.z0 }
  let As := ic.2
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  resInfAt C B R w (smul' w.μ T num (sinvT w.μ T den))) : Option PQ) := rfl

example : @_root_.Risch.GC.C4.resInfC = fun  (C : Curve) (B : OrderBasis) (R : BElt) =>
  ((match Risch.GC.R2.finite C.atInf with
  | none => none
  | some (Bi, mci) => do
    let ws := (fibreC2 F S C.atInf Bi mci pX).places.map ofK
    let zs ← ws.mapM fun w => (readInfC C B R w).map fun v => (w.μ, nred w.μ (pC (1 / (w.e : ℚ)) * v))
    let D := (zs.map fun p => p.1.natDegree).sum
    let p := CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
      (fun i => (zs.map fun p => normAt p.1 p.2 (i : ℚ)).prod)
    pure (pC (p.leadingCoeff)⁻¹ * p)) : Option PQ) := rfl

example : @_root_.Risch.GC.C4.resSuppC = fun  (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) =>
  ((match Risch.GC.R2.finite C.atInf with
  | none => none
  | some (Bi, mci) => some ⟨(Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1),
      fibreC2 F S C.atInf Bi mci pX⟩) : Option (Risch.GC.K.WSuppK ℚ (Risch.GC.IrrCert × Option Risch.NumField.ZCert))) := rfl

end C6a4Body

/-! C6c-1+2's statements (S1–S3, S4–S5, S6b, S6–S11), the signed draft's text (frozen-v5, §28.9–§28.16). Not pinned:
S12a `integral_of_genus0_MC0_resZero` and S12 `integral_of_genus0_MC0` (the genus-0 corollary stays unpinned until its
hypotheses are discharged, §28.12, §28.16). -/
section C6c12
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch
local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC6c12 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

-- C6c-1-S1 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem gC_val (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax inp.C B mc = true) :
    BElt.val inp.C B (gC inp B mc) = gF inp := by
  exact _root_.Risch.GC.C6c.gC_val inp hB

example : type_of% @gC_val = type_of% @_root_.Risch.GC.C6c.gC_val := rfl
#same_binders gC_val _root_.Risch.GC.C6c.gC_val

-- C6c-1-S2 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem residueFreeC_deriv (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (a : AlgAntider2) (h : residueFreeC inp B mc δ = .integral a) :
    a.blocks = [] ∧ rowAt0 a.v.den ≠ 0 ∧ (aeltVal0 inp.C a.v)′ = gF inp := by
  exact _root_.Risch.GC.C6c.residueFreeC_deriv inp hA hd a h

example : type_of% @residueFreeC_deriv = type_of% @_root_.Risch.GC.C6c.residueFreeC_deriv := rfl
#same_binders residueFreeC_deriv _root_.Risch.GC.C6c.residueFreeC_deriv

-- C6c-1-S3 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem residueFreeC_complete (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) :
    (∃ a, residueFreeC inp B mc δ = .integral a) ↔
      ∃ w : FF inp.C, w′ = BElt.val inp.C B (C3.hermC inp.C B (gC inp B mc)).r := by
  exact _root_.Risch.GC.C6c.residueFreeC_complete inp hA hn hl hd

example : type_of% @residueFreeC_complete = type_of% @_root_.Risch.GC.C6c.residueFreeC_complete := rfl
#same_binders residueFreeC_complete _root_.Risch.GC.C6c.residueFreeC_complete

-- C6c-2-S4 (the signed draft's text, as built in `Defs.lean`)
theorem prinOfC_check (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δs : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (pc : PCert K) (h : prinOfC C B mc Bi δs s m = some pc) :
    Risch.GC.K.checkPrinRest C B mc s m (M2.zeroOnK s) pc = true := by
  exact _root_.Risch.GC.C6c.prinOfC_check C B mc Bi δs s m pc h

example : type_of% @prinOfC_check = type_of% @_root_.Risch.GC.C6c.prinOfC_check := rfl
#same_binders prinOfC_check _root_.Risch.GC.C6c.prinOfC_check

-- C6c-2-S5 (the signed draft's text, as built in `Defs.lean`)
theorem prinOfC_sound (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K) (mc : MaxCert K) (Bi Bs : OrderBasis K)
    (mcs : MaxCert K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (pc : PCert K)
    (h : prinOfC C B mc Bi δs s m = some pc) :
    ∃ D E : Risch.GC.K.Divisor C, ⇑D = Risch.GC.K.wdivFun C s m ∧ ⇑E = Risch.GC.K.wdivFun C s (M2.zeroOnK s) ∧
      Risch.GC.K.PrincipalRel C D E (Risch.GC.K.aElem C B s pc) := by
  exact _root_.Risch.GC.C6c.prinOfC_sound S C B mc Bi Bs mcs δs s hs m pc h

example : type_of% @prinOfC_sound = type_of% @_root_.Risch.GC.C6c.prinOfC_sound := rfl
#same_binders prinOfC_sound _root_.Risch.GC.C6c.prinOfC_sound

-- C6c-2-S6b (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem absIrrDecide_one_length (C : Curve K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (h : R2.absIrrDecide C = .accept B mc Bi mci δ) : mc.one.length ≤ C.n := by
  exact _root_.Risch.GC.C6c.absIrrDecide_one_length C h

example : type_of% @absIrrDecide_one_length = type_of% @_root_.Risch.GC.C6c.absIrrDecide_one_length := rfl
#same_binders absIrrDecide_one_length _root_.Risch.GC.C6c.absIrrDecide_one_length

-- C6c-2-S6 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem prinOfC_complete (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δs : List ℤ} (hA : AC.checkAccept C B mc Bi mci δs = true)
    (hone : mc.one.length ≤ C.n) {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hp : precC C B Bi δs s m = true)
    (hpr : ∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧
      Risch.GC.K.PrincipalRel C E 0 a) :
    (prinOfC C B mc Bi δs s m).isSome := by
  exact _root_.Risch.GC.C6c.prinOfC_complete S C hA hone s hs m hm hp hpr

example : type_of% @prinOfC_complete = type_of% @_root_.Risch.GC.C6c.prinOfC_complete := rfl
#same_binders prinOfC_complete _root_.Risch.GC.C6c.prinOfC_complete

-- C6c-2-S7 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem liftSuppC_spec (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (N : ℕ) :
    Risch.GC.K.SuppFacts S C B mc Bs mcs (liftSuppC C s N) ∧
      (∀ m, Risch.GC.K.checkMults (liftSuppC C s N) m = Risch.GC.K.checkMults s m) ∧
      (∀ m, Risch.GC.K.wdivFun C (liftSuppC C s N) m = Risch.GC.K.wdivFun C s m) ∧
      (liftSuppC C s N).fins.map (·.π) = s.fins.map (·.π) ∧
      (∀ fw ∈ (liftSuppC C s N).fins, ∀ w ∈ fw.places, N ≤ w.ys.length) ∧
      ∀ w ∈ (liftSuppC C s N).inf.places, N ≤ w.ys.length := by
  exact _root_.Risch.GC.C6c.liftSuppC_spec S C s hs N

example : type_of% @liftSuppC_spec = type_of% @_root_.Risch.GC.C6c.liftSuppC_spec := rfl
#same_binders liftSuppC_spec _root_.Risch.GC.C6c.liftSuppC_spec

-- C6c-2-S8 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem precC_liftSuppC (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δs : List ℤ} (hA : AC.checkAccept C B mc Bi mci δs = true) {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (N : ℕ) (hN : precNC C B Bi δs s m ≤ N) :
    precC C B Bi δs (liftSuppC C s N) m = true := by
  exact _root_.Risch.GC.C6c.precC_liftSuppC S C hA s hs m hm N hN

example : type_of% @precC_liftSuppC = type_of% @_root_.Risch.GC.C6c.precC_liftSuppC := rfl
#same_binders precC_liftSuppC _root_.Risch.GC.C6c.precC_liftSuppC

-- C6c-2-S9 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem degWK_resDiv_eq_zero (C : Curve) [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hD : R2.absIrrDecide C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept C B mc Bi mci δ = true) (g : BElt)
    (hg : g.d ≠ 0) (hRT : ResThmC C Fact.out) :
    (C4.resRatC C B mc (C3.hermC C B g).r = true →
      ∀ m s Δ, C4.resDivC C B mc (C3.hermC C B g).r = some (m, s, Δ) → degWK s Δ = 0) ∧
      ∀ i, 2 ≤ ((C6a.resFactorsC C B mc (C3.hermC C B g).r).getD i 0).natDegree →
        ∀ [Fact (Irreducible (C6a.resFieldC C B mc (C3.hermC C B g).r i).poly)] m s mDs,
          C6a.resDivCK C B mc (C3.hermC C B g).r i = some (m, s, mDs) → ∀ Δ ∈ mDs, degWK s Δ = 0 := by
  exact _root_.Risch.GC.C6c.degWK_resDiv_eq_zero C hD hA g hg hRT

example : type_of% @degWK_resDiv_eq_zero = type_of% @_root_.Risch.GC.C6c.degWK_resDiv_eq_zero := rfl
#same_binders degWK_resDiv_eq_zero _root_.Risch.GC.C6c.degWK_resDiv_eq_zero

-- C6c-2-S10 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem integrateMC0_holds (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : integrateMC0 inp = .integral a) : (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  exact _root_.Risch.GC.C6c.integrateMC0_holds inp Ck L R a h

example : type_of% @integrateMC0_holds = type_of% @_root_.Risch.GC.C6c.integrateMC0_holds := rfl
#same_binders integrateMC0_holds _root_.Risch.GC.C6c.integrateMC0_holds

-- C6c-2-S11 (the signed draft's text, frozen-v5 `8b65a3ae…`)
theorem integrateMC0_refused (inp : AlgInput) (why : AlgRefuse) (h : integrateMC0 inp = .refused why) :
    why.Meaning (fun inp => SC inp ∧ genusMC inp = 0) inp := by
  exact _root_.Risch.GC.C6c.integrateMC0_refused inp why h

example : type_of% @integrateMC0_refused = type_of% @_root_.Risch.GC.C6c.integrateMC0_refused := rfl
#same_binders integrateMC0_refused _root_.Risch.GC.C6c.integrateMC0_refused

end C6c12

/-! C6c-1+2's definitions, as body pins (the body-pinning rule, §18.17): every definition of
`Risch/GC/C6c/Defs.lean` that a pinned statement names or that `integrateMC0` unfolds to (`integrateMC0` as amended by
D-C6c12-8: the `checkAccept` test), with `liftWN` by its two equations. -/
section C6c12Body
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch
local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC6c12B (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

example : @_root_.Risch.GC.C6c.SC = fun (inp : AlgInput) =>
  ((inp.Valid ∧ AbsIrr inp.C) : Prop) := rfl

example : @_root_.Risch.GC.C6c.yCoordsC = fun (n : ℕ) (B : OrderBasis) =>
  ((let e1 : List PQ := (List.range n).map fun l => if l = 1 then 1 else 0
  (List.range n).map fun k =>
    lget B.den k * mdet (M4.P3.colReplV (C3.nmT B n) n k e1) n / mdet (C3.nmT B n) n) : List PQ) := rfl

example : @_root_.Risch.GC.C6c.gC = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) =>
  ((⟨C2.toB inp.C.n mc (yCoordsC inp.C.n B) (yreduce inp.C.n inp.C.low inp.num), inp.den⟩) : BElt) := rfl

example : @_root_.Risch.GC.C6c.gF = fun (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] =>
  (((∑ i ∈ Finset.range inp.num.length,
      algebraMap (Polynomial ℚ) (FF inp.C) (tp (inp.num.getD i 0)) * yF inp.C ^ i) /
    algebraMap (Polynomial ℚ) (FF inp.C) (tp inp.den)) : FF inp.C) := rfl

example : @_root_.Risch.GC.C6c.antiCoordsC = fun (n : ℕ) (h : BElt) (us : List (ℕ × ℕ)) (cs : List ℚ) =>
  ((⟨(List.range n).map fun k => lget h.c k + h.d * ((List.range us.length).map fun t =>
      if (us.getD t (0, 0)).2 = k then pC (cs.getD t 0) * pX ^ (us.getD t (0, 0)).1 else 0).sum, h.d⟩) : BElt) := rfl

example : @_root_.Risch.GC.C6c.aeltOfB = fun (n : ℕ) (B : OrderBasis) (e : BElt) =>
  ((M1.bAElt n ⟨numPolyL B n e.c, e.d * denExcept B n n⟩) : AElt) := rfl

example : @_root_.Risch.GC.C6c.residueFreeC = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (δ : List ℤ) =>
  ((let hw := C3.hermC inp.C B (gC inp B mc)
  match C4b.sysC inp.C.n (C3.derivC inp.C B) hw.r δ with
  | (.sol cs, us) => .integral ⟨aeltOfB inp.C.n B (antiCoordsC inp.C.n hw.h us cs), []⟩
  | (.incons _, _) => .notElementary) : AlgResult2 inp) := rfl

example : @_root_.Risch.GC.C6c.rowAt0 = fun (a : List PQ) =>
  ((∑ j ∈ Finset.range a.length, Polynomial.C ((tp (a.getD j 0)).eval 0) * Polynomial.X ^ j) : Polynomial ℚ) := rfl

example : @_root_.Risch.GC.C6c.aeltVal0 = fun (C : Curve) [Fact (Irreducible C.toPolyK)] (e : AElt) =>
  (((∑ i ∈ Finset.range e.num.length, algebraMap (Polynomial ℚ) (FF C) (rowAt0 (e.num.getD i [])) * yF C ^ i) /
    algebraMap (Polynomial ℚ) (FF C) (rowAt0 e.den)) : FF C) := rfl

example : @_root_.Risch.GC.C6c.condFinC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B : OrderBasis K) (δ : Poly K) (w : Risch.GC.K.PlaceWK K W) (m : ℤ) (u : List (Poly K)) =>
  ((let b := Risch.GC.K.finBand C B δ w (-m) u
  (List.range b.1.toNat).flatMap fun k => resCoords w.μ (lget b.2.1 k)) : List K) := rfl

example : @_root_.Risch.GC.C6c.condAllC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B : OrderBasis K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (δ : Poly K) (u : List (Poly K)) =>
  (((s.fins.zip m.fin).flatMap fun fd => (fd.1.places.zip fd.2).flatMap fun wd => condFinC C B δ wd.1 wd.2 u) : List K) := rfl

example : @_root_.Risch.GC.C6c.uStarC = fun {K : Type} [Field K] [DecidableEq K] (n M : ℕ) (δs : List ℤ) (u : List (Poly K)) =>
  (((List.range n).map fun j => recip (lget u j) (((M : ℤ) - δs.getD j 0).toNat)) : List (Poly K)) := rfl

example : @_root_.Risch.GC.C6c.condAtInfC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) (Bi : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (lo : ℤ) (v : List (Poly K)) =>
  ((let T := max (w.M + 1) (w.ys.length + 1)
  let ns := w.elemSeries D Bi T v
  (List.range (((sord w.μ T ns.2 : ℕ) : ℤ) + lo).toNat).flatMap fun k => resCoords w.μ (lget ns.1 k)) : List K) := rfl

example : @_root_.Risch.GC.C6c.condInfC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) (u : List (Poly K)) =>
  (((s.inf.places.zip m.inf).flatMap fun wm =>
    condAtInfC C.atInf Bi wm.1 ((wm.1.e : ℤ) * ((M : ℤ) - dδ) + wm.2) (uStarC C.n M δs u)) : List K) := rfl

example : @_root_.Risch.GC.C6c.unkC = fun (n M : ℕ) (δs : List ℤ) =>
  (((List.range n).flatMap fun j => (List.range (((M : ℤ) - δs.getD j 0 + 1).toNat)).map fun l => (j, l)) : List (ℕ × ℕ)) := rfl

example : @_root_.Risch.GC.C6c.boundC = fun (dδ : ℕ) (m : Mults) =>
  ((((dδ : ℤ) - M4.P6.minInfP m).toNat) : ℕ) := rfl

example : @_root_.Risch.GC.C6c.invOfC = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (mc : MaxCert K) (u : List (Poly K)) (δ δ' : Poly K) (us' : List (ℕ × ℕ)) =>
  ((let n := C.n
  let Ps : List (List (Poly K)) := us'.map fun c => prodCoords n mc u (M2.monoUK n c.1 c.2)
  let rhs := lscale (δ * δ') mc.one
  let D2 := max (Ps.foldl (fun a P => max a (M2.maxDegK P)) 0) (M2.maxDegK rhs)
  let rows := n * (D2 + 1)
  let A : Matrix (Fin rows) (Fin us'.length) K := fun r c =>
    (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1))
  let b : Fin rows → K := fun r => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))
  match Risch.Linear.solveF rows us'.length A b with
  | .inr _ => none
  | .inl x => some (M2.combUK n us' fun c => if h : c < us'.length then x ⟨c, h⟩ else 0)) : Option (List (Poly K))) := rfl

example : @_root_.Risch.GC.C6c.prinOfC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) =>
  ((let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundC δ.natDegree m
  let us := unkC n M δs
  let col : ℕ × ℕ → List K := fun c =>
    condAllC C B s m δ (M2.monoUK n c.1 c.2) ++ condInfC C Bi δs s m M δ.natDegree (M2.monoUK n c.1 c.2)
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfC C mc u δ δ' (unkC n (boundC δ'.natDegree (M1.negM m)) δs) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C B mc s m (M2.zeroOnK s) pc then some pc else none) : Option (PCert K)) := rfl

example : @_root_.Risch.GC.C6c.kMaxC = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) (δs : List ℤ) (M : ℕ) =>
  ((let n := C.n
  (List.range n).foldl (fun a i => max a ((List.range n).foldl (fun b j =>
    max b (((M : ℤ) - δs.getD j 0).toNat + (denExcept B n j).natDegree + (lget (B.num.getD j []) i).natDegree)) 0 +
      C.infExp * i)) 0) : ℕ) := rfl

example : @_root_.Risch.GC.C6c.precC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) =>
  ((let δ := piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2)
  let M := boundC δ.natDegree m
  let Q := δ * denExcept B C.n C.n
  ((s.fins.zip m.fin).all fun fd => (fd.1.places.zip fd.2).all fun wd =>
    (Risch.GC.K.finBand C B δ wd.1 (-wd.2) []).2.2 && (Risch.GC.K.finBand C B δ wd.1 0 []).2.2) &&
  (s.inf.places.zip m.inf).all fun wm =>
    let T := max (wm.1.M + 1) (wm.1.ys.length + 1)
    let o := sord wm.1.μ T (wm.1.elemSeries C.atInf Bi T []).2
    decide (o < T) &&
    decide ((o : ℤ) + wm.1.e * ((M : ℤ) - δ.natDegree) + wm.2 ≤ wm.1.ys.length) &&
    decide ((wm.1.e : ℤ) * ((kMaxC C B δs M : ℤ) - Q.natDegree) + wm.2 < wm.1.ys.length)) : Bool) := rfl

example : @_root_.Risch.GC.C6c.precNC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) =>
  ((let δ := piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2)
  let M := boundC δ.natDegree m
  let Q := δ * denExcept B C.n C.n
  let dA := denExcept B C.n C.n
  let dI := denExcept Bi C.n C.n
  let fin : List ℕ := (s.fins.zip m.fin).flatMap fun fd => (fd.1.places.zip fd.2).map fun wd =>
    ((((wd.1.e * (C2.vpi fd.1.π dA + C2.vpi fd.1.π δ) : ℕ) : ℤ) + max wd.2 0 + wd.1.e).toNat)
  let inf : List ℕ := (s.inf.places.zip m.inf).map fun wm =>
    max ((((wm.1.e * C2.vpi pXK dI : ℕ) : ℤ) + (wm.1.e : ℤ) * ((M : ℤ) - δ.natDegree) + wm.2 + 1).toNat)
      (((wm.1.e : ℤ) * ((kMaxC C B δs M : ℤ) - Q.natDegree) + wm.2 + 1).toNat)
  (fin ++ inf).foldl max 0) : ℕ) := rfl

example : @_root_.Risch.GC.C6c.liftW1 = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) (w : Risch.GC.K.PlaceWK K W) =>
  ((let w1 : Risch.GC.K.PlaceWK K W := { w with ys := w.ys ++ [w.z0], M := w.M + 1 }
  let G := w1.G D (w1.M + 2)
  { w1 with z0 := nred w.μ (-(lget (G.getD 0 []) w1.M) * w.dinv) }) : Risch.GC.K.PlaceWK K W) := rfl

example : @_root_.Risch.GC.C6c.liftSuppC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (s : Risch.GC.K.WSuppK K W) (N : ℕ) =>
  ((⟨s.fins.map fun fw => { fw with places := fw.places.map fun w => liftWN C w N },
    { s.inf with places := s.inf.places.map fun w => liftWN C.atInf w N }⟩) : Risch.GC.K.WSuppK K W) := rfl

example : @_root_.Risch.GC.C6c.aeltOfBK = fun {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (n : ℕ) (B : OrderBasis (NF P)) (u : List (Poly (NF P))) (δ : Poly (NF P)) =>
  ((aeltOfK (numPolyL B n u) (δ * denExcept B n n)) : AElt) := rfl

example : @_root_.Risch.GC.C6c.remC = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) =>
  (((C3.hermC inp.C B (gC inp B mc)).r) : BElt) := rfl

example : @_root_.Risch.GC.C6c.rbFactorC0 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) (i : ℕ) [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)] =>
  ((let P := C6a.resFieldC inp.C B mc (remC inp B mc) i
  let CK := inp.C.baseChange (NF P)
  let BK : OrderBasis (NF P) := OrderBasis.bc B
  let mcK : MaxCert (NF P) := MaxCert.bc mc
  let BiK : OrderBasis (NF P) := OrderBasis.bc Bi
  match C6a.resDivCK inp.C B mc (remC inp B mc) i with
  | none => .noOrder
  | some (m, s, mDs) =>
    let ds : List (ℕ × Mults) := mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
    if ds.any (fun gd => degWK s gd.2 != 0) then .notPrin
    else
      let s' := liftSuppC CK s ((ds.map fun gd => precNC CK BK BiK δ s gd.2).foldl max 0)
      let us := ds.map fun gd => (prinOfC CK BK mcK BiK δ s' gd.2).map fun pc =>
        aeltOfBK inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
      if us.all Option.isSome then .ok m 1 (ds.map (·.1)) (us.map (·.getD default)) else .notPrin) : RBOut) := rfl

example : @_root_.Risch.GC.C6c.rbAtC0 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) (i : ℕ) =>
  ((let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
    haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    rbFactorC0 inp B mc Bi δ i
  else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder) : RBOut) := rfl

example : @_root_.Risch.GC.C6c.logBlocksC0 = fun (Rs : List PQ) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ)) (us : List (List AElt)) =>
  (((List.range Rs.length).filterMap fun i =>
    if 2 ≤ (Rs.getD i 0).natDegree then
      some (Rs.getD i 0, logEntries (Rs.getD i 0).natDegree (cs.getD i []) (ms.getD i 1) (Ns.getD i 1)
        (gs.getD i []) (us.getD i []))
    else none) : List (PQ × List (PQ × AElt))) := rfl

example : @_root_.Risch.GC.C6c.rbBranchC0 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) =>
  ((let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  match psiOf C4.F Rs with
  | none => .refused .outOfScope
  | some cs =>
    let outs := (List.range Rs.length).map (rbAtC0 inp B mc Bi δ)
    if outs.any RBOut.isNoOrder then .refused .outOfScope
    else if outs.any RBOut.isNotPrin then .notElementary
    else
      let lb := logBlocksC0 Rs cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
        (outs.map RBOut.usOf)
      match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp lb))) B mc δ with
      | .integral a => .integral ⟨a.v, a.blocks ++ lb⟩
      | .notElementary => .notElementary
      | .refused why => .refused why) : AlgResult2 inp) := rfl

example : @_root_.Risch.GC.C6c.ratBranchC0 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) =>
  ((match C4.resDivC inp.C B mc (remC inp B mc) with
  | none => .refused .outOfScope
  | some (m, s, Δ) =>
    let g := scaleOf Δ
    let m₁ := divMults g Δ
    if degWK s m₁ != 0 then .notElementary
    else
      let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s m₁)
      match prinOfC inp.C B mc Bi δ s' m₁ with
      | none => .notElementary
      | some pc =>
        let bs : List (PQ × List (PQ × AElt)) :=
          [(pX, [(pC ((g : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]
        match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))) B mc δ with
        | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
        | .notElementary => .notElementary
        | .refused why => .refused why) : AlgResult2 inp) := rfl

example : @_root_.Risch.GC.C6c.genusMC = fun (inp : AlgInput) =>
  ((match R2.absIrrDecide inp.C with
  | .accept _ _ _ _ δ => C5c.genusC δ
  | _ => 0) : ℕ) := rfl

example : @_root_.Risch.GC.C6c.CG5C = fun (C : Curve) (hC : Irreducible C.toPolyK) =>
  ((haveI : Fact (Irreducible C.toPolyK) := ⟨hC⟩
  ∀ B mc Bi mci δ, R2.absIrrDecide C = .accept B mc Bi mci δ → ∀ g : BElt, g.d ≠ 0 →
    C4.resZeroC C B mc (C3.hermC C B g).r = true → ∃ w : FF C, w′ = BElt.val C B (C3.hermC C B g).r) : Prop) := rfl

example : @_root_.Risch.GC.C6c.ResThmC = fun (C : Curve) (hC : Irreducible C.toPolyK) =>
  ((haveI : Fact (Irreducible C.toPolyK) := ⟨hC⟩
  ∀ B mc Bi mci δ, R2.absIrrDecide C = .accept B mc Bi mci δ → ∀ g : BElt, g.d ≠ 0 →
    ∀ s, C4.resSuppC C B mc (C3.hermC C B g).r = some s →
    ∀ qs qi, s.fins.mapM (fun fw => fw.places.mapM fun w => C4.readFinC C B (C3.hermC C B g).r (C4.ofK w)) = some qs →
      s.inf.places.mapM (fun w => C4.readInfC C B (C3.hermC C B g).r (C4.ofK w)) = some qi →
      ((s.fins.zip qs).map fun fv => ((fv.1.places.zip fv.2).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum).sum +
        ((s.inf.places.zip qi).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum = 0) : Prop) := rfl

example : @_root_.Risch.GC.C6c.integrateMC0 = fun (inp : AlgInput) =>
  ((if inp.C.Valid = false then .refused .invalidCurve else
  if inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0 then
      if C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
      else if C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC0 inp B mc Bi δ
      else rbBranchC0 inp B mc Bi δ
    else .refused .outOfScope
  | _ => .refused .outOfScope) : AlgResult2 inp) := rfl

-- `liftWN` (structural recursion) by its two equations, which determine it.
example {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) (w : Risch.GC.K.PlaceWK K W) :
    liftWN D w 0 = w := rfl

example {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) (w : Risch.GC.K.PlaceWK K W) (k : ℕ) :
    liftWN D w (k + 1) = liftWN D (liftW1 D w) k := rfl

end C6c12Body

/-! C6c-6's statements (S1–S3, S5–S13; S4 was dropped, §28.19), the signed draft's text (frozen-v3 `d7b1a519…`, §28.17–§28.21),
with the draft's section variables. -/
section C6c6
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch
local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC6c6 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Semantic
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

-- C6c-6-S1 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem resDivC_res [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (R : AlgReal inp Ck L) (p : DPlace Ck L) (Q : Risch.GC.K.Place inp.C) (e : ℕ) (hpQ : DOverC R p Q e) :
    (m : Ck) * p.res R.gVal = (e : Ck) * (Risch.GC.K.wdivFun inp.C s Δ Q : Ck) := by
  exact _root_.Risch.GC.C6c.resDivC_res hC hA hd hrat hs R p Q e hpQ

example : type_of% @resDivC_res = type_of% @_root_.Risch.GC.C6c.resDivC_res := rfl
#same_binders resDivC_res _root_.Risch.GC.C6c.resDivC_res

-- C6c-6-S2 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem resDivCK_res [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (k : ℕ) (hk : k < mDs.length)
    (R : AlgReal inp Ck L) (τ : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i) →+* Ck) (p : DPlace Ck L)
    (Q : Risch.GC.K.Place (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))) (e : ℕ)
    (hpQ : DOverK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) R τ p Q e) :
    ∃ a : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i), τ a = avgOver (τ NF.gen) (p.res R.gVal) ∧
      (m : ℚ) * crdK (C6a.resFieldC inp.C B mc (remC inp B mc) i) a k =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
          (mDs.getD k default) Q : ℚ) := by
  exact _root_.Risch.GC.C6c.resDivCK_res hC hA hd i hi h2 hs k hk R τ p Q e hpQ

example : type_of% @resDivCK_res = type_of% @_root_.Risch.GC.C6c.resDivCK_res := rfl
#same_binders resDivCK_res _root_.Risch.GC.C6c.resDivCK_res

-- C6c-6-S3 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem residueFree_of_resZeroC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hz : C4.resZeroC inp.C B mc (remC inp B mc) = true)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.res R.gVal = 0 := by
  exact _root_.Risch.GC.C6c.residueFree_of_resZeroC hC hA hd hz R p

example : type_of% @residueFree_of_resZeroC = type_of% @_root_.Risch.GC.C6c.residueFree_of_resZeroC := rfl
#same_binders residueFree_of_resZeroC _root_.Risch.GC.C6c.residueFree_of_resZeroC

-- C6c-6-S5 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem const_of_order_zeroC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (R : AlgReal inp Ck L) (w : L) (hw : w ≠ 0) (hord : ∀ p : DPlace Ck L, (p.φ w).order = 0) : w′ = 0 := by
  exact _root_.Risch.GC.C6c.const_of_order_zeroC hC hA R w hw hord

example : type_of% @const_of_order_zeroC = type_of% @_root_.Risch.GC.C6c.const_of_order_zeroC := rfl
#same_binders const_of_order_zeroC _root_.Risch.GC.C6c.const_of_order_zeroC

-- C6c-6-S6 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem elementary_iff_of_residueFree_C [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  exact _root_.Risch.GC.C6c.elementary_iff_of_residueFree_C hC hA R h0

example : type_of% @elementary_iff_of_residueFree_C = type_of% @_root_.Risch.GC.C6c.elementary_iff_of_residueFree_C := rfl
#same_binders elementary_iff_of_residueFree_C _root_.Risch.GC.C6c.elementary_iff_of_residueFree_C

-- C6c-6-S7 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem antideriv_descentC [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) (R : AlgReal inp Ck L)
    (z : FF inp.C) (h : ∃ v : L, v′ = M1.embR R z) : ∃ w : FF inp.C, w′ = z := by
  exact _root_.Risch.GC.C6c.antideriv_descentC hC R z h

example : type_of% @antideriv_descentC = type_of% @_root_.Risch.GC.C6c.antideriv_descentC := rfl
#same_binders antideriv_descentC _root_.Risch.GC.C6c.antideriv_descentC

end Semantic

section Degree
variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W]

-- C6c-6-S8 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem deg_wdiv_eq_degWK (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    C5c.Divisor.deg C D = degWK s m := by
  exact _root_.Risch.GC.C6c.deg_wdiv_eq_degWK S C s hs m hm D hD

example : type_of% @deg_wdiv_eq_degWK = type_of% @_root_.Risch.GC.C6c.deg_wdiv_eq_degWK := rfl
#same_binders deg_wdiv_eq_degWK _root_.Risch.GC.C6c.deg_wdiv_eq_degWK

end Degree

section Torsion
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

-- C6c-6-S9 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem torsion_of_elementary_CQ [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (D : Risch.GC.K.Divisor inp.C) (hD : ⇑D = Risch.GC.K.wdivFun inp.C s Δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel inp.C (N • D) 0 a := by
  exact _root_.Risch.GC.C6c.torsion_of_elementary_CQ hC hA hd hrat hs R hel D hD

example : type_of% @torsion_of_elementary_CQ = type_of% @_root_.Risch.GC.C6c.torsion_of_elementary_CQ := rfl
#same_binders torsion_of_elementary_CQ _root_.Risch.GC.C6c.torsion_of_elementary_CQ

-- C6c-6-S10 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem torsion_of_elementary_CK [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (k : ℕ) (hk : k < mDs.length)
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (D : Risch.GC.K.Divisor (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
      (mDs.getD k default)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (N • D) 0 a := by
  exact _root_.Risch.GC.C6c.torsion_of_elementary_CK hC hA hd i hi h2 hs k hk R hel D hD

example : type_of% @torsion_of_elementary_CK = type_of% @_root_.Risch.GC.C6c.torsion_of_elementary_CK := rfl
#same_binders torsion_of_elementary_CK _root_.Risch.GC.C6c.torsion_of_elementary_CK

-- C6c-6-S11 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem ratTail_residueFree [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ))
    (hdeg : degWK s (divMults (scaleOf Δ) Δ) = 0) {pc : PCert ℚ}
    (hpc : prinOfC inp.C B mc Bi δ (liftSuppC inp.C s (precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ)))
      (divMults (scaleOf Δ) Δ) = some pc)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - (([(pX, [(pC ((scaleOf Δ : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u,
      piPow ((liftSuppC inp.C s (precNC inp.C B Bi δ s (divMults (scaleOf Δ) Δ))).fins.map (·.π)) pc.aexp⟩)])] :
        List (PQ × List (PQ × AElt))).map (blockVal R)).sum) = 0 := by
  exact _root_.Risch.GC.C6c.ratTail_residueFree hC hA hd hrat hs hdeg hpc R p

example : type_of% @ratTail_residueFree = type_of% @_root_.Risch.GC.C6c.ratTail_residueFree := rfl
#same_binders ratTail_residueFree _root_.Risch.GC.C6c.ratTail_residueFree

-- C6c-6-S12 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem rbTail_residueFree [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) {cs : List (List PQ)}
    (hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (hcs : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) = some cs)
    (hout : ∀ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
      (rbAtC0 inp B mc Bi δ i).isNoOrder = false ∧ (rbAtC0 inp B mc Bi δ i).isNotPrin = false)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - ((logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.mOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.NOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.gsOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map
        RBOut.usOf)).map (blockVal R)).sum) = 0 := by
  exact _root_.Risch.GC.C6c.rbTail_residueFree hC hA hd hnl hcs hout R p

example : type_of% @rbTail_residueFree = type_of% @_root_.Risch.GC.C6c.rbTail_residueFree := rfl
#same_binders rbTail_residueFree _root_.Risch.GC.C6c.rbTail_residueFree

end Torsion

-- C6c-6-S13 (the signed draft's text, frozen-v3 `d7b1a519…`)
theorem integrateMC0_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (integrateMC0 inp).Holds R := by
  exact _root_.Risch.GC.C6c.integrateMC0_sound inp Ck L R

example : type_of% @integrateMC0_sound = type_of% @_root_.Risch.GC.C6c.integrateMC0_sound := rfl
#same_binders integrateMC0_sound _root_.Risch.GC.C6c.integrateMC0_sound

end C6c6

/-! C6c-6's new definition, as a body pin (the body-pinning rule, §18.17): D1 `DOverC`, the only definition the
pinned statements name that C6c-6 adds. -/
section C6c6Body
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch

example : @_root_.Risch.GC.C6c.DOverC = fun {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (P : Risch.GC.K.Place inp.C) (e : ℕ) =>
  ((1 ≤ e ∧ ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Risch.GC.K.Place.val inp.C P a = WithZero.exp (-j) →
    (p.φ (M1.embR R a)).order = (e : ℤ) * j) : Prop) := rfl

end C6c6Body

/-! C6c-4's statements (S1–S4, S8–S10; S5–S7 moved to C6c-4b, §28.24), the signed draft's text (frozen-v1
`e75550d4…`, §28.24), with the draft's section variables. -/
section C6c4
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField Risch.GC.C6c.Srch
local notation "tp" => CPolynomial.toPoly

section Comap
variable {K K' : Type} [Field K] [Field K']

-- C6c-4-S8 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem comapF_realizes (ι : K →+* K') (R : DegOnePrime K') [Fact R.p.Prime] (σ : K' →+* ℚ_[R.p])
    (h : R.Realizes σ) : (comapF ι R).Realizes (σ.comp ι) := by
  exact _root_.Risch.GC.C6c.Srch.comapF_realizes ι R σ h

example : type_of% @comapF_realizes = type_of% @_root_.Risch.GC.C6c.Srch.comapF_realizes := rfl
#same_binders comapF_realizes _root_.Risch.GC.C6c.Srch.comapF_realizes

end Comap

section Search
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] {W : Type} [Inhabited W]

-- C6c-4-S1 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem primeTestAt_sound (ι : K →+* K') (R' : DegOnePrime K') [Fact R'.p.Prime] (σ' : K' →+* ℚ_[R'.p])
    (hR : R'.Realizes σ') (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {Bs : OrderBasis K} {mcs : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true)
    (h : primeTestAt ι R' C B mc Bi mci Bs mcs δ s m xA yA a = true) :
    R'.p ≠ 2 ∧
      Risch.GC.C6.goodRedCK R' (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ
        = true ∧
      redGateC (comapF ι R') C B mc Bi mci Bs mcs δ s m = true ∧ (comapF ι R').Realizes (σ'.comp ι) ∧
      checkPtAK C.n (CM.mapMC ι mc) xA a = true ∧ pIntK R' xA = true ∧ (∀ i, pIntK R' (a.getD i 0) = true) ∧
      (discBK C.n (CM.mapMC ι mc)).eval xA ≠ 0 ∧
      checkTubeK R' C.n (CM.mapMC ι mc) xA a (epsC R' C.n (CM.mapMC ι mc) xA a) = true ∧
      checkSepK R' C.n (CM.mapMC ι mc) xA a (epsC R' C.n (CM.mapMC ι mc) xA a)
        (thetaC R' C.n (epsC R' C.n (CM.mapMC ι mc) xA a)) (etaC C.n (epsC R' C.n (CM.mapMC ι mc) xA a)) = true ∧
      leftInvPK R' (leftInvC R' (genusC δ) (taylorCKc (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) xA yA δ
        (genusC δ))) (taylorCK C.n (CM.mapMC ι mc) xA a δ (genusC δ)) (genusC δ) = true := by
  exact _root_.Risch.GC.C6c.Srch.primeTestAt_sound ι R' σ' hR C hA s m xA yA a hbase h

example : type_of% @primeTestAt_sound = type_of% @_root_.Risch.GC.C6c.Srch.primeTestAt_sound := rfl
#same_binders primeTestAt_sound _root_.Risch.GC.C6c.Srch.primeTestAt_sound

end Search

section Complete
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (R : DegOnePrime K) [Fact R.p.Prime]

-- C6c-4-S2 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem epsC_tube {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (C : Curve K) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true) (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : R.res ((discBK C.n mc).eval xA) ≠ 0) :
    checkTubeK R C.n mc xA a (epsC R C.n mc xA a) = true := by
  exact _root_.Risch.GC.C6c.Srch.epsC_tube R hR C hA hgood xA a hPA hxA ha hD

example : type_of% @epsC_tube = type_of% @_root_.Risch.GC.C6c.Srch.epsC_tube := rfl
#same_binders epsC_tube _root_.Risch.GC.C6c.Srch.epsC_tube

-- C6c-4-S3 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem sepC_of_tube {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (C : Curve K) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true) (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true) :
    checkSepK R C.n mc xA a ε (thetaC R C.n ε) (etaC C.n ε) = true := by
  exact _root_.Risch.GC.C6c.Srch.sepC_of_tube R hR C hA hgood xA a hPA hxA ha ε hε

example : type_of% @sepC_of_tube = type_of% @_root_.Risch.GC.C6c.Srch.sepC_of_tube := rfl
#same_binders sepC_of_tube _root_.Risch.GC.C6c.Srch.sepC_of_tube

-- C6c-4-S4 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem leftInvC_spec {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (g : ℕ) (M : List (List K)) (hlen : M.length = g)
    (hrow : ∀ r ∈ M, r.length = g) (hint : ∀ r ∈ M, ∀ q ∈ r, pIntK R q = true)
    (hdet : R.res (Risch.GC.K.detK M) ≠ 0) :
    leftInvPK R (leftInvC R g M) M g = true := by
  exact _root_.Risch.GC.C6c.Srch.leftInvC_spec R hR g M hlen hrow hint hdet

example : type_of% @leftInvC_spec = type_of% @_root_.Risch.GC.C6c.Srch.leftInvC_spec := rfl
#same_binders leftInvC_spec _root_.Risch.GC.C6c.Srch.leftInvC_spec

end Complete

section BaseNF
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

-- C6c-4-S9 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem exists_baseOKNF (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∃ x : ℕ, baseOKNF (P := P) C B mc δ x = true := by
  exact _root_.Risch.GC.C6c.Srch.exists_baseOKNF (P := P) C hn hl hA

example : type_of% @exists_baseOKNF = type_of% @_root_.Risch.GC.C6c.Srch.exists_baseOKNF := rfl
#same_binders exists_baseOKNF _root_.Risch.GC.C6c.Srch.exists_baseOKNF

-- C6c-4-S10 (the signed draft's text, frozen-v1 `e75550d4…`)
theorem xASearch_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    baseOKNF (P := P) C B mc δ (xASearch (P := P) C hn hl hA) = true ∧
      Risch.GC.C6a.checkFlat (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))
        (Risch.GC.C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))) = true ∧
      ∀ x < xASearch (P := P) C hn hl hA, baseOKNF (P := P) C B mc δ x = false := by
  exact _root_.Risch.GC.C6c.Srch.xASearch_spec (P := P) C hn hl hA

example : type_of% @xASearch_spec = type_of% @_root_.Risch.GC.C6c.Srch.xASearch_spec := rfl
#same_binders xASearch_spec _root_.Risch.GC.C6c.Srch.xASearch_spec

end BaseNF

end C6c4

/-! C6c-4's definitions, as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17): every C6c-4
definition the seven pinned statements name or unfold to (D1 `comapF`, `comapSys`; D2–D4 `liftZ`, `trRed`, `epsC`,
`thetaC`, `etaC`, `redMat`, `leftInvC`; D5 `baseCheckC`, `witTestAt`, `primeTestAt`, `primeTestC`; D7 `fibreNF`,
`fibFacNF`, `embOf`, `aOfY`, `curveNF`, `baseOKNF`, `xASearch`), and the C6c-3 definitions they reach through
`redGateC` (`RabW`, `irrZp`, `facZp`, `redP0`, `intP`, `redPlaceAt`, `redFibre`, `intPlace`, `intSuppC`,
`redSuppC`, `redAll`, `redGateC`). Not here: C6c-3's `ordTestC` (no C6c-4 statement reaches it; C6c-3's own
package pins it), and definitions of other trust bases (`goodRedCK`, `checkTubeK`, `checkSuppK`, `degWK`, …). -/
section C6c4Body
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial Risch.GC.C6c
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField Risch.GC.C6c.Srch
local notation "tp" => CPolynomial.toPoly

-- C6c-3's definitions reached through `redGateC`
example : Risch.GC.C6c.Ord.RabW = List (List ℤ × List ℤ) := rfl

example : @_root_.Risch.GC.C6c.Ord.irrZp = fun (p : ℕ) [Fact p.Prime] =>
  (({ check g w := g.leadingCoeff == 1 && decide (1 ≤ g.natDegree) && rabinCheck p g g.natDegree w
      produce g := Risch.AlgC.rabinWit p g
      sound g w h := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨hlc, hd⟩, hr⟩ := h
        have hm : (tp g).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
        exact Risch.NumField.irreducible_of_rabinCheck p g hm hd w hr
      complete g hlc hirr := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨⟨hlc, ?_⟩, Risch.AlgC.rabinWit_complete p g hlc hirr⟩
        rw [CPolynomial.natDegree_toPoly]
        exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr) }) :
    IrrCertSystem (ZMod p) RabW) := rfl

example : @_root_.Risch.GC.C6c.Ord.facZp = fun (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) =>
  ((if g.natDegree = 0 then [] else Risch.AlgC.berlekamp p (CPolynomial.C g.leadingCoeff⁻¹ * g)) :
    List (Poly (ZMod p))) := rfl

example : @_root_.Risch.GC.C6c.Ord.redP0 = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (a : Poly K) =>
  (((Risch.GC.C6.redPK R a).getD 0) : Poly (ZMod R.p)) := rfl

example : @_root_.Risch.GC.C6c.Ord.intP = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (a : Poly K) =>
  (((Risch.GC.C6.redPK R a).isSome) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.redPlaceAt = fun {K : Type} [Field K] {W : Type} (R : DegOnePrime K)
    [Fact R.p.Prime] (w : Risch.GC.K.PlaceWK K W) (μk πj : Poly (ZMod R.p)) =>
  (({ πIrr := Risch.AlgC.rabinWit R.p πj
      μ := μk
      μIrr := Risch.AlgC.rabinWit R.p μk
      α := redP0 R w.α
      e := w.e
      c := redP0 R w.c
      cinv := redP0 R w.cinv
      ys := w.ys.map (redP0 R)
      M := w.M
      z0 := redP0 R w.z0
      dinv := redP0 R w.dinv
      unif := w.unif.map (redP0 R)
      resgen := w.resgen.map (redP0 R) }) : Risch.GC.K.PlaceWK (ZMod R.p) RabW) := rfl

example : @_root_.Risch.GC.C6c.Ord.redFibre = fun {K : Type} [Field K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (n : ℕ) (mc0 : MaxCert (ZMod R.p)) (fw : Risch.GC.K.FibreWK K W)
    (ms : List ℤ) (πj : Poly (ZMod R.p)) =>
  ((let pl : List (ℕ × Poly (ZMod R.p) × ℤ) := ((fw.places.zip ms).zipIdx).flatMap fun pr =>
    ((facZp R.p (redP0 R pr.1.1.μ)).filter fun μk =>
      nred μk (sevalQ μk 1 πj [redP0 R pr.1.1.α]).head! == 0).map fun μk => (pr.2, μk, pr.1.2)
  let places := pl.map fun a => redPlaceAt R (fw.places.getD a.1 default) a.2.1 πj
  let sep := (Risch.GC.K.fibrePairs pl.length).map fun ab =>
    let A := pl.getD ab.1 (0, 0, 0)
    let Bq := pl.getD ab.2 (0, 0, 0)
    if A.1 = Bq.1 then polyAtCoords n mc0 A.2.1 ((fw.places.getD A.1 default).resgen.map (redP0 R))
    else (fw.sep.getD ((Risch.GC.K.fibrePairs fw.places.length).idxOf (A.1, Bq.1)) []).map (redP0 R)
  (⟨πj, places, sep⟩, pl.map (·.2.2))) : Risch.GC.K.FibreWK (ZMod R.p) RabW × List ℤ) := rfl

example : @_root_.Risch.GC.C6c.Ord.intPlace = fun {K : Type} [Field K] {W : Type} (R : DegOnePrime K)
    [Fact R.p.Prime] (w : Risch.GC.K.PlaceWK K W) =>
  ((([w.μ, w.α, w.c, w.cinv, w.z0, w.dinv] ++ w.ys ++ w.unif ++ w.resgen).all (intP R)) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.intSuppC = fun {K : Type} [Field K] {W : Type} (R : DegOnePrime K)
    [Fact R.p.Prime] (s : Risch.GC.K.WSuppK K W) =>
  (((s.fins ++ [s.inf]).all fun fw => intP R fw.π && fw.places.all (intPlace R) && fw.sep.all (·.all (intP R))) :
    Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.redSuppC = fun {K : Type} [Field K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (n : ℕ) (mc0 mci0 : MaxCert (ZMod R.p)) (s : Risch.GC.K.WSuppK K W)
    (m : Mults) =>
  ((let fs := (s.fins.zip m.fin).flatMap fun fm =>
    (facZp R.p (redP0 R fm.1.π)).map fun πj => redFibre R n mc0 fm.1 fm.2 πj
  let fi := redFibre R n mci0 s.inf m.inf pXK
  (⟨fs.map Prod.fst, fi.1⟩, ⟨fs.map Prod.snd, fi.2⟩)) : Risch.GC.K.WSuppK (ZMod R.p) RabW × Mults) := rfl

-- `redAll`, `redGateC` (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
example : @_root_.Risch.GC.C6c.Ord.redAll = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) =>
  ((do
    pure (← Risch.GC.C6.redCK R C, ← Risch.GC.C6.redBK R B, ← Risch.GC.C6.redMCK R mc, ← Risch.GC.C6.redBK R Bi,
      ← Risch.GC.C6.redMCK R mci, ← Risch.GC.C6.redBK R Bs, ← Risch.GC.C6.redMCK R mcs)) :
    Option (Curve (ZMod R.p) × OrderBasis (ZMod R.p) × MaxCert (ZMod R.p) × OrderBasis (ZMod R.p) ×
      MaxCert (ZMod R.p) × OrderBasis (ZMod R.p) × MaxCert (ZMod R.p))) := rfl

example : @_root_.Risch.GC.C6c.Ord.redGateC = fun {K : Type} [Field K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) =>
  ((R.p != 2 && C.n % R.p != 0 && Risch.GC.C6.goodRedCK R C B mc Bi mci δ && intSuppC R s &&
  match redAll R C B mc Bi mci Bs mcs with
  | some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) =>
    let sm := redSuppC R C0.n mc0 mcs0 s m
    decide (mc0.one.length ≤ C0.n) && Risch.GC.K.checkSuppK (irrZp R.p) C0 B0 mc0 Bs0 mcs0 sm.1 &&
      Risch.GC.K.checkMults sm.1 sm.2 && degWK sm.1 sm.2 == 0
  | none => false) : Bool) := rfl

-- C6c-4's definitions
example : @_root_.Risch.GC.C6c.Srch.comapF = fun {K K' : Type} (f : K → K') (R : DegOnePrime K') =>
  ((⟨R.p, fun a => R.isInt (f a), fun a => R.res (f a)⟩) : DegOnePrime K) := rfl

example : @_root_.Risch.GC.C6c.Srch.comapSys = fun {K K' : Type} [Field K] [Field K'] (ι : K →+* K')
    (D : DegOnePrimeSystem K') =>
  (({ find B n := comapF ι (D.find B n)
      prime := D.prime
      gt := D.gt
      cong := D.cong
      realizes B n := by
        have : Fact (D.find B n).p.Prime := ⟨D.prime B n⟩
        obtain ⟨σ, h⟩ := D.realizes B n
        exact ⟨σ.comp ι, _root_.Risch.GC.C6c.Srch.comapF_realizes ι _ σ h⟩
      cofinite n a ha := D.cofinite n (ι a) ((map_ne_zero ι).2 ha)
      least := D.least }) : DegOnePrimeSystem K) := rfl

example : @_root_.Risch.GC.C6c.Srch.liftZ = fun {K : Type} [Field K] (R : DegOnePrime K) (z : ZMod R.p) =>
  ((((z.val : ℕ) : K)) : K) := rfl

example : @_root_.Risch.GC.C6c.Srch.trRed = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K) (n : ℕ)
    (mc : MaxCert K) (xA : K) =>
  ((fun i j => R.res ((mget (trMK mc n) i j).eval xA)) : Matrix (Fin n) (Fin n) (ZMod R.p)) := rfl

example : @_root_.Risch.GC.C6c.Srch.epsC = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) =>
  ((match Risch.Linear.solve n n (trRed R n mc xA) (fun i => R.res (a.getD i 0)) with
  | .inl x => List.ofFn x
  | .inr _ => []) : List (ZMod R.p)) := rfl

example : @_root_.Risch.GC.C6c.Srch.thetaC = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] (n : ℕ) (ε : List (ZMod R.p)) =>
  (((List.range n).map fun i => CPolynomial.C (-(liftZ R (ε.getD i 0)))) : List (Poly K)) := rfl

example : @_root_.Risch.GC.C6c.Srch.etaC = fun {p : ℕ} (n : ℕ) (ε : List (ZMod p)) =>
  (((List.range n).map fun i => (if i = 0 then 1 else 0) - ε.getD i 0) : List (ZMod p)) := rfl

example : @_root_.Risch.GC.C6c.Srch.redMat = fun {K : Type} [Field K] (R : DegOnePrime K) (g : ℕ)
    (M : List (List K)) =>
  ((fun i j => R.res (sgetK (M.getD i []) j)) : Matrix (Fin g) (Fin g) (ZMod R.p)) := rfl

example : @_root_.Risch.GC.C6c.Srch.leftInvC = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (g : ℕ) (M : List (List K)) =>
  (((List.finRange g).map fun i =>
    match Risch.Linear.solve g g (redMat R g M).transpose (Pi.single i 1) with
    | .inl x => (List.ofFn x).map (liftZ R)
    | .inr _ => []) : List (List K)) := rfl

example : @_root_.Risch.GC.C6c.Srch.baseCheckC = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K)
    (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) (xA yA : K) (a : List K) =>
  ((checkPtAK C.n mc xA a && checkYA C B xA a yA && genericA C B mc xA yA &&
    Risch.GC.K.detK (taylorCKc C B mc xA yA δ (genusC δ)) != 0) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.witTestAt = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) (xA yA : K) (a : List K) =>
  ((let ε := epsC R C.n mc xA a
  let M := taylorCKc C B mc xA yA δ (genusC δ)
  pIntK R xA && a.all (pIntK R) && checkTubeK R C.n mc xA a ε &&
    checkSepK R C.n mc xA a ε (thetaC R C.n ε) (etaC C.n ε) &&
    leftInvPK R (leftInvC R (genusC δ) M) M (genusC δ)) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.primeTestAt = fun {K : Type} [Field K] [DecidableEq K] {K' : Type} [Field K']
    [DecidableEq K'] {W : Type} [Inhabited W] (ι : K →+* K') (R' : DegOnePrime K') [Fact R'.p.Prime] (C : Curve K)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K)
    (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K') =>
  ((R'.p != 2 &&
    Risch.GC.C6.goodRedCK R' (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ &&
    redGateC (comapF ι R') C B mc Bi mci Bs mcs δ s m &&
    witTestAt R' (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.primeTestC = fun {K : Type} [Field K] [DecidableEq K] {K' : Type} [Field K']
    [DecidableEq K'] {W : Type} [Inhabited W] (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (C : Curve K)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K)
    (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K') (b : ℕ) =>
  ((haveI : Fact (D'.find b k).p.Prime := ⟨D'.prime b k⟩
  primeTestAt ι (D'.find b k) C B mc Bi mci Bs mcs δ s m xA yA a) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.fibreNF = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) (x0 : ℚ) =>
  (((CPolynomial.X : Poly (NF P)) ^ C.n +
    ((List.range C.n).map fun i => CPolynomial.C (NF.ofRat ((lget C.low i).eval x0)) * CPolynomial.X ^ i).sum) :
    Poly (NF P)) := rfl

example : @_root_.Risch.GC.C6c.Srch.fibFacNF = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) (x0 : ℚ) =>
  ((((Risch.AlgC.F2.factorNF (fibreNF (P := P) C x0)).headD (CPolynomial.X, 1)).1) : Poly (NF P)) := rfl

example : @_root_.Risch.GC.C6c.Srch.embOf = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (q : Poly (NF P)) (f : Risch.GC.C6a.Flat) (h : Risch.GC.C6a.checkFlat q f = true) =>
  (({ toFun := Risch.GC.C6a.embNF (NF.ofCPoly f.β)
      map_one' := by
        obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
        rw [← hι, map_one]
      map_mul' x y := by
        obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
        rw [← hι, ← hι, ← hι, map_mul]
      map_zero' := by
        obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
        rw [← hι, map_zero]
      map_add' x y := by
        obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
        rw [← hι, ← hι, ← hι, map_add] }) : NF P →+* NF (Risch.GC.C6a.flatField f)) := rfl

example : @_root_.Risch.GC.C6c.Srch.aOfY = fun {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K)
    (xA yA : K) =>
  (((List.range C.n).map fun i =>
    ((List.range C.n).map fun r => (lget (B.num.getD i []) r).eval xA * yA ^ r).sum / (lget B.den i).eval xA) :
    List K) := rfl

example : @_root_.Risch.GC.C6c.Srch.curveNF = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) =>
  ((CM.mapC (algebraMap ℚ (NF P)) C) : Curve (NF P)) := rfl

example : @_root_.Risch.GC.C6c.Srch.baseOKNF = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) (B : OrderBasis) (mc : MaxCert) (δ : List ℤ) (x : ℕ) =>
  ((let q := fibFacNF (P := P) C x
  let f := Risch.GC.C6a.flattenNF q
  if h : Risch.GC.C6a.checkFlat q f = true then
    haveI := (Risch.GC.C6a.checkFlat_sound q f h).1
    let ι := embOf q f h
    let CK := CM.mapC ι (curveNF (P := P) C)
    let BK := CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) B)
    let mcK := CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mc)
    let yA : NF (Risch.GC.C6a.flatField f) := NF.ofCPoly f.α
    baseCheckC CK BK mcK δ (x : NF (Risch.GC.C6a.flatField f)) yA (aOfY CK BK (x : NF _) yA)
  else false) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Srch.xASearch = fun {P : CompPoly.Extension.ExtensionParams ℚ}
    [Fact (Irreducible P.poly)] (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) =>
  ((Nat.find (_root_.Risch.GC.C6c.Srch.exists_baseOKNF (P := P) C hn hl hA)) : ℕ) := rfl

end C6c4Body

/-! C6c-3's statements (S1–S9; S10, S11, S11c moved to C6c-3b and S12 to C6c-4b, §28.23), the signed draft's text
(frozen-v1 `b1673d6c…`), with the draft's section variables. -/
section C6c3
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial Risch.GC.C6c
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)
open Risch.GC.C6c.Ord

section Red
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

-- C6c-3-S1 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem redInst (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (C0 : Curve (ZMod R.p)) (hC0 : Risch.GC.C6.redCK R C = some C0)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (hpn : C.n % R.p ≠ 0) :
    Irreducible C0.toPolyK ∧ Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0) ∧
      Irreducible (redCurveK R C).toPolyK ∧ Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C)) := by
  exact _root_.Risch.GC.C6c.Ord.redInst R C B mc Bi mci δ C0 hC0 hgood hpn

example : type_of% @redInst = type_of% @_root_.Risch.GC.C6c.Ord.redInst := rfl
#same_binders redInst _root_.Risch.GC.C6c.Ord.redInst

-- C6c-3-S5 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem exists_ordTestC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) :
    ∃ k, ordTestC R C B mc Bi mci Bs mcs δ s m (k + 1) = true := by
  exact _root_.Risch.GC.C6c.Ord.exists_ordTestC R C B mc Bi mci Bs mcs δ s m h

example : type_of% @exists_ordTestC = type_of% @_root_.Risch.GC.C6c.Ord.exists_ordTestC := rfl
#same_binders exists_ordTestC _root_.Risch.GC.C6c.Ord.exists_ordTestC

-- C6c-3-S6 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem ordC_spec (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) :
    1 ≤ ordC R C B mc Bi mci Bs mcs δ s m h ∧
      ordTestC R C B mc Bi mci Bs mcs δ s m (ordC R C B mc Bi mci Bs mcs δ s m h) = true ∧
      ∀ N, 1 ≤ N → N < ordC R C B mc Bi mci Bs mcs δ s m h → ordTestC R C B mc Bi mci Bs mcs δ s m N = false := by
  exact _root_.Risch.GC.C6c.Ord.ordC_spec R C B mc Bi mci Bs mcs δ s m h

example : type_of% @ordC_spec = type_of% @_root_.Risch.GC.C6c.Ord.ordC_spec := rfl
#same_binders ordC_spec _root_.Risch.GC.C6c.Ord.ordC_spec

end Red

section Finite
variable {F : Type} [Field F] [DecidableEq F] [Finite F] [PerfectField F] (C : Curve F)
  [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)]

-- C6c-3-S2 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem finite_effective (d : ℤ) :
    {E : Risch.GC.K.Divisor C | 0 ≤ E ∧ Risch.GC.C5c.Divisor.deg C E = d}.Finite := by
  exact _root_.Risch.GC.C6c.Ord.finite_effective C d

example : type_of% @finite_effective = type_of% @_root_.Risch.GC.C6c.Ord.finite_effective := rfl
#same_binders finite_effective _root_.Risch.GC.C6c.Ord.finite_effective

-- C6c-3-S3 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem torsion_of_finite {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (D : Risch.GC.K.Divisor C)
    (hD : Risch.GC.C5c.Divisor.deg C D = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by
  exact _root_.Risch.GC.C6c.Ord.torsion_of_finite C hA D hD

example : type_of% @torsion_of_finite = type_of% @_root_.Risch.GC.C6c.Ord.torsion_of_finite := rfl
#same_binders torsion_of_finite _root_.Risch.GC.C6c.Ord.torsion_of_finite

end Finite

section Exact
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

-- C6c-3-S4 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem ordTestC_complete (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    (D0 : Risch.GC.K.Divisor C0)
    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2)
    (N : ℕ) (hN : 1 ≤ N) (hpr : ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 (N • D0) 0 φ) :
    ordTestC R C B mc Bi mci Bs mcs δ s m N = true := by
  exact _root_.Risch.GC.C6c.Ord.ordTestC_complete R C B mc Bi mci Bs mcs δ s m h hred D0 hD0 N hN hpr

example : type_of% @ordTestC_complete = type_of% @_root_.Risch.GC.C6c.Ord.ordTestC_complete := rfl
#same_binders ordTestC_complete _root_.Risch.GC.C6c.Ord.ordTestC_complete

-- C6c-3-S7 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem ordTestC_sound (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    (D0 : Risch.GC.K.Divisor C0)
    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2)
    (N : ℕ) (hT : ordTestC R C B mc Bi mci Bs mcs δ s m N = true) :
    ∃ φ : FF C0, Risch.GC.K.PrincipalRel C0 (N • D0) 0 φ := by
  exact _root_.Risch.GC.C6c.Ord.ordTestC_sound R C B mc Bi mci Bs mcs δ s m h hred D0 hD0 N hT

example : type_of% @ordTestC_sound = type_of% @_root_.Risch.GC.C6c.Ord.ordTestC_sound := rfl
#same_binders ordTestC_sound _root_.Risch.GC.C6c.Ord.ordTestC_sound

end Exact

section L9
variable {F F' : Type} [Field F] [DecidableEq F] [PerfectField F] [Field F'] [DecidableEq F'] [PerfectField F']

-- C6c-3-S8 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem principal_baseChange (C : Curve F) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)]
    (C' : Curve F') [Fact (Irreducible C'.toPolyK)] [Algebra.IsSeparable (RatFunc F') (FF C')]
    (ιF : FF C →+* FF C') (D : Risch.GC.K.Divisor C) (E : Risch.GC.K.Divisor C')
    (hpull : ∀ Q' : Risch.GC.K.Place C', ∃ Q : Risch.GC.K.Place C,
      (∀ z, Risch.GC.K.Place.val C' Q' (ιF z) = Risch.GC.K.Place.val C Q z) ∧ E Q' = D Q)
    (N : ℕ) (φ : FF C) (h : Risch.GC.K.PrincipalRel C (N • D) 0 φ) :
    Risch.GC.K.PrincipalRel C' (N • E) 0 (ιF φ) := by
  exact _root_.Risch.GC.C6c.Ord.principal_baseChange C C' ιF D E hpull N φ h

example : type_of% @principal_baseChange = type_of% @_root_.Risch.GC.C6c.Ord.principal_baseChange := rfl
#same_binders principal_baseChange _root_.Risch.GC.C6c.Ord.principal_baseChange

-- C6c-3-S9 (the signed draft's text, frozen-v1 `b1673d6c…`)
theorem exists_ffRed (p : ℕ) [Fact p.Prime] (C0 : Curve (ZMod p)) [Fact (Irreducible C0.toPolyK)]
    [Algebra.IsSeparable (RatFunc (ZMod p)) (FF C0)]
    [Fact (Irreducible (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar p)) (FF (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0))] :
    ∃ ιF : FF C0 →+* FF (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0),
      RelMap0 (algebraMap (ZMod p) (Kbar p)) C0 (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0) ιF ∧
      ∀ Q' : Risch.GC.K.Place (CM.mapC (algebraMap (ZMod p) (Kbar p)) C0), ∃ Q : Risch.GC.K.Place C0,
        ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z := by
  exact _root_.Risch.GC.C6c.Ord.exists_ffRed p C0

example : type_of% @exists_ffRed = type_of% @_root_.Risch.GC.C6c.Ord.exists_ffRed := rfl
#same_binders exists_ffRed _root_.Risch.GC.C6c.Ord.exists_ffRed

end L9

end C6c3

/-! C6c-3's definitions, as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17): the C6c-3
definitions the nine pinned statements name that C6c-4's package does not already pin (D3a `ordTestC`, D4 `ordC`,
D5 `RelMap0`; and `goodInfCK`, new with §28.27 (A)). C6c-4's package pins the rest (`RabW`, `irrZp`, `facZp`, `redP0`, `intP`, `redPlaceAt`, `redFibre`,
`intPlace`, `intSuppC`, `redSuppC`, `redAll`, `redGateC`). Not here: the unsigned helper `hred_of_ordTestC_of`, and
definitions of other trust bases (`prinOfC`, `liftSuppC`, `precNC`, `goodRedCK`, `redCK`, `wdivFun`, …). -/
section C6c3Body
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial Risch.GC.C6c
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C6c.Ord

example : @_root_.Risch.GC.C6c.Ord.ordTestC = fun {K : Type} [Field K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (N : ℕ) =>
  ((match redAll R C B mc Bi mci Bs mcs with
  | some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) =>
    let sm := redSuppC R C0.n mc0 mcs0 s m
    let mN := Risch.AlgC.M1.Mults.smul (N : ℤ) sm.2
    (prinOfC C0 B0 mc0 Bi0 δ (liftSuppC C0 sm.1 (precNC C0 B0 Bi0 δ sm.1 mN)) mN).isSome
  | none => false) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.ordC = fun {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (h : redGateC R C B mc Bi mci Bs mcs δ s m = true) =>
  ((Nat.find (_root_.Risch.GC.C6c.Ord.exists_ordTestC R C B mc Bi mci Bs mcs δ s m h) + 1) : ℕ) := rfl

-- `goodInfCK` (new, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
example : @_root_.Risch.GC.C6c.Ord.goodInfCK = fun {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (C : Curve K) (Bs : OrderBasis K) (mcs : MaxCert K) =>
  ((match Risch.GC.C6.redCK R C, Risch.GC.C6.redBK R Bs, Risch.GC.C6.redMCK R mcs with
  | some C0, some Bs0, some mcs0 => Risch.GC.checkMaxAt C0.atInf Bs0 mcs0
  | _, _, _ => false) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Ord.RelMap0 = fun {F F' : Type} [Field F] [Field F'] (ι : F →+* F') (C : Curve F)
    (C' : Curve F') (ιF : FF C →+* FF C') =>
  ((ιF (xF C) = xF C' ∧ ιF (yF C) = yF C' ∧
    ∀ c : F, ιF (algebraMap F (FF C) c) = algebraMap F' (FF C') (ι c)) : Prop) := rfl

end C6c3Body


/-! C6c-4b's statements (ADR 0065 §28.25; draft v1 signed off by the lead 2026-12-18, sha256 `2e7882e2664a5e94…`,
`~/scratch/adr65/c6c/d4b/frozen-v1/Draft.lean`): L0, the series-reduction layer L1 (with L1-18 `checkPlaceK_red` as
fixed by `include hR in`, the lead 2026-12-19), the value lemma L2, the fibre algebra L3, and L4; as amended by
§28.27 (A) (the two-pair draft, `~/scratch/adr65/c6c/d2p/frozen-v1/Draft.lean`, signed off 2026-12-19:
`redGate_of_at`, `gateAt_cofinite`, the new `goodInfAt_cofinite` and `goodInf_eq`, S5 `redGate_cofinite`, S6
`primeTestC_cofinite`, `exists_primeTestC`, S7 `primeSearchC_spec`), with the draft's section variables. In a namespace
of their own (`primeSearchC_spec` is also C5's name). Not pinned: the draft's unnumbered `rfl` helpers
`elemSeries_snd` and `checkFibreK_eq`. -/
namespace C6c4b
open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord Risch.GC.C6c.Gate
local notation "tp" => CPolynomial.toPoly

section Prime
variable {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
  (hR : R.Realizes σ)

-- C6c-4b L0a (the signed draft's text, d4b frozen-v1)
theorem intP_iff (a : Poly K) : intP R a = true ↔ a ∈ PI (RedData.ofPrime R hR) := by
  exact _root_.Risch.GC.C6c.Gate.intP_iff R hR a

example : type_of% @intP_iff = type_of% @_root_.Risch.GC.C6c.Gate.intP_iff := rfl
#same_binders intP_iff _root_.Risch.GC.C6c.Gate.intP_iff

-- C6c-4b L0b
theorem redP0_eq {a : Poly K} (ha : a ∈ PI (RedData.ofPrime R hR)) :
    redP0 R a = rc (RedData.ofPrime R hR) a := by
  exact _root_.Risch.GC.C6c.Gate.redP0_eq R hR ha

example : type_of% @redP0_eq = type_of% @_root_.Risch.GC.C6c.Gate.redP0_eq := rfl
#same_binders redP0_eq _root_.Risch.GC.C6c.Gate.redP0_eq

-- C6c-4b L0d
theorem liftPZ_spec [CharZero K] (g : Poly (ZMod R.p)) (hg : g.leadingCoeff = 1) :
    liftPZ R g ∈ PI (RedData.ofPrime R hR) ∧ rc (RedData.ofPrime R hR) (liftPZ R g) = g ∧
      (liftPZ R g).natDegree = g.natDegree := by
  exact _root_.Risch.GC.C6c.Gate.liftPZ_spec R hR g hg

example : type_of% @liftPZ_spec = type_of% @_root_.Risch.GC.C6c.Gate.liftPZ_spec := rfl
#same_binders liftPZ_spec _root_.Risch.GC.C6c.Gate.liftPZ_spec

end Prime

section Layer
variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] {q : RedData K Fk}

-- C6c-4b L1-1
theorem rq_nred {μk : Poly Fk} (hk : (tp μk).Monic) (a : Poly Fk) : rq μk (nred μk a) = rq μk a := by
  exact _root_.Risch.GC.C6c.Gate.rq_nred hk a

example : type_of% @rq_nred = type_of% @_root_.Risch.GC.C6c.Gate.rq_nred := rfl
#same_binders rq_nred _root_.Risch.GC.C6c.Gate.rq_nred

-- C6c-4b L1-2
theorem nred_red {μ : Poly K} {μk : Poly Fk} (h : ModRed q μ μk) {a : Poly K} (ha : a ∈ PI q) :
    nred μ a ∈ PI q ∧ rq μk (rc q (nred μ a)) = rq μk (rc q a) := by
  exact _root_.Risch.GC.C6c.Gate.nred_red h ha

example : type_of% @nred_red = type_of% @_root_.Risch.GC.C6c.Gate.nred_red := rfl
#same_binders nred_red _root_.Risch.GC.C6c.Gate.nred_red

-- C6c-4b L1-3
theorem SRp_rcL (μk : Poly Fk) {u : List (Poly K)} (hu : IL q u) : SRp q μk u (rcL q u) := by
  exact _root_.Risch.GC.C6c.Gate.SRp_rcL μk hu

example : type_of% @SRp_rcL = type_of% @_root_.Risch.GC.C6c.Gate.SRp_rcL := rfl
#same_binders SRp_rcL _root_.Risch.GC.C6c.Gate.SRp_rcL

-- C6c-4b L1-3 (`SRp_nil`)
theorem SRp_nil (μk : Poly Fk) : SRp q μk [] [] := by
  exact _root_.Risch.GC.C6c.Gate.SRp_nil μk

example : type_of% @SRp_nil = type_of% @_root_.Risch.GC.C6c.Gate.SRp_nil := rfl
#same_binders SRp_nil _root_.Risch.GC.C6c.Gate.SRp_nil

-- C6c-4b L1-4
theorem SRp_sadd (μk : Poly Fk) (T : ℕ) {u u' : List (Poly K)} {v v' : List (Poly Fk)} (h : SRp q μk u v)
    (h' : SRp q μk u' v') : SRp q μk (sadd T u u') (sadd T v v') := by
  exact _root_.Risch.GC.C6c.Gate.SRp_sadd μk T h h'

example : type_of% @SRp_sadd = type_of% @_root_.Risch.GC.C6c.Gate.SRp_sadd := rfl
#same_binders SRp_sadd _root_.Risch.GC.C6c.Gate.SRp_sadd

-- C6c-4b L1-5
theorem SRp_smul' {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {u u' : List (Poly K)}
    {v v' : List (Poly Fk)} (h : SRp q μk u v) (h' : SRp q μk u' v') :
    SRp q μk (smul' μ T u u') (smul' μk T v v') := by
  exact _root_.Risch.GC.C6c.Gate.SRp_smul' hm T h h'

example : type_of% @SRp_smul' = type_of% @_root_.Risch.GC.C6c.Gate.SRp_smul' := rfl
#same_binders SRp_smul' _root_.Risch.GC.C6c.Gate.SRp_smul'

-- C6c-4b L1-6
theorem SRp_sevalQ {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {a : Poly K} (ha : a ∈ PI q)
    {xs : List (Poly K)} {xs' : List (Poly Fk)} (hx : SRp q μk xs xs') :
    SRp q μk (sevalQ μ T a xs) (sevalQ μk T (rc q a) xs') := by
  exact _root_.Risch.GC.C6c.Gate.SRp_sevalQ hm T ha hx

example : type_of% @SRp_sevalQ = type_of% @_root_.Risch.GC.C6c.Gate.SRp_sevalQ := rfl
#same_binders SRp_sevalQ _root_.Risch.GC.C6c.Gate.SRp_sevalQ

-- C6c-4b L1-7
theorem ZRp_zadd (μk : Poly Fk) (T : ℕ) {U U' : SZ K} {V V' : SZ Fk} (h : ZRp q μk U V) (h' : ZRp q μk U' V') :
    ZRp q μk (zadd T U U') (zadd T V V') := by
  exact _root_.Risch.GC.C6c.Gate.ZRp_zadd μk T h h'

example : type_of% @ZRp_zadd = type_of% @_root_.Risch.GC.C6c.Gate.ZRp_zadd := rfl
#same_binders ZRp_zadd _root_.Risch.GC.C6c.Gate.ZRp_zadd

-- C6c-4b L1-8
theorem ZRp_zmul {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {U U' : SZ K} {V V' : SZ Fk}
    (h : ZRp q μk U V) (h' : ZRp q μk U' V') : ZRp q μk (zmul μ T U U') (zmul μk T V V') := by
  exact _root_.Risch.GC.C6c.Gate.ZRp_zmul hm T h h'

example : type_of% @ZRp_zmul = type_of% @_root_.Risch.GC.C6c.Gate.ZRp_zmul := rfl
#same_binders ZRp_zmul _root_.Risch.GC.C6c.Gate.ZRp_zmul

-- C6c-4b L1-9
theorem sord_le_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {u : List (Poly K)}
    {v : List (Poly Fk)} (h : SRp q μk u v) : sord μ T u ≤ sord μk T v := by
  exact _root_.Risch.GC.C6c.Gate.sord_le_red hm T h

example : type_of% @sord_le_red = type_of% @_root_.Risch.GC.C6c.Gate.sord_le_red := rfl
#same_binders sord_le_red _root_.Risch.GC.C6c.Gate.sord_le_red

-- C6c-4b L1-10
theorem sord_red_eq {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (hk : 0 < (tp μk).natDegree) (T : ℕ)
    {u : List (Poly K)} {v : List (Poly Fk)} (h : SRp q μk u v) (hb : BezAt q μ T u) :
    sord μk T v = sord μ T u := by
  exact _root_.Risch.GC.C6c.Gate.sord_red_eq hm hk T h hb

example : type_of% @sord_red_eq = type_of% @_root_.Risch.GC.C6c.Gate.sord_red_eq := rfl
#same_binders sord_red_eq _root_.Risch.GC.C6c.Gate.sord_red_eq

-- C6c-4b L1-11
theorem nred_zero_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) {a : Poly K} {b : Poly Fk}
    (ha : a ∈ PI q) (hab : rq μk b = rq μk (rc q a)) (h0 : nred μ a = 0) : nred μk b = 0 := by
  exact _root_.Risch.GC.C6c.Gate.nred_zero_red hm ha hab h0

example : type_of% @nred_zero_red = type_of% @_root_.Risch.GC.C6c.Gate.nred_zero_red := rfl
#same_binders nred_zero_red _root_.Risch.GC.C6c.Gate.nred_zero_red

-- C6c-4b L1-12
theorem nred_one_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (hk : Irreducible (tp μk)) {a : Poly K}
    {b : Poly Fk} (ha : a ∈ PI q) (hab : rq μk b = rq μk (rc q a)) (h1 : nred μ a = 1) : nred μk b = 1 := by
  exact _root_.Risch.GC.C6c.Gate.nred_one_red hm hk ha hab h1

example : type_of% @nred_one_red = type_of% @_root_.Risch.GC.C6c.Gate.nred_one_red := rfl
#same_binders nred_one_red _root_.Risch.GC.C6c.Gate.nred_one_red

-- C6c-4b L1-13
theorem exists_bez {μ : Poly K} (hμ : Irreducible (tp μ)) (hm : (tp μ).Monic) {a : Poly K} (ha : nred μ a ≠ 0) :
    ∃ b : Poly K, nred μ (b * a) = 1 := by
  exact _root_.Risch.GC.C6c.Gate.exists_bez hμ hm ha

example : type_of% @exists_bez = type_of% @_root_.Risch.GC.C6c.Gate.exists_bez := rfl
#same_binders exists_bez _root_.Risch.GC.C6c.Gate.exists_bez

-- C6c-4b L1-14
theorem polyAtCoords_red (n : ℕ) {mc : MaxCert K} (hmc : IMC q mc) {g : Poly K} (hg : g ∈ PI q)
    (hdeg : (rc q g).natDegree = g.natDegree) {rg : List (Poly K)} (hrg : IL q rg) :
    IL q (Risch.AlgC.M2.polyAtCoords n mc g rg) ∧
      ∀ j, lget (Risch.AlgC.M2.polyAtCoords n (rcMC q mc) (rc q g) (rcL q rg)) j =
        rc q (lget (Risch.AlgC.M2.polyAtCoords n mc g rg) j) := by
  exact _root_.Risch.GC.C6c.Gate.polyAtCoords_red n hmc hg hdeg hrg

example : type_of% @polyAtCoords_red = type_of% @_root_.Risch.GC.C6c.Gate.polyAtCoords_red := rfl
#same_binders polyAtCoords_red _root_.Risch.GC.C6c.Gate.polyAtCoords_red

end Layer

section Place
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]
variable {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

-- C6c-4b L1-15
theorem bezR_iff (μ : Poly K) (T : ℕ) (u : List (Poly K)) : BezR R μ T u ↔ BezAt (RedData.ofPrime R hR) μ T u := by
  exact _root_.Risch.GC.C6c.Gate.bezR_iff R hR μ T u

example : type_of% @bezR_iff = type_of% @_root_.Risch.GC.C6c.Gate.bezR_iff := rfl
#same_binders bezR_iff _root_.Risch.GC.C6c.Gate.bezR_iff

-- C6c-4b L1-16
theorem ZRp_G (C : Curve K) {C0 : Curve (ZMod R.p)} (hC0 : Risch.GC.C6.redCK R C = some C0) (w : PlaceWK K W)
    (hw : intPlace R w = true) (μk πj : Poly (ZMod R.p)) (hm : ModRed (RedData.ofPrime R hR) w.μ μk) (T : ℕ) :
    ZRp (RedData.ofPrime R hR) μk (w.G C T) ((redPlaceAt R w μk πj).G C0 T) := by
  exact _root_.Risch.GC.C6c.Gate.ZRp_G R hR C hC0 w hw μk πj hm T

example : type_of% @ZRp_G = type_of% @_root_.Risch.GC.C6c.Gate.ZRp_G := rfl
#same_binders ZRp_G _root_.Risch.GC.C6c.Gate.ZRp_G

-- C6c-4b L1-17
theorem SRp_elemSeries (C : Curve K) (B : OrderBasis K) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (w : PlaceWK K W)
    (hw : intPlace R w = true) (μk πj : Poly (ZMod R.p)) (hm : ModRed (RedData.ofPrime R hR) w.μ μk) (T : ℕ)
    (u : List (Poly K)) (v : List (Poly (ZMod R.p))) (hu : IL (RedData.ofPrime R hR) u)
    (hv : ∀ j, lget v j = rc (RedData.ofPrime R hR) (lget u j)) :
    SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).1 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).1 ∧
      SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).2 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).2 := by
  exact _root_.Risch.GC.C6c.Gate.SRp_elemSeries R hR C B hC0 hB0 w hw μk πj hm T u v hu hv

example : type_of% @SRp_elemSeries = type_of% @_root_.Risch.GC.C6c.Gate.SRp_elemSeries := rfl
#same_binders SRp_elemSeries _root_.Risch.GC.C6c.Gate.SRp_elemSeries

-- C6c-4b L1-18 (the signed draft's text with `include hR in`, the lead's fix of 2026-12-19, §28.25)
include hR in
theorem checkPlaceK_red (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K) (π : Poly K) (w : PlaceWK K W)
    (h : checkPlaceK S C B π w = true) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (hw : intPlace R w = true)
    (μk πj : Poly (ZMod R.p)) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (tp μk))
    (hdvd : tp μk ∣ tp (redP0 R w.μ)) (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (tp πj))
    (hroot : nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! = 0) (hbez : PlaceBez R C B w) :
    checkPlaceK (irrZp R.p) C0 B0 πj (redPlaceAt R w μk πj) = true := by
  exact _root_.Risch.GC.C6c.Gate.checkPlaceK_red R hR S C B π w h hC0 hB0 hw μk πj hμk hμkirr hdvd hπj hπjirr hroot hbez

example : type_of% @checkPlaceK_red = type_of% @_root_.Risch.GC.C6c.Gate.checkPlaceK_red := rfl
#same_binders checkPlaceK_red _root_.Risch.GC.C6c.Gate.checkPlaceK_red

-- C6c-4b L1-19
theorem sepRow_red_diff (C : Curve K) (B : OrderBasis K) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (wi wj : PlaceWK K W)
    (hwi : intPlace R wi = true) (hwj : intPlace R wj = true) (u : List (Poly K)) (hu : ∀ x ∈ u, intP R x = true)
    (μa μb πj : Poly (ZMod R.p)) (ha : ModRed (RedData.ofPrime R hR) wi.μ μa)
    (hb : ModRed (RedData.ofPrime R hR) wj.μ μb) (hairr : Irreducible (tp μa)) (hbirr : Irreducible (tp μb))
    (hrow : sepRowK C B wi wj u = true) (hbi : PlaceBez R C B wi) (hbj : PlaceBez R C B wj)
    (hbn : BezR R wj.μ (max (wj.M + 1) (wj.ys.length + 1))
      (wj.elemSeries C B (max (wj.M + 1) (wj.ys.length + 1)) u).1) :
    sepRowK C0 B0 (redPlaceAt R wi μa πj) (redPlaceAt R wj μb πj) (u.map (redP0 R)) = true := by
  exact _root_.Risch.GC.C6c.Gate.sepRow_red_diff R hR C B hC0 hB0 wi wj hwi hwj u hu μa μb πj ha hb hairr hbirr hrow hbi hbj hbn

example : type_of% @sepRow_red_diff = type_of% @_root_.Risch.GC.C6c.Gate.sepRow_red_diff := rfl
#same_binders sepRow_red_diff _root_.Risch.GC.C6c.Gate.sepRow_red_diff

-- C6c-4b L1-20
theorem sepRow_red_same [CharZero K] (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts C B mc)
    (π : Poly K) (w : PlaceWK K W) (hw' : checkPlaceK S C B π w = true) {C0 : Curve (ZMod R.p)}
    {B0 : OrderBasis (ZMod R.p)} {mc0 : MaxCert (ZMod R.p)} (hC0 : Risch.GC.C6.redCK R C = some C0)
    (hB0 : Risch.GC.C6.redBK R B = some B0) (hmc0 : Risch.GC.C6.redMCK R mc = some mc0) (hw : intPlace R w = true)
    (μa μb πj : Poly (ZMod R.p)) (ha : ModRed (RedData.ofPrime R hR) w.μ μa)
    (hb : ModRed (RedData.ofPrime R hR) w.μ μb) (hairr : Irreducible (tp μa)) (hbirr : Irreducible (tp μb))
    (hab : μa ≠ μb) (hbez : PlaceBez R C B w) :
    sepRowK C0 B0 (redPlaceAt R w μa πj) (redPlaceAt R w μb πj)
      (Risch.AlgC.M2.polyAtCoords C.n mc0 μa (w.resgen.map (redP0 R))) = true := by
  exact _root_.Risch.GC.C6c.Gate.sepRow_red_same R hR S C hmax π w hw' hC0 hB0 hmc0 hw μa μb πj ha hb hairr hbirr hab hbez

example : type_of% @sepRow_red_same = type_of% @_root_.Risch.GC.C6c.Gate.sepRow_red_same := rfl
#same_binders sepRow_red_same _root_.Risch.GC.C6c.Gate.sepRow_red_same

end Place

section Value
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

-- C6c-4b L2-1
theorem resgen_value_conv {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B : OrderBasis K} {mc : MaxCert K} {w : PlaceWK K W} [Fact (Irreducible (tp w.μ))]
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    (hmax : Risch.GC.K.BasisFacts C B mc) (hμm : (tp w.μ).Monic) {T : ℕ} (hT : w.ys.length ≤ T)
    (u : List (Poly K)) (g : Poly K) (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)
    (hval : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax u)) = Risch.GC.K.ev w.μ g) :
    sord w.μ T (w.elemSeries C B T u).2 ≤ sord w.μ T (w.elemSeries C B T u).1 ∧
      nred w.μ (lget (w.elemSeries C B T u).1 (sord w.μ T (w.elemSeries C B T u).2) -
        g * lget (w.elemSeries C B T u).2 (sord w.μ T (w.elemSeries C B T u).2)) = 0 := by
  exact _root_.Risch.GC.C6c.Gate.resgen_value_conv hε hmax hμm hT u g h1 hval

example : type_of% @resgen_value_conv = type_of% @_root_.Risch.GC.C6c.Gate.resgen_value_conv := rfl
#same_binders resgen_value_conv _root_.Risch.GC.C6c.Gate.resgen_value_conv

-- C6c-4b L2-2
theorem polyAt_value_series [CharZero K] (S : IrrCertSystem K W) {C : Curve K} [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : Risch.GC.K.BasisFacts C B mc) {π : Poly K} {x : PlaceWK K W} (hx : checkPlaceK S C B π x = true)
    (g : Poly K) :
    sord x.μ (max (x.M + 1) (x.ys.length + 1))
        (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2 ≤
      sord x.μ (max (x.M + 1) (x.ys.length + 1))
        (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).1 ∧
    nred x.μ
      (lget (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).1
          (sord x.μ (max (x.M + 1) (x.ys.length + 1))
            (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2) -
        g * lget (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1))
            (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2
          (sord x.μ (max (x.M + 1) (x.ys.length + 1))
            (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1))
              (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2)) = 0 := by
  exact _root_.Risch.GC.C6c.Gate.polyAt_value_series S hmax hx g

example : type_of% @polyAt_value_series = type_of% @_root_.Risch.GC.C6c.Gate.polyAt_value_series := rfl
#same_binders polyAt_value_series _root_.Risch.GC.C6c.Gate.polyAt_value_series

end Value

section FibreF
variable {F : Type} [Field F] [DecidableEq F]

-- C6c-4b L3-1
theorem facZp_spec (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1) (hd : 1 ≤ g.natDegree)
    (hsq : Squarefree (tp g)) : IsFac g (facZp p g) := by
  exact _root_.Risch.GC.C6c.Gate.facZp_spec p g hg hd hsq

example : type_of% @facZp_spec = type_of% @_root_.Risch.GC.C6c.Gate.facZp_spec := rfl
#same_binders facZp_spec _root_.Risch.GC.C6c.Gate.facZp_spec

-- C6c-4b L3-2
theorem sevalQ_one_head (μk g a : Poly F) (hk : (tp μk).Monic) :
    nred μk (sevalQ μk 1 g [a]).head! = 0 ↔ tp μk ∣ (tp g).comp (tp a) := by
  exact _root_.Risch.GC.C6c.Gate.sevalQ_one_head μk g a hk

example : type_of% @sevalQ_one_head = type_of% @_root_.Risch.GC.C6c.Gate.sevalQ_one_head := rfl
#same_binders sevalQ_one_head _root_.Risch.GC.C6c.Gate.sevalQ_one_head

-- C6c-4b L3-3
theorem over_unique (P α μk : Poly F) (Lp : List (Poly F)) (hLp : IsFac P Lp) (hk : Irreducible (tp μk))
    (hroot : tp μk ∣ (tp P).comp (tp α)) : ∃! πj, πj ∈ Lp ∧ tp μk ∣ (tp πj).comp (tp α) := by
  exact _root_.Risch.GC.C6c.Gate.over_unique P α μk Lp hLp hk hroot

example : type_of% @over_unique = type_of% @_root_.Risch.GC.C6c.Gate.over_unique := rfl
#same_binders over_unique _root_.Risch.GC.C6c.Gate.over_unique

-- C6c-4b L3-4
theorem deg_dvd_of_over (μk πj α : Poly F) (hk : Irreducible (tp μk)) (hj : Irreducible (tp πj))
    (hj1 : πj.leadingCoeff = 1) (h : tp μk ∣ (tp πj).comp (tp α)) : πj.natDegree ∣ μk.natDegree := by
  exact _root_.Risch.GC.C6c.Gate.deg_dvd_of_over μk πj α hk hj hj1 h

example : type_of% @deg_dvd_of_over = type_of% @_root_.Risch.GC.C6c.Gate.deg_dvd_of_over := rfl
#same_binders deg_dvd_of_over _root_.Risch.GC.C6c.Gate.deg_dvd_of_over

-- C6c-4b L3-5
theorem fibreSum (m P α : Poly F) (L Lp : List (Poly F)) (f : ℕ) (hL : IsFac m L) (hLp : IsFac P Lp)
    (hroot : tp m ∣ (tp P).comp (tp α)) (hdeg : m.natDegree = f * P.natDegree)
    (hspan : ∀ l < m.natDegree, ∃ a : Fin f → F[X], tp m ∣ X ^ l - ∑ i, (a i).comp (tp α) * X ^ (i : ℕ))
    (πj : Poly F) (hπj : πj ∈ Lp) :
    ((L.filter fun μk => nred μk (sevalQ μk 1 πj [α]).head! == 0).map (·.natDegree)).sum = f * πj.natDegree := by
  exact _root_.Risch.GC.C6c.Gate.fibreSum m P α L Lp f hL hLp hroot hdeg hspan πj hπj

example : type_of% @fibreSum = type_of% @_root_.Risch.GC.C6c.Gate.fibreSum := rfl
#same_binders fibreSum _root_.Risch.GC.C6c.Gate.fibreSum

end FibreF

section FibreK
variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

-- C6c-4b L3-6
theorem exists_span (μ π α : Poly K) (hμ : Irreducible (tp μ)) (hπ : Irreducible (tp π))
    (hroot : tp μ ∣ (tp π).comp (tp α)) :
    π.natDegree ∣ μ.natDegree ∧ ∀ l, ∃ a : Fin (μ.natDegree / π.natDegree) → Poly K,
      tp μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp α) * X ^ (i : ℕ) := by
  exact _root_.Risch.GC.C6c.Gate.exists_span μ π α hμ hπ hroot

example : type_of% @exists_span = type_of% @_root_.Risch.GC.C6c.Gate.exists_span := rfl
#same_binders exists_span _root_.Risch.GC.C6c.Gate.exists_span

-- C6c-4b L3-7
theorem span_red (μ α : Poly K) (hμ : μ ∈ PI q) (hμm : (tp μ).Monic) (hα : α ∈ PI q) {f : ℕ} (l : ℕ)
    (a : Fin f → Poly K) (ha : ∀ i, a i ∈ PI q) (h : tp μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp α) * X ^ (i : ℕ)) :
    tp (rc q μ) ∣ X ^ l - ∑ i, (tp (rc q (a i))).comp (tp (rc q α)) * X ^ (i : ℕ) := by
  exact _root_.Risch.GC.C6c.Gate.span_red q μ α hμ hμm hα l a ha h

example : type_of% @span_red = type_of% @_root_.Risch.GC.C6c.Gate.span_red := rfl
#same_binders span_red _root_.Risch.GC.C6c.Gate.span_red

-- C6c-4b L3-8
theorem squarefree_red (μ a b : Poly K) (hμ : μ ∈ PI q) (ha : a ∈ PI q) (hb : b ∈ PI q)
    (hbez : a * μ + b * CPolynomial.derivative μ = 1) : Squarefree (tp (rc q μ)) := by
  exact _root_.Risch.GC.C6c.Gate.squarefree_red q μ a b hμ ha hb hbez

example : type_of% @squarefree_red = type_of% @_root_.Risch.GC.C6c.Gate.squarefree_red := rfl
#same_binders squarefree_red _root_.Risch.GC.C6c.Gate.squarefree_red

-- C6c-4b L3-9
theorem coprime_red (μ ν a b : Poly K) (hμ : μ ∈ PI q) (hν : ν ∈ PI q) (ha : a ∈ PI q) (hb : b ∈ PI q)
    (hbez : a * μ + b * ν = 1) : IsCoprime (tp (rc q μ)) (tp (rc q ν)) := by
  exact _root_.Risch.GC.C6c.Gate.coprime_red q μ ν a b hμ hν ha hb hbez

example : type_of% @coprime_red = type_of% @_root_.Risch.GC.C6c.Gate.coprime_red := rfl
#same_binders coprime_red _root_.Risch.GC.C6c.Gate.coprime_red

-- C6c-4b L3-10
theorem exists_bez_sep [CharZero K] (μ : Poly K) (hμ : Irreducible (tp μ)) :
    ∃ a b : Poly K, a * μ + b * CPolynomial.derivative μ = 1 := by
  exact _root_.Risch.GC.C6c.Gate.exists_bez_sep μ hμ

example : type_of% @exists_bez_sep = type_of% @_root_.Risch.GC.C6c.Gate.exists_bez_sep := rfl
#same_binders exists_bez_sep _root_.Risch.GC.C6c.Gate.exists_bez_sep

-- C6c-4b L3-10 (`exists_bez_coprime`)
theorem exists_bez_coprime (μ ν : Poly K) (hμ : Irreducible (tp μ)) (hν : Irreducible (tp ν))
    (hμm : μ.leadingCoeff = 1) (hνm : ν.leadingCoeff = 1) (hne : μ ≠ ν) :
    ∃ a b : Poly K, a * μ + b * ν = 1 := by
  exact _root_.Risch.GC.C6c.Gate.exists_bez_coprime μ ν hμ hν hμm hνm hne

example : type_of% @exists_bez_coprime = type_of% @_root_.Risch.GC.C6c.Gate.exists_bez_coprime := rfl
#same_binders exists_bez_coprime _root_.Risch.GC.C6c.Gate.exists_bez_coprime

end FibreK

section Gate
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

-- `goodInf_eq` (new, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem goodInf_eq (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K}
    {Bs : OrderBasis K} {mcs : MaxCert K} (hIC : IC (RedData.ofPrime R hR) C)
    (hg : goodInfCK R C Bs mcs = true) :
    Risch.GC.C6.redBK R Bs = some (rcB (RedData.ofPrime R hR) Bs) ∧
      Risch.GC.C6.redMCK R mcs = some (rcMC (RedData.ofPrime R hR) mcs) ∧
      Risch.GC.checkMaxAt (rcC (RedData.ofPrime R hR) C).atInf (rcB (RedData.ofPrime R hR) Bs)
        (rcMC (RedData.ofPrime R hR) mcs) = true := by
  exact _root_.Risch.GC.C6c.Gate.goodInf_eq R hR hIC hg

example : type_of% @goodInf_eq = type_of% @_root_.Risch.GC.C6c.Gate.goodInf_eq := rfl
#same_binders goodInf_eq _root_.Risch.GC.C6c.Gate.goodInf_eq

-- C6c-4b L4-1 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem redGate_of_at (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : Risch.AlgC.M2.degWK s m = 0) (hone : mc.one.length ≤ C.n)
    (hat : GateAt R C B mc Bi mci Bs mcs δ s) :
    redGateC R C B mc Bi mci Bs mcs δ s m = true := by
  exact _root_.Risch.GC.C6c.Gate.redGate_of_at R hR S C hA s hs m hm hdeg hone hat

example : type_of% @redGate_of_at = type_of% @_root_.Risch.GC.C6c.Gate.redGate_of_at := rfl
#same_binders redGate_of_at _root_.Risch.GC.C6c.Gate.redGate_of_at

-- C6c-4b L4-2 (the signed draft's text, d4b frozen-v1)
theorem cofinite_intP (Dsys : DegOnePrimeSystem K) (k : ℕ) (L : List (Poly K)) :
    ∃ b₀, ∀ b, b₀ ≤ b → ∀ a ∈ L,
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       intP (Dsys.find b k) a) = true := by
  exact _root_.Risch.GC.C6c.Gate.cofinite_intP Dsys k L

example : type_of% @cofinite_intP = type_of% @_root_.Risch.GC.C6c.Gate.cofinite_intP := rfl
#same_binders cofinite_intP _root_.Risch.GC.C6c.Gate.cofinite_intP

-- `goodInfAt_cofinite` (new, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem goodInfAt_cofinite (Dsys : DegOnePrimeSystem K) (k : ℕ) {C : Curve K} {Bs : OrderBasis K}
    {mcs : MaxCert K} (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) :
    ∃ b₀, ∀ b, b₀ ≤ b →
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       goodInfCK (Dsys.find b k) C Bs mcs) = true := by
  exact _root_.Risch.GC.C6c.Gate.goodInfAt_cofinite Dsys k hBs

example : type_of% @goodInfAt_cofinite = type_of% @_root_.Risch.GC.C6c.Gate.goodInfAt_cofinite := rfl
#same_binders goodInfAt_cofinite _root_.Risch.GC.C6c.Gate.goodInfAt_cofinite

-- C6c-4b L4-3 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem gateAt_cofinite (Dsys : DegOnePrimeSystem K) (k : ℕ) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K}
    {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) :
    ∃ b₀, ∀ b, b₀ ≤ b →
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       GateAt (Dsys.find b k) C B mc Bi mci Bs mcs δ s) := by
  exact _root_.Risch.GC.C6c.Gate.gateAt_cofinite Dsys k S C hA s hs hBs

example : type_of% @gateAt_cofinite = type_of% @_root_.Risch.GC.C6c.Gate.gateAt_cofinite := rfl
#same_binders gateAt_cofinite _root_.Risch.GC.C6c.Gate.gateAt_cofinite

end Gate

section Total
open Risch.AlgC.M2
open Risch.GC.C6c.Srch

section GateS
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

-- C6c-4b S5 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem redGate_cofinite (Dsys : DegOnePrimeSystem K) (k : ℕ) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K}
    {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) :
    ∃ b₀, ∀ b, b₀ ≤ b →
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       redGateC (Dsys.find b k) C B mc Bi mci Bs mcs δ s m) = true := by
  exact _root_.Risch.GC.C6c.Srch.redGate_cofinite Dsys k S C hA s hs hBs m hm hdeg hone

example : type_of% @redGate_cofinite = type_of% @_root_.Risch.GC.C6c.Srch.redGate_cofinite := rfl
#same_binders redGate_cofinite _root_.Risch.GC.C6c.Srch.redGate_cofinite

end GateS

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {K' : Type} [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

-- C6c-4b S6 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem primeTestC_cofinite (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K')
    (a : List K') (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :
    ∃ b₀, ∀ b, b₀ ≤ b → primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true := by
  exact _root_.Risch.GC.C6c.Srch.primeTestC_cofinite D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase

example : type_of% @primeTestC_cofinite = type_of% @_root_.Risch.GC.C6c.Srch.primeTestC_cofinite := rfl
#same_binders primeTestC_cofinite _root_.Risch.GC.C6c.Srch.primeTestC_cofinite

-- `exists_primeTestC` (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem exists_primeTestC (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K')
    (a : List K') (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :
    ∃ b, primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true := by
  exact _root_.Risch.GC.C6c.Srch.exists_primeTestC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase

example : type_of% @exists_primeTestC = type_of% @_root_.Risch.GC.C6c.Srch.exists_primeTestC := rfl
#same_binders exists_primeTestC _root_.Risch.GC.C6c.Srch.exists_primeTestC

-- C6c-4b S7 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem primeSearchC_spec (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K')
    (a : List K') (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :
    primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a
        (primeSearchC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) = true ∧
      ∀ b < primeSearchC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase,
        primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = false := by
  exact _root_.Risch.GC.C6c.Srch.primeSearchC_spec D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase

example : type_of% @primeSearchC_spec = type_of% @_root_.Risch.GC.C6c.Srch.primeSearchC_spec := rfl
#same_binders primeSearchC_spec _root_.Risch.GC.C6c.Srch.primeSearchC_spec

end Total

end C6c4b

/-! C6c-4b's definitions, as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17): every C6c-4b
definition the pinned statements name or unfold to (L0c `liftPZ`; L1-D1–D5 `rq`, `SRp`, `ZRp`, `ModRed`, `BezAt`;
L1-D6–D8 `BezR`, `PlaceBez`, `sepRowK`; L3-D1 `IsFac`; L4-D1 `FibreAt`; L4-D2 `GateAt`, as amended; D6
`primeSearchC`, as amended). The two `Prop` structures (`ModRed`, `GateAt`) are pinned by their constructor's type,
which lists every field. Not here: definitions of other trust bases (`redP0`, `intP`, `intPlace`, `redPlaceAt`,
`facZp`, `irrZp`, `intSuppC`, `redGateC`, `goodInfCK`, `primeTestC` (C6c-3's and C6c-4's packages); `goodRedCK`,
`PI`, `rc`, `rcL`, `IL`, `IMC`, `IC`, `sord`, `nred`, `sadd`, `smul'`, `sevalQ`, `zadd`, `zmul`, `checkPlaceK`,
`SuppFacts`, `checkMults`, `degWK`, `checkMaxAt`, …), and the untrusted helpers no pinned statement names (`plOf`,
`IA`, `SqAt`, `CopAt`, `FibAt`, `suppPolys`). -/
section C6c4bBody
open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord Risch.GC.C6c.Gate
local notation "tp" => CPolynomial.toPoly

example : @_root_.Risch.GC.C6c.Gate.liftPZ = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] [CharZero K] (g : Poly (ZMod R.p)) =>
  ((((List.range (g.natDegree + 1)).map fun i =>
    CPolynomial.C (Risch.GC.C6c.Srch.liftZ R (g.coeff i)) * CPolynomial.X ^ i).sum) : Poly K) := rfl

example : @_root_.Risch.GC.C6c.Gate.rq = fun {Fk : Type} [Field Fk] [DecidableEq Fk] (μk : Poly Fk) =>
  (((Ideal.Quotient.mk _).comp (CPolynomial.ringEquiv (R := Fk)).toRingHom) :
    Poly Fk →+* (Polynomial Fk ⧸ Ideal.span {tp μk})) := rfl

example : @_root_.Risch.GC.C6c.Gate.SRp = fun {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk]
    (q : RedData K Fk) (μk : Poly Fk) (u : List (Poly K)) (v : List (Poly Fk)) =>
  ((∀ i, lget u i ∈ PI q ∧ rq μk (lget v i) = rq μk (rc q (lget u i))) : Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.ZRp = fun {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk]
    (q : RedData K Fk) (μk : Poly Fk) (U : SZ K) (V : SZ Fk) =>
  ((U.length = V.length ∧ ∀ i, SRp q μk (zget U i) (zget V i)) : Prop) := rfl

-- `ModRed` (a `Prop` structure: its constructor's type, every field in order)
example : type_of% @_root_.Risch.GC.C6c.Gate.ModRed.mk = ∀ {K Fk : Type} [Field K] [DecidableEq K] [Field Fk]
    [DecidableEq Fk] {q : RedData K Fk} {μ : Poly K} {μk : Poly Fk}
    (_int : μ ∈ PI q) (_monic : (tp μ).Monic) (_kmonic : (tp μk).Monic) (_dvd : tp μk ∣ tp (rc q μ)),
    ModRed q μ μk := rfl

example : @_root_.Risch.GC.C6c.Gate.BezAt = fun {K Fk : Type} [Field K] [DecidableEq K] [Field Fk]
    (q : RedData K Fk) (μ : Poly K) (T : ℕ) (u : List (Poly K)) =>
  ((sord μ T u < T → ∃ b ∈ PI q, nred μ (b * lget u (sord μ T u)) = 1) : Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.BezR = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] (μ : Poly K) (T : ℕ) (u : List (Poly K)) =>
  ((sord μ T u < T → ∃ b, intP R b = true ∧ nred μ (b * lget u (sord μ T u)) = 1) : Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.PlaceBez = fun {K : Type} [Field K] [DecidableEq K] {W : Type}
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (w : PlaceWK K W) =>
  ((BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 ∧
    BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).1) :
    Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.sepRowK = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K)
    (B : OrderBasis K) (wi wj : PlaceWK K W) (u : List (Poly K)) =>
  ((let Ti := max (wi.M + 1) (wi.ys.length + 1)
  let Tj := max (wj.M + 1) (wj.ys.length + 1)
  let (ni, di) := wi.elemSeries C B Ti u
  let (nj, dj) := wj.elemSeries C B Tj u
  let oi := sord wi.μ Ti di
  let oj := sord wj.μ Tj dj
  oi + 1 < wi.ys.length && sord wi.μ Ti ni > oi && oj < wj.ys.length && sord wj.μ Tj nj == oj) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Gate.IsFac = fun {F : Type} [Field F] [DecidableEq F] (m : Poly F)
    (L : List (Poly F)) =>
  ((L.prod = m ∧ L.Nodup ∧ ∀ g ∈ L, g.leadingCoeff = 1 ∧ Irreducible (tp g)) : Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.FibreAt = fun {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (fw : FibreWK K W) =>
  (((∀ w ∈ fw.places, Squarefree (tp (redP0 R w.μ)) ∧ PlaceBez R C B w ∧
    ∀ l < w.μ.natDegree, ∃ a : Fin (w.μ.natDegree / fw.π.natDegree) → Poly K, (∀ i, intP R (a i) = true) ∧
      tp w.μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp w.α) * X ^ (i : ℕ)) ∧
  ∀ ab ∈ (Risch.GC.K.fibrePairs fw.places.length).zip fw.sep,
    BezR R (fw.places.getD ab.1.2 default).μ
      (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1))
      ((fw.places.getD ab.1.2 default).elemSeries C B
        (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1)) ab.2).1) :
    Prop) := rfl

-- `GateAt` (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1; a `Prop` structure: its constructor's
-- type, every field in order)
example : type_of% @_root_.Risch.GC.C6c.Gate.GateAt.mk = ∀ {K : Type} [Field K] [DecidableEq K] {W : Type}
    [Inhabited W] {R : DegOnePrime K} [Fact R.p.Prime] {C : Curve K} {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {Bs : OrderBasis K} {mcs : MaxCert K} {δ : List ℤ} {s : WSuppK K W}
    (_p2 : R.p ≠ 2)
    (_pn : C.n % R.p ≠ 0)
    (_good : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    (_goodS : goodInfCK R C Bs mcs = true)
    (_lcu : ∀ a ∈ C.low, a ≠ 0 → R.res (tp a).leadingCoeff ≠ 0)
    (_int : intSuppC R s = true)
    (_sqπ : ∀ fw ∈ s.fins, Squarefree (tp (redP0 R fw.π)))
    (_copπ : ∀ i j, i < j → j < s.fins.length →
      IsCoprime (tp (redP0 R (s.fins.getD i default).π)) (tp (redP0 R (s.fins.getD j default).π)))
    (_fins : ∀ fw ∈ s.fins, FibreAt R C B fw)
    (_inf : FibreAt R C.atInf Bs s.inf),
    GateAt R C B mc Bi mci Bs mcs δ s := rfl

-- D6 `primeSearchC` (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
example : @_root_.Risch.GC.C6c.Srch.primeSearchC = fun {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] {W : Type} [Inhabited W]
    (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : Risch.AlgC.M2.degWK s m = 0) (hone : mc.one.length ≤ C.n)
    (xA yA : K') (a : List K')
    (hbase : Risch.GC.C6c.Srch.baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) =>
  ((Nat.find (_root_.Risch.GC.C6c.Srch.exists_primeTestC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase)) :
    ℕ) := rfl

end C6c4bBody

/-! C6c-3b's statements (S10, S11, S11c; moved from C6c-3, §28.23), the signed C6c-3 draft's texts as amended by
§28.27 (A) (the two-pair draft, d2p frozen-v1), with the draft's section variables. C6c-3b adds no definition a
pinned statement names; its helper `infExp_red_eq` (G1) is not a signed statement. -/
section C6c3b
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)
open Risch.GC.C6c.Ord

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

-- C6c-3-S10 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem redSuppC_pullback (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    ∃ D0 : Risch.GC.K.Divisor C0,
      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcs0 s m).1 (redSuppC R C0.n mc0 mcs0 s m).2 ∧
      ∀ ιF : FF C0 →+* FF (redCurveK R C), RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF →
        ∀ (Q' : Risch.GC.K.Place (redCurveK R C)) (Q : Risch.GC.K.Place C0),
          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →
          redDivK R C B Bi D Q' = D0 Q := by
  exact _root_.Risch.GC.C6c.Ord.redSuppC_pullback R S C hA s hs m hm σ hR hgate hred D hD

example : type_of% @redSuppC_pullback = type_of% @_root_.Risch.GC.C6c.Ord.redSuppC_pullback := rfl
#same_binders redSuppC_pullback _root_.Risch.GC.C6c.Ord.redSuppC_pullback

-- C6c-3-S11 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem hred_of_ordTestC (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (N : ℕ) (hN : 1 ≤ N) (hT : ordTestC R C B mc Bi mci Bs mcs δ s m N = true) :
    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ := by
  exact _root_.Risch.GC.C6c.Ord.hred_of_ordTestC R S C hA s hs m hm σ hR hgate D hD N hN hT

example : type_of% @hred_of_ordTestC = type_of% @_root_.Risch.GC.C6c.Ord.hred_of_ordTestC := rfl
#same_binders hred_of_ordTestC _root_.Risch.GC.C6c.Ord.hred_of_ordTestC

-- C6c-3-S11c (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem ordC_hred (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hgate : redGateC R C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    ∃ φ : FF (redCurveK R C), Risch.GC.K.PrincipalRel (redCurveK R C)
      (ordC R C B mc Bi mci Bs mcs δ s m hgate • redDivK R C B Bi D) 0 φ := by
  exact _root_.Risch.GC.C6c.Ord.ordC_hred R S C hA s hs m hm σ hR hgate D hD

example : type_of% @ordC_hred = type_of% @_root_.Risch.GC.C6c.Ord.ordC_hred := rfl
#same_binders ordC_hred _root_.Risch.GC.C6c.Ord.ordC_hred

end C6c3b

/-! C6c-5's statements (ADR 0065; draft v2 signed off by the lead 2026-12-19, sha256 `2ec52bba8eb5b660…`,
`~/scratch/adr65/c6c/d5/v2/Draft.lean`): S1 `integrateMC1_holds`, S2 `integrateMC1_sound`, S3 `integrateMC1_refused`,
S4 `ordAtC_spec`, S5 `ordAtC_isSome`, S6 `hred_ext'`, S8′ `redSuppC_pullback_divBCK`, S9 `torsion_step`, S10a
`ratBranchC1_pair`, S10b `rbFactorC1_pair`, S11 `principal_dvd`, S12 `exists_algReal_C`, S13 `hbase_runK`, S14
`hbase_runQ`, with the draft's section variables and `open`s. In a namespace of their own. Not pinned: S7 (retired in
v2), the helpers H1–H3, H6 (proof terms, `theorem`s: a body names them only as proofs) and the internal, unsigned
P1–P7 (`redDiv_divBCK_eq`, the draft's `exists_over_C0`, …). -/
namespace C6c5
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar genusC)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open Risch.GC.C6c Risch.GC.C6c.D5
open scoped Differential Risch

section Helpers

-- C6c-5 S13 (the signed draft v2's text, d5 v2 line 125)
theorem hbase_runK (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)
    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hf : C6a.checkFlat (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))
      (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))) = true) :
    haveI := (C6a.checkFlat_sound _ _ hf).1
    baseCheckC (CM.mapC (embOf _ _ hf) (C.baseChange (NF P))) (CM.mapB (embOf _ _ hf) (OrderBasis.bc B))
      (CM.mapMC (embOf _ _ hf) (MaxCert.bc mc)) δ ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
      (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)
      (aOfY (CM.mapC (embOf _ _ hf) (C.baseChange (NF P))) (CM.mapB (embOf _ _ hf) (OrderBasis.bc B))
        ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
        (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)) = true := by
  exact _root_.Risch.GC.C6c.D5.hbase_runK P C hn hl hA hf

example : type_of% @hbase_runK = type_of% @_root_.Risch.GC.C6c.D5.hbase_runK := rfl
#same_binders hbase_runK _root_.Risch.GC.C6c.D5.hbase_runK

-- C6c-5 S14 (the signed draft v2's text, d5 v2 line 143)
theorem hbase_runQ (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve)
    [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hf : C6a.checkFlat (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))
      (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))) = true) :
    haveI := (C6a.checkFlat_sound _ _ hf).1
    baseCheckC (CM.mapC ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) C)
      (CM.mapB ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) B)
      (CM.mapMC ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) mc) δ
      ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
      (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)
      (aOfY (CM.mapC ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) C)
        (CM.mapB ((embOf _ _ hf).comp (algebraMap ℚ (NF P))) B)
        ((xASearch (P := P) C hn hl hA : ℕ) : NF (C6a.flatField _))
        (NF.ofCPoly (C6a.flattenNF (fibFacNF (P := P) C (xASearch (P := P) C hn hl hA))).α)) = true := by
  exact _root_.Risch.GC.C6c.D5.hbase_runQ P C hn hl hA hf

example : type_of% @hbase_runQ = type_of% @_root_.Risch.GC.C6c.D5.hbase_runQ := rfl
#same_binders hbase_runQ _root_.Risch.GC.C6c.D5.hbase_runQ

end Helpers

section Ord
variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

-- C6c-5 S4 (the signed draft v2's text, d5 v2 line 217)
theorem ordAtC_spec (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults) (N : ℕ)
    (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N) :
    1 ≤ N ∧ Risch.GC.K.checkMults s m = true ∧ degWK s m = 0 ∧
      ∃ b : ℕ, primeTestC D' 1 ι C B mc Bi mci Bs mcs δ s m xA yA a b = true ∧
        (haveI : Fact (D'.find b 1).p.Prime := ⟨D'.prime b 1⟩
         ordTestC (comapF ι (D'.find b 1)) C B mc Bi mci Bs mcs δ s m N = true) := by
  exact _root_.Risch.GC.C6c.D5.ordAtC_spec D' ι S C hA s hs xA yA a hbase m N h

example : type_of% @ordAtC_spec = type_of% @_root_.Risch.GC.C6c.D5.ordAtC_spec := rfl
#same_binders ordAtC_spec _root_.Risch.GC.C6c.D5.ordAtC_spec

-- C6c-5 S5 (the signed draft v2's text, d5 v2 line 231)
theorem ordAtC_isSome (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults)
    (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) :
    (ordAtC D' ι S C hA s hs xA yA a hbase m).isSome = true := by
  exact _root_.Risch.GC.C6c.D5.ordAtC_isSome D' ι S C hA s hs xA yA a hbase m hBs hm hdeg hone

example : type_of% @ordAtC_isSome = type_of% @_root_.Risch.GC.C6c.D5.ordAtC_isSome := rfl
#same_binders ordAtC_isSome _root_.Risch.GC.C6c.D5.ordAtC_isSome

end Ord

section Bridge
open Risch.GC.C5c.OverK (redPlaceK redK IntP)
open Risch.GC.C5c (xInf eInf divOf)
variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

-- C6c-5 S8′ (the signed draft v2's text, d5 v2 line 441)
theorem redSuppC_pullback_divBCK (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (R : DegOnePrime K') [Fact R.p.Prime] {σ : K' →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] [Algebra.IsSeparable (RatFunc K') (FF (CM.mapC ι C))]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hgate : redGateC (comapF ι R) C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : redAll (comapF ι R) C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0))
    [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    ∃ D0 : Risch.GC.K.Divisor C0,
      ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC (comapF ι R) C0.n mc0 mcs0 s m).1
        (redSuppC (comapF ι R) C0.n mc0 mcs0 s m).2 ∧
      ∀ ιF : FF C0 →+* FF (redCurveK R (CM.mapC ι C)),
        RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R (CM.mapC ι C)) ιF →
        ∀ (Q' : Risch.GC.K.Place (redCurveK R (CM.mapC ι C))) (Q : Risch.GC.K.Place C0),
          (∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) →
          redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D) Q' = D0 Q := by
  exact _root_.Risch.GC.C6c.D5.redSuppC_pullback_divBCK hK ι R hR S C hA s hs m hm hgate hred D hD

example : type_of% @redSuppC_pullback_divBCK = type_of% @_root_.Risch.GC.C6c.D5.redSuppC_pullback_divBCK := rfl
#same_binders redSuppC_pullback_divBCK _root_.Risch.GC.C6c.D5.redSuppC_pullback_divBCK

-- C6c-5 S6 (the signed draft v2's text, d5 v2 line 487)
theorem hred_ext' (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] [Algebra.IsSeparable (RatFunc K') (FF (CM.mapC ι C))]
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true)
    (R : DegOnePrime K') [Fact R.p.Prime] (σ : K' →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hgate : redGateC (comapF ι R) C B mc Bi mci Bs mcs δ s m = true)
    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)
    (hT : ordTestC (comapF ι R) C B mc Bi mci Bs mcs δ s m N = true) :
    ∃ φ : FF (redCurveK R (CM.mapC ι C)),
      Risch.GC.K.PrincipalRel (redCurveK R (CM.mapC ι C))
        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ := by
  exact _root_.Risch.GC.C6c.D5.hred_ext' hK ι S C hA s hs m hm R σ hR hgate D hD N hT

example : type_of% @hred_ext' = type_of% @_root_.Risch.GC.C6c.D5.hred_ext' := rfl
#same_binders hred_ext' _root_.Risch.GC.C6c.D5.hred_ext'

-- C6c-5 S11 (the signed draft v2's text, d5 v2 line 530)
theorem principal_dvd {F : Type} [Field F] [DecidableEq F] [PerfectField F] (C : Curve F)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF C)] (D : Risch.GC.K.Divisor C)
    {N₀ N : ℕ} (hdvd : N₀ ∣ N) (h : ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N₀ • D) 0 φ) :
    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by
  exact _root_.Risch.GC.C6c.D5.principal_dvd C D hdvd h

example : type_of% @principal_dvd = type_of% @_root_.Risch.GC.C6c.D5.principal_dvd := rfl
#same_binders principal_dvd _root_.Risch.GC.C6c.D5.principal_dvd

end Bridge

section Pair

-- C6c-5 S10a (the signed draft v2's text, d5 v2 line 693)
theorem ratBranchC1_pair (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (m : ℕ) (s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)) (Δ : Mults)
    (hr : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ)) (hdeg : degWK s (divMults (scaleOf Δ) Δ) = 0)
    (Bs : OrderBasis) (mcs : MaxCert) (hf : R2.finite inp.C.atInf = some (Bs, mcs))
    (hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = false) :
    ratBranchC1 inp B mc Bi mci δ hA hn hl = .refused .outOfScope := by
  exact _root_.Risch.GC.C6c.D5.ratBranchC1_pair inp B mc Bi mci δ hA hn hl m s Δ hr hdeg Bs mcs hf hcs

example : type_of% @ratBranchC1_pair = type_of% @_root_.Risch.GC.C6c.D5.ratBranchC1_pair := rfl
#same_binders ratBranchC1_pair _root_.Risch.GC.C6c.D5.ratBranchC1_pair

-- C6c-5 S10b (the signed draft v2's text, d5 v2 line 707)
theorem rbFactorC1_pair (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    (m N : ℕ) (gs : List ℕ) (us : List AElt)
    (h : rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi h2 = .ok m N gs us) :
    ∃ Bs mcs, R2.finite inp.C.atInf = some (Bs, mcs) ∧
      ∃ (s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit) (mDs : List Mults),
        C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs) ∧
        ∀ k < mDs.length, ∃ (Kp : Type) (_ : Field Kp) (_ : DecidableEq Kp) (_ : CharZero Kp)
            (ι : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i) →+* Kp) (R : DegOnePrime Kp) (_ : Fact R.p.Prime),
            redGateC (comapF ι R) (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
              (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) (OrderBasis.bc Bs)
              (MaxCert.bc mcs) δ s (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) = true ∧
            ordTestC (comapF ι R) (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
              (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) (OrderBasis.bc Bs)
              (MaxCert.bc mcs) δ s (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default))
              N = true := by
  exact _root_.Risch.GC.C6c.D5.rbFactorC1_pair inp B mc Bi mci δ hA hn hl hd i hi h2 m N gs us h

example : type_of% @rbFactorC1_pair = type_of% @_root_.Risch.GC.C6c.D5.rbFactorC1_pair := rfl
#same_binders rbFactorC1_pair _root_.Risch.GC.C6c.D5.rbFactorC1_pair

end Pair

section Run
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

-- C6c-5 S9 (the signed draft v2's text, d5 v2 line 739)
theorem torsion_step {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
    {W : Type} [Inhabited W] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K']
    (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)] (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m)
    (htor : ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ)
    (N₀ N : ℕ) (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N₀) (hdvd : N₀ ∣ N) :
    ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ := by
  exact _root_.Risch.GC.C6c.D5.torsion_step hK D' ι S C hn hl hA s hs xA yA a hbase m D hD htor N₀ N h hdvd

example : type_of% @torsion_step = type_of% @_root_.Risch.GC.C6c.D5.torsion_step := rfl
#same_binders torsion_step _root_.Risch.GC.C6c.D5.torsion_step

-- C6c-5 S12 (the signed draft v2's text, d5 v2 line 756)
theorem exists_algReal_C {inp : AlgInput} (hS : SC inp) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L) (_ : CharZero L),
      Nonempty (AlgReal inp (AlgebraicClosure ℚ) L) := by
  exact _root_.Risch.GC.C6c.D5.exists_algReal_C hS

example : type_of% @exists_algReal_C = type_of% @_root_.Risch.GC.C6c.D5.exists_algReal_C := rfl
#same_binders exists_algReal_C _root_.Risch.GC.C6c.D5.exists_algReal_C

-- C6c-5 S1 (the signed draft v2's text, d5 v2 line 762)
theorem integrateMC1_holds (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : integrateMC1 inp = .integral a) : (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  exact _root_.Risch.GC.C6c.D5.integrateMC1_holds inp Ck L R a h

example : type_of% @integrateMC1_holds = type_of% @_root_.Risch.GC.C6c.D5.integrateMC1_holds := rfl
#same_binders integrateMC1_holds _root_.Risch.GC.C6c.D5.integrateMC1_holds

-- C6c-5 S2 (the signed draft v2's text, d5 v2 line 770)
theorem integrateMC1_sound (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (integrateMC1 inp).Holds R := by
  exact _root_.Risch.GC.C6c.D5.integrateMC1_sound inp Ck L R

example : type_of% @integrateMC1_sound = type_of% @_root_.Risch.GC.C6c.D5.integrateMC1_sound := rfl
#same_binders integrateMC1_sound _root_.Risch.GC.C6c.D5.integrateMC1_sound

-- C6c-5 S3 (the signed draft v2's text, d5 v2 line 777)
theorem integrateMC1_refused (inp : AlgInput) (why : AlgRefuse) (h : integrateMC1 inp = .refused why) :
    why.Meaning (fun inp => SC inp ∧ genusMC inp ≠ 0) inp := by
  exact _root_.Risch.GC.C6c.D5.integrateMC1_refused inp why h

example : type_of% @integrateMC1_refused = type_of% @_root_.Risch.GC.C6c.D5.integrateMC1_refused := rfl
#same_binders integrateMC1_refused _root_.Risch.GC.C6c.D5.integrateMC1_refused

end Run


end C6c5

/-! C6c-5's definitions, as body pins (`rfl` against the signed draft v2's bodies, verbatim; the body-pinning rule,
§18.17): D1 `ordAtC`, D2 `rbFactorC1`, D3 `ratBranchC1`, D4 `rbAtC1`/`rbBranchC1`, D5 `integrateMC1`, and the `ℚ(i)`
parameters D3 names, H5 `piQi` and H5b `Qi`. These bodies fix which pair at infinity the run passes to the gate: the
run's `R2.finite C.atInf` pair (§28.27). H5c `Qi_irr` is a `Prop`-valued instance (`Fact`): its body is a proof
(the draft's `native_decide`, a kernel proof in `Risch/`, rule 3), irrelevant by proof irrelevance, so its type is
pinned instead. Not here: definitions of other trust bases (`primeSearchC`, `ordC`, `ordTestC`, `redGateC`,
`primeTestC`, `comapF`, `baseCheckC`, `aOfY`, `xASearch`, `fibFacNF`, `embOf`, `resDivCK`, `resDivC`, `prinOfC`,
`liftSuppC`, `precNC`, `aeltOfBK`, `logBlocksC0`, `residueFreeC`, `divBCK`, `redSuppC`, `redAll`, `genusMC`, `SC`,
`AlgReal`, `nfParams`, `degOnePrimeNF`, …), and the internal `onesOf` (no pinned statement or body names it). -/
section C6c5Body
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar genusC)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open Risch.GC.C6c Risch.GC.C6c.D5
open scoped Differential Risch

-- H5 `piQi` (the signed draft v2's body, d5 v2 line 161)
example : @_root_.Risch.GC.C6c.D5.piQi = ((CompPoly.CPolynomial.X ^ 2 + 1 : PQ)) := rfl

-- H5b `Qi` (the signed draft v2's body, d5 v2 line 167)
example : @_root_.Risch.GC.C6c.D5.Qi = ((nfParams piQi piQi_deg) : CompPoly.Extension.ExtensionParams ℚ) := rfl

-- H5c `Qi_irr` (a `Prop`-valued instance: its type, d5 v2 line 170)
example : type_of% @_root_.Risch.GC.C6c.D5.Qi_irr = Fact (Irreducible Qi.poly) := rfl

-- D1 `ordAtC` (the signed draft v2's body, d5 v2 line 194; `primeSearchC_spec` qualified: `Adr65Check` has C5's)
example : @_root_.Risch.GC.C6c.D5.ordAtC = fun {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] {W : Type} [Inhabited W] (D' : DegOnePrimeSystem K') (ι : K →+* K')
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults) =>
  ((if hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true then
    if hm : Risch.GC.K.checkMults s m = true then
      if hdeg : degWK s m = 0 then
        if hone : mc.one.length ≤ C.n then
          haveI : Fact (D'.find (primeSearchC D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) 1).p.Prime :=
            ⟨D'.prime _ 1⟩
          some (ordC (comapF ι (D'.find (primeSearchC D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) 1))
            C B mc Bi mci Bs mcs δ s m
            (gate_of_primeTestC D' 1 ι C B mc Bi mci Bs mcs δ s m xA yA a _
              (_root_.Risch.GC.C6c.Srch.primeSearchC_spec D' 1 ι S C hA s hs hBs m hm hdeg hone xA yA a hbase).1))
        else none
      else none
    else none
  else none) :
    Option ℕ) := rfl

-- D2 `rbFactorC1` (the signed draft v2's body, d5 v2 line 542)
set_option linter.unusedVariables false in
example : @_root_.Risch.GC.C6c.D5.rbFactorC1 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)] =>
  ((haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  let P := C6a.resFieldC inp.C B mc (remC inp B mc) i
  haveI : Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK) := ⟨irreducible_bc_of_accept P hA⟩
  let CK := inp.C.baseChange (NF P)
  let BK : OrderBasis (NF P) := OrderBasis.bc B
  let mcK : MaxCert (NF P) := MaxCert.bc mc
  let BiK : OrderBasis (NF P) := OrderBasis.bc Bi
  match hr : C6a.resDivCK inp.C B mc (remC inp B mc) i with
  | none => .noOrder
  | some (m, s, mDs) =>
    let ds : List (ℕ × Mults) := mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
    if ds.any (fun gd => degWK s gd.2 != 0) then .notPrin
    else
      match hf : R2.finite inp.C.atInf with
      | none => .noOrder
      | some (Bs, mcs) =>
        let x := xASearch (P := P) inp.C hn hl hA
        let q := fibFacNF (P := P) inp.C (x : ℚ)
        if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then
          haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1
          let ι := embOf q (C6a.flattenNF q) hfl
          haveI : Fact (Irreducible (CM.mapC ι CK).toPolyK) := ⟨irr_mapC_bc_of_accept P ι hA⟩
          let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)
          let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α
          let a := aOfY (CM.mapC ι CK) (CM.mapB ι BK) xA yA
          if hbase : baseCheckC (CM.mapC ι CK) (CM.mapB ι BK) (CM.mapMC ι mcK) δ xA yA a = true then
          let Nks := ds.map fun gd =>
            ordAtC (degOnePrimeNF (C6a.flatField (C6a.flattenNF q))) ι (C4.F P).toIrrCert CK
              (checkAccept_runK P hA) s (suppFacts_runK hA hn hl hd i hi h2 hr hf) xA yA a hbase gd.2
          if Nks.all Option.isSome then
            let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
            let s' := liftSuppC CK s
              ((ds.map fun gd => precNC CK BK BiK δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).foldl max 0)
            let us := ds.map fun gd =>
              (prinOfC CK BK mcK BiK δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).map fun pc =>
                aeltOfBK inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
            if us.all Option.isSome then .ok m N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
          else .noOrder
          else .noOrder
        else .noOrder) :
    RBOut) := rfl

-- D4a `rbAtC1` (the signed draft v2's body, d5 v2 line 589)
example : @_root_.Risch.GC.C6c.D5.rbAtC1 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ) =>
  ((let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  if hi : i < Rs.length then
    if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
      haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
      rbFactorC1 inp B mc Bi mci δ hA hn hl hd i hi hc.1
    else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder
  else .noOrder) :
    RBOut) := rfl

-- D4b `rbBranchC1` (the signed draft v2's body, d5 v2 line 601)
example : @_root_.Risch.GC.C6c.D5.rbBranchC1 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) =>
  ((let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  match psiOf C4.F Rs with
  | none => .refused .outOfScope
  | some cs =>
    let outs := (List.range Rs.length).map (rbAtC1 inp B mc Bi mci δ hA hn hl hd)
    if outs.any RBOut.isNoOrder then .refused .outOfScope
    else if outs.any RBOut.isNotPrin then .notElementary
    else
      let lb := logBlocksC0 Rs cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
        (outs.map RBOut.usOf)
      match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp lb))) B mc δ with
      | .integral a => .integral ⟨a.v, a.blocks ++ lb⟩
      | .notElementary => .notElementary
      | .refused why => .refused why) :
    AlgResult2 inp) := rfl

-- D3 `ratBranchC1` (the signed draft v2's body, d5 v2 line 622)
example : @_root_.Risch.GC.C6c.D5.ratBranchC1 = fun (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) =>
  ((haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_accept hA⟩
  match C4.resDivC inp.C B mc (remC inp B mc) with
  | none => .refused .outOfScope
  | some (m, s, Δ) =>
    let g := scaleOf Δ
    let m₁ := divMults g Δ
    if degWK s m₁ != 0 then .notElementary
    else
      match R2.finite inp.C.atInf with
      | none => .refused .outOfScope
      | some (Bs, mcs) =>
        if hcs : Risch.GC.K.checkSuppK C4.S inp.C B mc Bs mcs s = true then
          let x := xASearch (P := Qi) inp.C hn hl hA
          let q := fibFacNF (P := Qi) inp.C (x : ℚ)
          if hfl : C6a.checkFlat q (C6a.flattenNF q) = true then
            haveI := (C6a.checkFlat_sound q (C6a.flattenNF q) hfl).1
            let ι := (embOf q (C6a.flattenNF q) hfl).comp (algebraMap ℚ (NF Qi))
            haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_accept ι hA⟩
            let xA : NF (C6a.flatField (C6a.flattenNF q)) := ((x : ℕ) : NF _)
            let yA : NF (C6a.flatField (C6a.flattenNF q)) := NF.ofCPoly (C6a.flattenNF q).α
            let a := aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA
            if hbase : baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true then
            match ordAtC (degOnePrimeNF (C6a.flatField (C6a.flattenNF q))) ι C4.S inp.C hA s
                (Risch.GC.K.checkSupp_facts inp.C hcs) xA yA a hbase m₁ with
            | none => .refused .outOfScope
            | some N =>
              let mN := Risch.AlgC.M1.Mults.smul (N : ℤ) m₁
              let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s mN)
              match prinOfC inp.C B mc Bi δ s' mN with
              | none => .notElementary
              | some pc =>
                let bs : List (PQ × List (PQ × AElt)) :=
                  [(pX, [(pC ((g : ℚ) / ((m : ℚ) * N)), aeltOfB inp.C.n B ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]
                match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))) B mc δ with
                | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
                | .notElementary => .notElementary
                | .refused why => .refused why
            else .refused .outOfScope
          else .refused .outOfScope
        else .refused .outOfScope) :
    AlgResult2 inp) := rfl

-- D5 `integrateMC1` (the signed draft v2's body, d5 v2 line 669)
set_option linter.unusedVariables false in
example : @_root_.Risch.GC.C6c.D5.integrateMC1 = fun (inp : AlgInput) =>
  ((if hv : inp.C.Valid = false then .refused .invalidCurve else
  if hd : inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      if hn : 2 ≤ inp.C.n then
        if hl : inp.C.low.length = inp.C.n then
          if C5c.genusC δ != 0 then
            if C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
            else if C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1 inp B mc Bi mci δ hA hn hl
            else rbBranchC1 inp B mc Bi mci δ hA hn hl hd
          else .refused .outOfScope
        else .refused .outOfScope
      else .refused .outOfScope
    else .refused .outOfScope
  | _ => .refused .outOfScope) :
    AlgResult2 inp) := rfl

end C6c5Body

end Adr65Check
