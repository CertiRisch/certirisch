import Risch.GK.C6c.SemTorsCKK

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the `Kᵢ` branch's core per coordinate, from S2

Port of `Risch/GC/C6c/SemSound4.lean` (`rbCoreK`, and the per-divisor step of `rbAt_ne_notPrin`) over `K`, with S2
over `Kᵢ` and the algebraicity of the residues over `K` taken as hypotheses (`hS2`, `halg`, the inputs of
`torsion_of_elementary_CKK_of`; S2 itself, ℚ's `SemRes4`–`SemRes8`, is the next port). Internal, unsigned.

* `rbCoreKK_of`: under an elementary integral, the scaled coordinate divisor `D₁ = wdiv s (Δ/g)` over `Kᵢ` has degree
  `0` (`deg_zero_of_torsion` on the mapped certificate);
* `rbGateKK_of`: so the degree gate passes for it (`deg_wdiv_eq_degWK`);
* `rbPrinKK_of`: at genus `0`, `prinOfC` answers for it on the support lifted far enough (`principal_of_genus0` on the
  mapped certificate, `prinOfC_complete`, `precC_liftSuppC`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField
open Risch.GCInt (DPlace)
open Risch.GC.C6c (DOverG liftSuppC precNC prinOfC liftSuppC_spec prinOfC_complete precC_liftSuppC
  deg_zero_of_torsion deg_wdiv_eq_degWK)
open Risch.AlgC.M2 (scaleOf divMults degWK)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

/-- **The `Kᵢ` branch's core, per coordinate divisor** (from S2 over `Kᵢ`): under an elementary integral, the scaled
divisor `D₁ = wdiv s (Δ/g)` has degree `0`. -/
theorem rbCoreKK_of (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))] (hm : (tp π).Monic)
    [Fact (Irreducible (presField w).poly)] [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom π w h) inp.C).toPolyK)]
    {Bs : OrderBasis (NF (presField w))} {mcs : MaxCert (NF (presField w))} {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit}
    (hsF : Risch.GC.K.SuppFacts (Risch.GK.C4.FDk (presField w)).toIrrCert (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)
      (CM.mapB (Risch.GK.M2.presHom π w h) B) (CM.mapMC (Risch.GK.M2.presHom π w h) mc) Bs mcs s)
    {Δ : Mults} (hcm : Risch.GC.K.checkMults s Δ = true) (k : ℕ) (j : Fin (ClassCBase.d K))
    (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (hS2 : ∀ (τ : NF (presField w) →+* Ck) (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
      (p : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R τ hτ) p Q e →
      ∃ a : NF (presField w), τ a = Risch.GK.M2.avgOverF K (τ (NF.ofCPoly w.θ)) (p.res R.gVal) ∧
        (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) π.natDegree w a k j =
          (e : ℚ) * (Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s Δ Q : ℚ))
    (halg : ∀ (τ : NF (presField w) →+* Ck) (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
      (p : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R τ hτ) p Q e → IsAlgebraic K (p.res R.gVal)) :
    Risch.GC.K.checkMults s (divMults (scaleOf Δ) Δ) = true ∧
      ∃ D₁ : Risch.GC.K.Divisor (CM.mapC (Risch.GK.M2.presHom π w h) inp.C),
        ⇑D₁ = Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s (divMults (scaleOf Δ) Δ) ∧
        C5c.Divisor.deg (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) D₁ = 0 := by
  have hm₁ := Risch.AlgC.M2.checkMults_divMults s _ (scaleOf Δ) hcm
  obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of _ _ _ _ _ s _ hsF hm₁
  refine ⟨hm₁, D₁, hD₁, ?_⟩
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of _ _ _ _ _ s _ hsF hcm
  have hDs : ⇑(scaleOf Δ • D₁) = ⇑D := by
    funext Q
    rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD₁ Q, congrFun hD Q]
    conv_rhs => rw [← Risch.AlgC.M2.scaleM_divMults Δ]
    exact (Risch.GC.K.wdivFun_scaleM _ _ _ _ Q).symm
  obtain ⟨N, hN, a, ha⟩ := torsion_of_elementary_CKK_of R hC hA π w h hm k j hel hS2 halg D hD
  rw [← DFunLike.coe_injective hDs] at ha
  exact deg_zero_of_torsion (checkAccept_runK _ hA) D₁ _ N (Risch.AlgC.M2.scaleOf_pos Δ) hN a ha

/-- **The degree gate over `Kᵢ`, per coordinate divisor** (from S2): `degWK s (Δ/g) = 0`. -/
theorem rbGateKK_of (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))] (hm : (tp π).Monic)
    [Fact (Irreducible (presField w).poly)] [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom π w h) inp.C).toPolyK)]
    {Bs : OrderBasis (NF (presField w))} {mcs : MaxCert (NF (presField w))} {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit}
    (hsF : Risch.GC.K.SuppFacts (Risch.GK.C4.FDk (presField w)).toIrrCert (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)
      (CM.mapB (Risch.GK.M2.presHom π w h) B) (CM.mapMC (Risch.GK.M2.presHom π w h) mc) Bs mcs s)
    {Δ : Mults} (hcm : Risch.GC.K.checkMults s Δ = true) (k : ℕ) (j : Fin (ClassCBase.d K))
    (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (hS2 : ∀ (τ : NF (presField w) →+* Ck) (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
      (p : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R τ hτ) p Q e →
      ∃ a : NF (presField w), τ a = Risch.GK.M2.avgOverF K (τ (NF.ofCPoly w.θ)) (p.res R.gVal) ∧
        (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) π.natDegree w a k j =
          (e : ℚ) * (Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s Δ Q : ℚ))
    (halg : ∀ (τ : NF (presField w) →+* Ck) (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
      (p : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R τ hτ) p Q e → IsAlgebraic K (p.res R.gVal)) :
    degWK s (divMults (scaleOf Δ) Δ) = 0 := by
  obtain ⟨hm₁, D₁, hD₁, hdeg⟩ := rbCoreKK_of R hC hA π w h hm hsF hcm k j hel hS2 halg
  rw [← deg_wdiv_eq_degWK _ _ s hsF _ hm₁ D₁ hD₁, hdeg]

/-- **`prinOfC` answers over `Kᵢ` at genus `0`, per coordinate divisor** (from S2), on the support lifted far
enough. -/
theorem rbPrinKK_of (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hone : mc.one.length ≤ inp.C.n)
    (hg : C5c.genusC δ = 0)
    (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))] (hm : (tp π).Monic)
    [Fact (Irreducible (presField w).poly)] [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom π w h) inp.C).toPolyK)]
    {Bs : OrderBasis (NF (presField w))} {mcs : MaxCert (NF (presField w))} {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit}
    (hsF : Risch.GC.K.SuppFacts (Risch.GK.C4.FDk (presField w)).toIrrCert (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)
      (CM.mapB (Risch.GK.M2.presHom π w h) B) (CM.mapMC (Risch.GK.M2.presHom π w h) mc) Bs mcs s)
    {Δ : Mults} (hcm : Risch.GC.K.checkMults s Δ = true) (k : ℕ) (j : Fin (ClassCBase.d K))
    (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (hS2 : ∀ (τ : NF (presField w) →+* Ck) (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
      (p : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R τ hτ) p Q e →
      ∃ a : NF (presField w), τ a = Risch.GK.M2.avgOverF K (τ (NF.ofCPoly w.θ)) (p.res R.gVal) ∧
        (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) π.natDegree w a k j =
          (e : ℚ) * (Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s Δ Q : ℚ))
    (halg : ∀ (τ : NF (presField w) →+* Ck) (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
      (p : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R τ hτ) p Q e → IsAlgebraic K (p.res R.gVal))
    (Nl : ℕ) (hNl : precNC (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) (CM.mapB (Risch.GK.M2.presHom π w h) B)
      (CM.mapB (Risch.GK.M2.presHom π w h) Bi) δ s (divMults (scaleOf Δ) Δ) ≤ Nl) :
    (prinOfC (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) (CM.mapB (Risch.GK.M2.presHom π w h) B)
      (CM.mapMC (Risch.GK.M2.presHom π w h) mc) (CM.mapB (Risch.GK.M2.presHom π w h) Bi) δ
      (liftSuppC (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s Nl) (divMults (scaleOf Δ) Δ)).isSome := by
  obtain ⟨hm₁, D₁, hD₁, hdeg⟩ := rbCoreKK_of R hC hA π w h hm hsF hcm k j hel hS2 halg
  have hAK := checkAccept_runK (Risch.GK.M2.presHom π w h) hA
  obtain ⟨-, φ, hφ⟩ := C5c.principal_of_genus0 hAK hg D₁ hdeg
  obtain ⟨hs', hcm', hw, -⟩ := liftSuppC_spec _ _ s hsF Nl
  have hone' : (CM.mapMC (Risch.GK.M2.presHom π w h) mc).one.length ≤
      (CM.mapC (Risch.GK.M2.presHom π w h) inp.C).n := by
    simp only [CM.mapMC, List.length_map]; exact hone
  exact prinOfC_complete _ _ hAK hone' _ hs' _ (by rw [hcm']; exact hm₁)
    (precC_liftSuppC _ _ hAK s hsF _ hm₁ _ hNl) ⟨D₁, φ, by rw [hw]; exact hD₁, hφ⟩

end Risch.GK.C6c
