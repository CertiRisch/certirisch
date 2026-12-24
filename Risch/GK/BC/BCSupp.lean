import Risch.GK.BC.LocalC
import Risch.Algebraic.Generic.AlgC.M2.RB.PrinKSpec

/-!
# ADR 0065 GK group 4: C6a-3's bridges and `bcSupp`'s `SuppFacts`, along `φ : K₀ →+* K`

Generic twins of `Risch/GC/C6a/BCBridge.lean` (`basisFacts_bcC`, `span_bcC`), `BCSupp.lean` (`suppFacts_bcSupp_of`)
and `BCSigned.lean` (`suppFacts_bcSupp`): the support facts of a `K₀`-support base-changed along `φ` (factors over `K`
from any factor system `Fs`, certificates `Fs.toIrrCert`), from the `K₀` checks of its own bases, when `K` is algebraic
over `K₀` through `φ`. The ℚ theorems are their instances at `φ = Rat.castHom (NF P)`, `Fs = F P` (lead, 2026-12-22,
§28.53 db0e7dc57). The genus ≥ 1 run over `K` uses them at `φ = presHom` (`K → Kᵢ = NF (presField w)`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

open Polynomial CompPoly Risch.GC Risch.AlgC
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)
open IsDedekindDomain

namespace Risch.GK.BC

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W₀ : Type} [Inhabited W₀]

/-- **C6a-3-S2 along `φ`.** Basis facts over `K`, finite and at infinity, from the `K₀` checks. -/
theorem basisFacts_bcC (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    {B Bi : OrderBasis K₀} {mc mci : MaxCert K₀} (hB : checkMax C B mc = true)
    (hBi : checkMaxAt C.atInf Bi mci = true) :
    Risch.GC.K.BasisFacts (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ mc) ∧
      Risch.GC.K.BasisFacts (CM.mapC φ C).atInf (CM.mapB φ Bi) (CM.mapMC φ mci) := by
  haveI : Fact (Irreducible (CM.mapC φ C).atInf.toPolyK) := inferInstance
  refine ⟨cb_basisFacts_transfer φ C (CM.mapC φ C) (bcMap φ C) (bcMap_y φ C) (bcMap_algebraMap φ C) rfl rfl
    (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)), ?_⟩
  exact cb_basisFacts_transfer φ C.atInf (CM.mapC φ C).atInf (bcMapInf φ C) (bcMapInf_y φ C)
    (cb_bcMapInf_algebraMap φ C) (by rw [atInf_mapC]; rfl) (by rw [atInf_mapC]; rfl)
    (Risch.GC.K.checkMaxAt_basis hBi)

/-- **C6a-3-S3 along `φ`.** The span over `K`, from `checkMax` over `K₀`. -/
theorem span_bcC (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    {B : OrderBasis K₀} {mc : MaxCert K₀} (hB : checkMax C B mc = true) :
    (CM.mapB φ B).span (CM.mapC φ C) = (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule := by
  have h := CM.checkMax_map φ C B mc
  rw [hB] at h
  exact Risch.GC.K.span_eq_integralClosure (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ mc) h

/-- **C6a-3-S6 given the local facts, along `φ`.** -/
theorem suppFacts_bcSupp_of (Fs : FactorSystem K) (S₀ : IrrCertSystem K₀ W₀) (C : Curve K₀)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)] (hn : 2 ≤ C.n)
    (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) {B Bi : OrderBasis K₀} {mc mci : MaxCert K₀}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK K₀ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s)
    (hc : CompleteBC φ S₀ Fs.toIrrCert C B) (hd : DistinctBC φ S₀ Fs.toIrrCert C B) :
    Risch.GC.K.SuppFacts Fs.toIrrCert (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ mc)
      (CM.mapB φ Bi) (CM.mapMC φ mci) (bcSupp φ Fs.toIrrCert Fs C mc mci s) := by
  classical
  have : Fact (Irreducible C.atInf.toPolyK) := inferInstance
  have : Fact (Irreducible (CM.mapC φ C.atInf).toPolyK) := by
    rw [← atInf_mapC]; infer_instance
  have hm := Risch.AlgC.M2.checkMults_zeroOnK s
  obtain ⟨hBK, hBKi⟩ := basisFacts_bcC φ C hB hBi
  have hspK := span_bcC φ C hB
  have hlenOf : ∀ z ∈ s.fins.zip (zeroOnK s).fin, z.2.length = z.1.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
    exact fun z hz => hm'.1.2 z hz
  have hleni : (zeroOnK s).inf.length = s.inf.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq] at hm'
    exact hm'.2
  have hπ : s.inf.π = pXK := hs.piInf
  unfold bcSupp
  dsimp only
  refine suppFacts_b2_P φ S₀ Fs.toIrrCert Fs C hn B mc Bi mci hBK hspK hBKi s hs (zeroOnK s) hm _
    (fun z hz πj hπj => ?_) _ ?_ ?_
  · exact sepFK_fibre_ok_gen φ hK S₀ Fs.toIrrCert Fs C hn B mc hs.fin hBK hc hd hspK z
      (hlenOf z hz) (hs.fibs _ (List.of_mem_zip hz).1) πj hπj
  · have hBKi' : Risch.GC.K.BasisFacts (CM.mapC φ C.atInf) (CM.mapB φ Bi) (CM.mapMC φ mci) :=
      cb_basisFacts_transfer φ C.atInf _ (bcMap φ C.atInf) (bcMap_y φ C.atInf)
        (bcMap_algebraMap φ C.atInf) rfl rfl hs.inf
    rw [hπ, b2_facs_pX, List.headD_cons, atInf_mapC]
    exact sepFK_fibre_named φ S₀ Fs.toIrrCert Fs C.atInf (by show 1 ≤ C.n; omega) hs.inf hBKi'
      (s.inf, (zeroOnK s).inf) hleni hs.fibInf pXK (by rw [hπ, b2_facs_pX]; simp)
      (b2_sum_pX φ _ _ _ _ hleni hs.fibInf hπ)
      (fun w _ => by
        rw [show (pXK : Poly K).natDegree = 1 by
          rw [CPolynomial.natDegree_toPoly, show CPolynomial.toPoly (pXK : Poly K) = X
            from CPolynomial.X_toPoly, natDegree_X], Nat.mod_one])
  · rw [hπ, b2_facs_pX]; rfl

/-- **C6a-3-S6 along `φ`** (`suppFacts_bcSupp`): `SuppFacts` over `K` for any `K₀`-support with `SuppFacts`, given
the `K₀` checks of its own bases, when `K` is algebraic over `K₀` through `φ`. -/
theorem suppFacts_bcSupp (Fs : FactorSystem K) (S₀ : IrrCertSystem K₀ W₀) (C : Curve K₀)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)] (hn : 2 ≤ C.n)
    (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K₀ K) {B Bi : OrderBasis K₀} {mc mci : MaxCert K₀}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK K₀ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s) :
    Risch.GC.K.SuppFacts Fs.toIrrCert (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ mc)
      (CM.mapB φ Bi) (CM.mapMC φ mci) (bcSupp φ Fs.toIrrCert Fs C mc mci s) := by
  obtain ⟨hBK, -⟩ := basisFacts_bcC φ C hB hBi
  have hspK := span_bcC φ C hB
  exact suppFacts_bcSupp_of φ Fs S₀ C hn hK hB hBi s hs
    (place_complete_C φ hK S₀ Fs.toIrrCert C B mc hs.fin hs.span hBK hspK)
    (place_distinct_C φ hK S₀ Fs.toIrrCert C B mc hs.fin hs.span hBK hspK)

end Risch.GK.BC
