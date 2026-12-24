import Risch.GK.C6c.SemEmbK
import Risch.GK.C6c.SemTors2
import Risch.GK.BC.Under
import Risch.GK.BC.BCSupp
import Risch.GK.BC.Descent
import Risch.GK.C6c5.RBK1
import Risch.Algebraic.Generic.AlgC.M1.DescentFin
import Risch.Algebraic.Generic.GCInt.Family

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the generic descent's inputs over `Kᵢ`

Port of `Risch/GC/C6c/SemTorsK.lean` (`reads_transfer`, `span_image`, `readsK_fin`, `readsK_inf`, `coordK`, `kconstK`)
from `ℚ → K` to `K → K'` along a field hom `φ : K →+* K'` (decision 7: at the run's `Kᵢ`, `φ = presHom`), with
`E = embRKK R φ τ hτ` (`τ : K' →+* Ck` extending `algebraMap K Ck`). The ℚ proofs' one ℚ-specific step (a ring hom
out of `ℚ` is unique, `RingHom.ext_rat`, giving the contracted place's residue embedding on the constants) becomes
`hτ`. Internal, unsigned.

* `reads_transferK`: a place `v'` of a chart of `C_{K'}` contracts to a place `v` of the matching chart of `C`
  (`K'` algebraic over `K`: `Risch.GK.BC.un_exists_c`); the readings at `v` (GK's `readsK_fin`/`readsK_inf`) read
  the chart ring of `C_{K'}` (spanned by the image of `C`'s: `span_imageK`);
* `readsKK_fin`, `readsKK_inf`, `coordKK` (from GK's `coordK` through `bcMap φ`), `kconstKK` (the mapped
  certificate). `over_of_reads`, `order_nonneg_fin` are C6c's (generic in the field).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt IsDedekindDomain
open Risch.GCInt (DPlace)
open Risch.GC.C6c (ReadsAt DOverV DOverG over_of_reads order_nonneg_fin neg_order_inf kconst_of_accept)
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (φ : K →+* K')

local instance instFactMonicSTKK {F : Type} [Field F] [DecidableEq F] [CharZero F] (C : Curve F) :
    Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-! ## The chart ring over `K'` is spanned by the image of `C`'s -/

set_option synthInstance.maxHeartbeats 200000 in
/-- **The chart ring over `K'` is spanned by the image of the one over `K`** (both spanned by `B`; `span_image` along
`φ`). -/
theorem span_imageK {D : Curve K} [Fact (Irreducible D.toPolyK)] {D' : Curve K'} [Fact (Irreducible D'.toPolyK)]
    (Ψ : FF D →+* FF D') (hy : Ψ (yF D) = yF D')
    (hr : ∀ r, Ψ (algebraMap (RatFunc K) (FF D) r) = algebraMap (RatFunc K') (FF D') (Risch.GK.BC.ratBC φ r))
    (hn : D'.n = D.n) {Bd : OrderBasis K} {mcd : MaxCert K} (hmaxD : Risch.GC.K.BasisFacts D Bd mcd)
    (hspD : Bd.span D = (Risch.GC.K.OC D).toSubmodule)
    (hmaxD' : Risch.GC.K.BasisFacts D' (CM.mapB φ Bd) (CM.mapMC φ mcd))
    (hspD' : (CM.mapB φ Bd).span D' = (Risch.GC.K.OC D').toSubmodule) :
    ∀ c' : Risch.GC.K.OC D', ∃ (n : ℕ) (p : Fin n → K'[X]) (b : Fin n → Risch.GC.K.OC D),
      c'.1 = ∑ j, algebraMap K'[X] (FF D') (p j) * Ψ (b j).1 := by
  intro c'
  have hmem : c'.1 ∈ (CM.mapB φ Bd).span D' := by rw [hspD']; exact c'.2
  obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun K'[X]).1 hmem
  have hb : ∀ j : Fin D'.n, ∃ b : Risch.GC.K.OC D, (CM.mapB φ Bd).elem D' j = Ψ b.1 := by
    intro j
    have hjD : (j : ℕ) < D.n := hn ▸ j.2
    have hmemD : Bd.elem D ⟨j, hjD⟩ ∈ Risch.GC.K.OC D := by
      have : Bd.elem D ⟨j, hjD⟩ ∈ Bd.span D := Submodule.subset_span ⟨_, rfl⟩
      rw [hspD] at this; exact this
    have e1 := congrFun (Risch.GC.K.bv_eq_elem hmaxD') j
    have e2 := congrFun (Risch.GC.K.bv_eq_elem hmaxD) ⟨j, hjD⟩
    simp only [Risch.GC.K.bv] at e1 e2
    have hmemD' : Risch.GC.K.bE D Bd j ∈ Risch.GC.K.OC D := by rw [e2]; exact hmemD
    refine ⟨⟨_, hmemD'⟩, ?_⟩
    show _ = Ψ (Risch.GC.K.bE D Bd j)
    rw [← e1, Risch.GK.BC.cb_psi_bE φ D D' Ψ hy hr]
  choose b hb using hb
  refine ⟨D'.n, p, b, ?_⟩
  rw [← hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, hb j]

/-! ## The transfer of readings from `K` to `K'` -/

section ReadK

variable [ClassCBase K] [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)] [Fact (Irreducible (CM.mapC φ inp.C).toPolyK)]
  (τ : K' →+* Ck) (hτ : ∀ k, τ (φ k) = algebraMap K Ck k)

set_option synthInstance.maxHeartbeats 200000 in
/-- **The transfer of readings from `K` to `K'`** along a chart pair. -/
theorem reads_transferK (hC : CHypK inp.C) (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K K')
    {D : Curve K} [Fact (Irreducible D.toPolyK)] {D' : Curve K'} [Fact (Irreducible D'.toPolyK)]
    (ψC : FF inp.C ≃+* FF D) (ψK : FF (CM.mapC φ inp.C) ≃+* FF D') (Ψ : FF D →+* FF D')
    (hcomm : ∀ a, ψK (Risch.GK.BC.bcMap φ inp.C a) = Ψ (ψC a))
    (hΨ : ∀ p : K[X], Ψ (algebraMap K[X] (FF D) p) = algebraMap K'[X] (FF D') (p.map φ))
    (hψK : ∀ c : K', ψK (algebraMap K' (FF (CM.mapC φ inp.C)) c) = algebraMap K' (FF D') c)
    (hspan : ∀ c' : Risch.GC.K.OC D', ∃ (n : ℕ) (p : Fin n → K'[X]) (b : Fin n → Risch.GC.K.OC D),
      c'.1 = ∑ j, algebraMap K'[X] (FF D') (p j) * Ψ (b j).1)
    (v' : HeightOneSpectrum (Risch.GC.K.OC D'))
    (hRQ : ∀ v : HeightOneSpectrum (Risch.GC.K.OC D),
      (algebraMap K'[X] (Risch.GC.K.OC D') X ∈ v'.asIdeal → algebraMap K[X] (Risch.GC.K.OC D) X ∈ v.asIdeal) →
      ReadsAt (phiK R hC) ψC (algebraMap K Ck) v)
    (σ : (Risch.GC.K.OC D' ⧸ v'.asIdeal) →+* Ck)
    (hστ : ∀ c : K', σ (Ideal.Quotient.mk v'.asIdeal (algebraMap K'[X] (Risch.GC.K.OC D') (Polynomial.C c))) = τ c) :
    ∃ q : DPlace Ck L, (∀ c : Risch.GC.K.OC D', (0 : WithTop ℤ) ≤ (q.φ (embRKK φ R τ hτ (ψK.symm c))).orderTop ∧
        (q.φ (embRKK φ R τ hτ (ψK.symm c))).coeff 0 = σ (Ideal.Quotient.mk v'.asIdeal c)) ∧
      ∃ a : FF (CM.mapC φ inp.C), a ≠ 0 ∧ (q.φ (embRKK φ R τ hτ a)).order ≠ 0 := by
  classical
  have hcomp : (algebraMap K'[X] (FF D')).comp (mapRingHom φ) = Ψ.comp (algebraMap K[X] (FF D)) :=
    RingHom.ext fun p => by simp only [RingHom.comp_apply, coe_mapRingHom, hΨ]
  set ΨO := Risch.GK.BC.un_psiO φ D D' Ψ hcomp with hΨOdef
  have hΨO : ∀ b, (ΨO b : FF D') = Ψ (b : FF D) := fun b => rfl
  have hΨOpoly : ∀ p : K[X], ΨO (algebraMap K[X] (Risch.GC.K.OC D) p) =
      algebraMap K'[X] (Risch.GC.K.OC D') (p.map φ) := fun p => by
    apply Subtype.ext
    rw [hΨO]
    exact hΨ p
  set σ0' : Risch.GC.K.OC D →+* Ck := σ.comp ((Ideal.Quotient.mk v'.asIdeal).comp ΨO) with hσ0'
  have hp0 : RingHom.ker σ0' ≠ ⊥ := by
    obtain ⟨c, hc0, hc⟩ := Risch.GK.BC.un_exists_c φ hK D' v'.asIdeal v'.ne_bot
    intro hb
    have hmem : algebraMap K[X] (Risch.GC.K.OC D) c ∈ RingHom.ker σ0' := by
      rw [RingHom.mem_ker, hσ0', RingHom.comp_apply, RingHom.comp_apply, hΨOpoly,
        Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero]
    rw [hb, Ideal.mem_bot] at hmem
    exact hc0 (Risch.GC.K.algebraMap_OC_injective D (hmem.trans (map_zero _).symm))
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum (Risch.GC.K.OC D), v.asIdeal = RingHom.ker σ0' :=
    ⟨⟨RingHom.ker σ0', RingHom.ker_isPrime σ0', hp0⟩, rfl⟩
  set σ0 : (Risch.GC.K.OC D ⧸ v.asIdeal) →+* Ck := Ideal.Quotient.lift v.asIdeal σ0'
    (fun a ha => by rw [hv] at ha; exact ha) with hσ0
  have hσ0τ : ∀ c : K, σ0 (Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC D) (Polynomial.C c))) =
      algebraMap K Ck c := fun c => by
    rw [hσ0]
    show σ0' (algebraMap K[X] (Risch.GC.K.OC D) (Polynomial.C c)) = _
    rw [hσ0', RingHom.comp_apply, RingHom.comp_apply, hΨOpoly, Polynomial.map_C, hστ, hτ]
  have hXv : algebraMap K'[X] (Risch.GC.K.OC D') X ∈ v'.asIdeal →
      algebraMap K[X] (Risch.GC.K.OC D) X ∈ v.asIdeal := fun hX => by
    rw [hv, RingHom.mem_ker, hσ0', RingHom.comp_apply, RingHom.comp_apply, hΨOpoly, Polynomial.map_X,
      Ideal.Quotient.eq_zero_iff_mem.2 hX, map_zero]
  obtain ⟨q, e, hD, hval⟩ := hRQ v hXv σ0 hσ0τ
  have hseen : ∃ a : FF (CM.mapC φ inp.C), a ≠ 0 ∧ (q.φ (embRKK φ R τ hτ a)).order ≠ 0 := by
      obtain ⟨b, hbv, hb0⟩ := v.asIdeal.ne_bot_iff.mp v.ne_bot
      obtain ⟨bF, hbF⟩ : ∃ x : FF D, x = algebraMap (Risch.GC.K.OC D) (FF D) b := ⟨_, rfl⟩
      have hb1 : bF ≠ 0 := fun h => hb0 ((IsFractionRing.injective (Risch.GC.K.OC D) (FF D))
        ((hbF.symm.trans h).trans (map_zero _).symm))
      have hb0' : ψC.symm bF ≠ 0 := (_root_.map_ne_zero _).2 hb1
      refine ⟨Risch.GK.BC.bcMap φ inp.C (ψC.symm bF), (_root_.map_ne_zero _).2 hb0', ?_⟩
      rw [embRKK_bcMap φ R τ hτ hC]
      have hlt : v.valuation (FF D) bF < 1 := hbF ▸ (v.valuation_lt_one_iff_mem _).2 hbv
      have hne : v.valuation (FF D) bF ≠ 0 := (Valuation.ne_zero_iff _).2 hb1
      have hord := hD.2 (ψC.symm bF) (-WithZero.log (v.valuation (FF D) bF)) hb0'
        (by rw [RingEquiv.apply_symm_apply, neg_neg, WithZero.exp_log hne])
      rw [hord]
      have hlog : WithZero.log (v.valuation (FF D) bF) < 0 := by
        rw [← WithZero.exp_lt_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hlt
      have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
      intro h0
      rcases mul_eq_zero.1 h0 with h | h <;> omega
  -- the readings of `OC D'`
  obtain ⟨rq, hrq⟩ : ∃ rq : Risch.GC.K.OC D' →+* LaurentSeries Ck,
      rq = q.φ.comp ((embRKK φ R τ hτ).comp (ψK.symm.toRingHom.comp (algebraMap (Risch.GC.K.OC D') (FF D')))) :=
    ⟨_, rfl⟩
  have hrqa : ∀ c : Risch.GC.K.OC D', rq c = q.φ (embRKK φ R τ hτ (ψK.symm (c : FF D'))) := fun c => by
    rw [hrq]; rfl
  obtain ⟨mk', hmk'⟩ : ∃ mk' : Risch.GC.K.OC D' →+* Ck, mk' = σ.comp (Ideal.Quotient.mk v'.asIdeal) := ⟨_, rfl⟩
  have hmka : ∀ c, mk' c = σ (Ideal.Quotient.mk v'.asIdeal c) := fun c => by rw [hmk']; rfl
  let S : Subring (Risch.GC.K.OC D') :=
    { carrier := {c | (0 : WithTop ℤ) ≤ (rq c).orderTop ∧ (rq c).coeff 0 = mk' c}
      mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul]; exact Risch.AlgC.M1.nonneg_mul ha.1 hb.1,
        by rw [map_mul, map_mul, Risch.AlgC.M1.coeff_zero_mul ha.1 hb.1, ha.2, hb.2]⟩
      one_mem' := ⟨by rw [map_one, HahnSeries.orderTop_one], by
        rw [map_one, map_one, HahnSeries.coeff_one, if_pos rfl]⟩
      add_mem' := fun {a b} ha hb => ⟨by
          rw [map_add]; exact le_trans (le_min ha.1 hb.1) HahnSeries.min_orderTop_le_orderTop_add,
        by rw [map_add, map_add, HahnSeries.coeff_add, ha.2, hb.2]⟩
      zero_mem' := ⟨by rw [map_zero, HahnSeries.orderTop_zero]; exact le_top, by
        rw [map_zero, map_zero, HahnSeries.coeff_zero]⟩
      neg_mem' := fun {a} ha => ⟨by rw [map_neg, HahnSeries.orderTop_neg]; exact ha.1,
        by rw [map_neg, map_neg, HahnSeries.coeff_neg, ha.2]⟩ }
  have hmemS : ∀ c, c ∈ S ↔ (0 : WithTop ℤ) ≤ (rq c).orderTop ∧ (rq c).coeff 0 = mk' c := fun c => Iff.rfl
  have hSΨ : ∀ b : Risch.GC.K.OC D, ΨO b ∈ S := fun b => by
    have h1 : ψK.symm ((ΨO b : Risch.GC.K.OC D') : FF D') = Risch.GK.BC.bcMap φ inp.C (ψC.symm b) := by
      rw [RingEquiv.symm_apply_eq, hΨO, hcomm, RingEquiv.apply_symm_apply]
    rw [hmemS, hrqa, hmka, h1, embRKK_bcMap φ R τ hτ hC]
    obtain ⟨h2, h3⟩ := hval b
    exact ⟨h2, by rw [h3]; rfl⟩
  have hSC : ∀ c : K', algebraMap K'[X] (Risch.GC.K.OC D') (Polynomial.C c) ∈ S := fun c => by
    have h1 : ψK.symm ((algebraMap K'[X] (Risch.GC.K.OC D') (Polynomial.C c) : Risch.GC.K.OC D') : FF D') =
        algebraMap K'[X] (FF (CM.mapC φ inp.C)) (Polynomial.C c) := by
      rw [RingEquiv.symm_apply_eq]
      show algebraMap K'[X] (FF D') (Polynomial.C c) = _
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hψK]
    rw [hmemS, hrqa, hmka, h1, embRKK_C, q.φ_C, hστ]
    exact ⟨(Risch.AlgC.M1.nn_C (τ c)).1, (Risch.AlgC.M1.nn_C (τ c)).2⟩
  have hSX : algebraMap K'[X] (Risch.GC.K.OC D') X ∈ S := by
    have := hSΨ (algebraMap K[X] (Risch.GC.K.OC D) X)
    rwa [hΨOpoly, Polynomial.map_X] at this
  have hSp : ∀ p : K'[X], algebraMap K'[X] (Risch.GC.K.OC D') p ∈ S := fun p => by
    rw [p.as_sum_range_C_mul_X_pow, map_sum]
    exact S.sum_mem fun i _ => by rw [map_mul, map_pow]; exact S.mul_mem (hSC _) (S.pow_mem hSX _)
  refine ⟨q, fun c => ?_, hseen⟩
  · obtain ⟨n, p, b, hc⟩ := hspan c
    have hc' : c = ∑ j, algebraMap K'[X] (Risch.GC.K.OC D') (p j) * ΨO (b j) := by
      apply Subtype.ext
      rw [hc]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rfl
    have hcS : c ∈ S := hc' ▸ S.sum_mem fun j _ => S.mul_mem (hSp _) (hSΨ _)
    rw [hmemS, hrqa, hmka] at hcS
    exact hcS

/-! ## The inputs at `K'` -/

lemma embRKK_xF_mem : embRKK φ R τ hτ ((algebraMap K'[X] (Risch.GC.K.OC (CM.mapC φ inp.C)) X :
    Risch.GC.K.OC (CM.mapC φ inp.C)) : FF (CM.mapC φ inp.C)) = R.x := by
  rw [← embRKK_xF φ R τ hτ, Risch.GC.K.xF_eq_algebraMap]; rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every finite place of `C_{K'}`.** -/
theorem readsKK_fin (hC : CHypK inp.C) (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K K') {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (v' : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ inp.C))) :
    ReadsAt (embRKK φ R τ hτ) (RingEquiv.refl _) τ v' := by
  intro σ hστ
  have hB := C5c.accept_checkMax hA
  have hmax := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure inp.C B mc hB
  obtain ⟨hmaxK, -⟩ := Risch.GK.BC.basisFacts_bcC φ inp.C hB (C5c.accept_checkMaxAt_inf hA)
  have hspanK := Risch.GK.BC.span_bcC φ inp.C hB
  obtain ⟨q, hread, hseen⟩ := reads_transferK φ R τ hτ hC hK (RingEquiv.refl _) (RingEquiv.refl _)
    (Risch.GK.BC.bcMap φ inp.C) (fun a => rfl)
    (Risch.GK.BC.cb_psi_poly φ inp.C (CM.mapC φ inp.C) (Risch.GK.BC.bcMap φ inp.C)
      (Risch.GK.BC.bcMap_algebraMap φ inp.C))
    (fun c => rfl) (span_imageK φ (Risch.GK.BC.bcMap φ inp.C) (Risch.GK.BC.bcMap_y φ inp.C)
      (Risch.GK.BC.bcMap_algebraMap φ inp.C) rfl hmax hspan hmaxK hspanK) v'
    (fun v _ => readsK_fin R hC hA v) σ hστ
  obtain ⟨k, hk⟩ := over_of_reads (embRKK φ R τ hτ) (RingEquiv.refl _) τ (embRKK_C φ R τ hτ) v' σ q hread hseen
    (fun P k hDG => by
      rcases P with v'' | w
      · exact ⟨v'', hDG⟩
      · exfalso
        have h1 := neg_order_inf (embRKK φ R τ hτ) R.x (embRKK_xF φ R τ hτ) q w hDG
        have h2 := (hread (algebraMap K'[X] (Risch.GC.K.OC (CM.mapC φ inp.C)) X)).1
        have hx0 : R.x ≠ 0 := fun h => by
          have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
        have e : embRKK φ R τ hτ ((RingEquiv.refl (FF (CM.mapC φ inp.C))).symm
            ((algebraMap K'[X] (Risch.GC.K.OC (CM.mapC φ inp.C)) X : Risch.GC.K.OC (CM.mapC φ inp.C)) :
              FF (CM.mapC φ inp.C))) = R.x := embRKK_xF_mem φ R τ hτ
        rw [e] at h2
        have hφ : q.φ R.x ≠ 0 := (_root_.map_ne_zero _).2 hx0
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ] at h2
        have : (0 : ℤ) ≤ (q.φ R.x).order := by exact_mod_cast h2
        omega)
  exact ⟨q, k, hk, hread⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every infinite place of `C_{K'}`.** -/
theorem readsKK_inf (hC : CHypK inp.C) (hK : letI := φ.toAlgebra; Algebra.IsAlgebraic K K') {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (w' : Risch.GC.K.InfPlace (CM.mapC φ inp.C)) :
    ReadsAt (embRKK φ R τ hτ) (Risch.GC.K.phiInf (CM.mapC φ inp.C)) τ w'.1 := by
  intro σ hστ
  have hB := C5c.accept_checkMax hA
  have hirrI : Irreducible inp.C.atInf.toPolyK := Fact.out
  have hnI : 2 ≤ inp.C.atInf.n := hC.hn
  have hlI : inp.C.atInf.low.length = inp.C.atInf.n := Risch.GC.R2.atInf_low_length inp.C
  obtain ⟨Bi', mci', -, hBi'⟩ := Risch.GC.R2.round2_total hnI hlI
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr inp.C.atInf hirrI hnI hlI)
  have hmaxI := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi')
  have hspanI := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi' mci' hBi'
  obtain ⟨-, hmaxKI⟩ := Risch.GK.BC.basisFacts_bcC φ inp.C hB (Risch.GC.K.checkMaxAt_of_checkMax hBi')
  have hBK : checkMax (CM.mapC φ inp.C).atInf (CM.mapB φ Bi') (CM.mapMC φ mci') = true := by
    have h := CM.checkMax_map φ inp.C.atInf Bi' mci'
    rw [hBi', ← Risch.GK.BC.atInf_mapC] at h
    exact h
  have hspanKI := Risch.GC.K.span_eq_integralClosure (CM.mapC φ inp.C).atInf _ _ hBK
  obtain ⟨q, hread, hseen⟩ := reads_transferK φ R τ hτ hC hK (Risch.GC.K.phiInf inp.C)
    (Risch.GC.K.phiInf (CM.mapC φ inp.C)) (Risch.GK.BC.bcMapInf φ inp.C)
    (fun a => RingHom.congr_fun (Risch.GK.BC.phiInf_bcMap φ inp.C) a)
    (Risch.GK.BC.cb_psi_poly φ inp.C.atInf (CM.mapC φ inp.C).atInf (Risch.GK.BC.bcMapInf φ inp.C)
      (Risch.GK.BC.bcMapInf_algebraMap φ inp.C))
    (fun c => Risch.GC.K.phiInf_const _ c)
    (span_imageK φ (Risch.GK.BC.bcMapInf φ inp.C) (Risch.GK.BC.bcMapInf_y φ inp.C)
      (Risch.GK.BC.bcMapInf_algebraMap φ inp.C) rfl hmaxI hspanI hmaxKI hspanKI) w'.1
    (fun v hv => readsK_inf R hC ⟨v, hv w'.2⟩) σ hστ
  obtain ⟨k, hk⟩ := over_of_reads (embRKK φ R τ hτ) _ τ (embRKK_C φ R τ hτ) w'.1 σ q hread hseen
    (fun P k hDG => by
      rcases P with v'' | w
      · exfalso
        have hx0 : R.x ≠ 0 := fun h => by
          have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
        have hxF0 : xF (CM.mapC φ inp.C) ≠ 0 := fun h => hx0 (by rw [← embRKK_xF φ R τ hτ, h, map_zero])
        have e1 : ((algebraMap K'[X] (Risch.GC.K.OC (CM.mapC φ inp.C)) X : Risch.GC.K.OC (CM.mapC φ inp.C)) :
            FF (CM.mapC φ inp.C)) = xF (CM.mapC φ inp.C) := (Risch.GC.K.xF_eq_algebraMap).symm
        have h1 := order_nonneg_fin K' (embRKK φ R τ hτ) q v'' hDG
          (algebraMap K'[X] (Risch.GC.K.OC (CM.mapC φ inp.C)) X) (by rw [e1]; exact hxF0)
        rw [e1, embRKK_xF] at h1
        obtain ⟨h2, h3⟩ := hread (algebraMap K'[X] (Risch.GC.K.OC (CM.mapC φ inp.C).atInf) X)
        rw [Ideal.Quotient.eq_zero_iff_mem.2 w'.2, map_zero] at h3
        have e2 : (Risch.GC.K.phiInf (CM.mapC φ inp.C)).symm
            ((algebraMap K'[X] (Risch.GC.K.OC (CM.mapC φ inp.C).atInf) X :
              Risch.GC.K.OC (CM.mapC φ inp.C).atInf) : FF (CM.mapC φ inp.C).atInf) =
            (xF (CM.mapC φ inp.C))⁻¹ := by
          rw [RingEquiv.symm_apply_eq, map_inv₀, Risch.GC.K.phiInf_xF, inv_inv, Risch.GC.K.xF_eq_algebraMap]; rfl
        rw [e2, map_inv₀, embRKK_xF, map_inv₀] at h2 h3
        have hφ : q.φ R.x ≠ 0 := (_root_.map_ne_zero _).2 hx0
        have hφi : (q.φ R.x)⁻¹ ≠ 0 := inv_ne_zero hφ
        have h4 := Risch.AlgC.M1.order_pos_of hφi h2 h3
        have h5 : ((q.φ R.x)⁻¹).order = -(q.φ R.x).order := by
          have := HahnSeries.order_mul hφi hφ
          rw [inv_mul_cancel₀ hφ, HahnSeries.order_one] at this
          omega
        omega
      · exact ⟨w.1, hDG⟩)
  exact ⟨q, k, hk, hread⟩

/-- **Coordinates over `K'`** (from GK's `coordK` through `bcMap φ`). -/
theorem coordKK (hC : CHypK inp.C) {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (z : L)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :
    ∃ (H : K'[X]) (m : ℕ) (bb : Fin m → FF (CM.mapC φ inp.C)) (P : Fin m → Ck[X]), H ≠ 0 ∧
      embRKK φ R τ hτ (algebraMap K'[X] (FF (CM.mapC φ inp.C)) H) * z =
        ∑ k, aeval R.x (P k) * embRKK φ R τ hτ (bb k) := by
  obtain ⟨H, m, bb, P, hH, heq⟩ := coordK R hC hA z hz
  refine ⟨H.map φ, m, fun k => Risch.GK.BC.bcMap φ inp.C (bb k), P,
    (Polynomial.map_ne_zero_iff φ.injective).2 hH, ?_⟩
  rw [← Risch.GK.BC.cb_psi_poly φ inp.C (CM.mapC φ inp.C) (Risch.GK.BC.bcMap φ inp.C)
    (Risch.GK.BC.bcMap_algebraMap φ inp.C), embRKK_bcMap φ R τ hτ hC, heq]
  simp only [embRKK_bcMap φ R τ hτ hC]

end ReadK

/-- **The constants of `FF C_{K'}`** (on the mapped certificate). -/
theorem kconstKK {C : Curve K} [Fact (Irreducible (CM.mapC φ C).toPolyK)] {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (a : FF (CM.mapC φ C))
    (h : ∀ P, Risch.GC.K.Place.val (CM.mapC φ C) P a ≤ 1) : ∃ c : K', a = algebraMap K' _ c :=
  kconst_of_accept (checkAccept_runK φ hA) a h

end Risch.GK.C6c
