import Risch.GC.C6c.SemTorsCoord

/-!
# ADR 0065 C6c-6 (§28.17 F5): class C's inputs to the generic descent over `Kᵢ`

Over a number field `K` (through `τ : K → Ck`), with `E = embRK`:

* `reads_transfer`: a place `v'` of a chart of `C_K` contracts to a place `v` of the matching chart of `C` (`K` is
  algebraic over ℚ: M2's `un_exists_cK`); a residue embedding `σ` of `v'` restricts to one of `v`, whose `DPlace`
  (`readsQ_fin`, `readsQ_inf`) reads every element of the chart ring of `C_K` as `σ` (they form a subring containing
  `K`, `x` and the image of the chart ring of `C`, which spans it: C6a's `span_bcC`, M2's basis transfer);
* `over_of_reads`: such a `DPlace` lies over `v'` itself (`dplace_over_gen`, and the readings kill exactly `v'`);
* `readsK_fin`, `readsK_inf`; `coordK` (from `coordQ` through `bcMap`); and `kconst_of_accept` on the mapped
  certificate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 IsDedekindDomain
open scoped Differential

section ReadK

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] [Fact (Irreducible inp.C.toPolyK)]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **The transfer of readings from `ℚ` to `K`** along a chart pair. -/
theorem reads_transfer (hK : Algebra.IsAlgebraic ℚ K) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] {D' : Curve K} [Fact (Irreducible D'.toPolyK)]
    (ψC : FF inp.C ≃+* FF D) (ψK : FF (inp.C.baseChange K) ≃+* FF D') (Ψ : FF D →+* FF D')
    (hcomm : ∀ a, ψK (M2.bcMap K inp.C a) = Ψ (ψC a))
    (hΨ : ∀ p : ℚ[X], Ψ (algebraMap ℚ[X] (FF D) p) = algebraMap K[X] (FF D') (p.map (Rat.castHom K)))
    (hψK : ∀ c : K, ψK (algebraMap K (FF (inp.C.baseChange K)) c) = algebraMap K (FF D') c)
    (hspan : ∀ c' : Risch.GC.K.OC D', ∃ (n : ℕ) (p : Fin n → K[X]) (b : Fin n → Risch.GC.K.OC D),
      c'.1 = ∑ j, algebraMap K[X] (FF D') (p j) * Ψ (b j).1)
    (v' : HeightOneSpectrum (Risch.GC.K.OC D'))
    (hRQ : ∀ v : HeightOneSpectrum (Risch.GC.K.OC D),
      (algebraMap K[X] (Risch.GC.K.OC D') X ∈ v'.asIdeal → algebraMap ℚ[X] (Risch.GC.K.OC D) X ∈ v.asIdeal) →
      ReadsAt (M1.embR R) ψC (algebraMap ℚ Ck) v)
    (σ : (Risch.GC.K.OC D' ⧸ v'.asIdeal) →+* Ck)
    (hστ : ∀ c : K, σ (Ideal.Quotient.mk v'.asIdeal (algebraMap K[X] (Risch.GC.K.OC D') (Polynomial.C c))) = τ c) :
    ∃ q : DPlace Ck L, (∀ c : Risch.GC.K.OC D', (0 : WithTop ℤ) ≤ (q.φ (embRK K R τ (ψK.symm c))).orderTop ∧
        (q.φ (embRK K R τ (ψK.symm c))).coeff 0 = σ (Ideal.Quotient.mk v'.asIdeal c)) ∧
      ∃ a : FF (inp.C.baseChange K), a ≠ 0 ∧ (q.φ (embRK K R τ a)).order ≠ 0 := by
  classical
  have hcomp : (algebraMap K[X] (FF D')).comp (mapRingHom (Rat.castHom K)) = Ψ.comp (algebraMap ℚ[X] (FF D)) :=
    RingHom.ext fun p => by simp only [RingHom.comp_apply, coe_mapRingHom, hΨ]
  set ΨO := M2.un_psiOK (Rat.castHom K) D D' Ψ hcomp with hΨOdef
  have hΨO : ∀ b, (ΨO b : FF D') = Ψ (b : FF D) := fun b => rfl
  have hΨOpoly : ∀ p : ℚ[X], ΨO (algebraMap ℚ[X] (Risch.GC.K.OC D) p) =
      algebraMap K[X] (Risch.GC.K.OC D') (p.map (Rat.castHom K)) := fun p => by
    apply Subtype.ext
    rw [hΨO]
    exact hΨ p
  set σ0' : Risch.GC.K.OC D →+* Ck := σ.comp ((Ideal.Quotient.mk v'.asIdeal).comp ΨO) with hσ0'
  have hp0 : RingHom.ker σ0' ≠ ⊥ := by
    obtain ⟨c, hc0, hc⟩ := M2.un_exists_cK (Rat.castHom K) hK D' v'.asIdeal v'.ne_bot
    intro hb
    have hmem : algebraMap ℚ[X] (Risch.GC.K.OC D) c ∈ RingHom.ker σ0' := by
      rw [RingHom.mem_ker, hσ0', RingHom.comp_apply, RingHom.comp_apply, hΨOpoly,
        Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero]
    rw [hb, Ideal.mem_bot] at hmem
    exact hc0 (Risch.GC.K.algebraMap_OC_injective D (hmem.trans (map_zero _).symm))
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum (Risch.GC.K.OC D), v.asIdeal = RingHom.ker σ0' :=
    ⟨⟨RingHom.ker σ0', RingHom.ker_isPrime σ0', hp0⟩, rfl⟩
  set σ0 : (Risch.GC.K.OC D ⧸ v.asIdeal) →+* Ck := Ideal.Quotient.lift v.asIdeal σ0'
    (fun a ha => by rw [hv] at ha; exact ha) with hσ0
  have hσ0τ : ∀ c : ℚ, σ0 (Ideal.Quotient.mk v.asIdeal (algebraMap ℚ[X] (Risch.GC.K.OC D) (Polynomial.C c))) =
      algebraMap ℚ Ck c := fun c =>
    RingHom.congr_fun (RingHom.ext_rat (σ0.comp ((Ideal.Quotient.mk v.asIdeal).comp
      ((algebraMap ℚ[X] (Risch.GC.K.OC D)).comp Polynomial.C))) (algebraMap ℚ Ck)) c
  have hXv : algebraMap K[X] (Risch.GC.K.OC D') X ∈ v'.asIdeal →
      algebraMap ℚ[X] (Risch.GC.K.OC D) X ∈ v.asIdeal := fun hX => by
    rw [hv, RingHom.mem_ker, hσ0', RingHom.comp_apply, RingHom.comp_apply, hΨOpoly, Polynomial.map_X,
      Ideal.Quotient.eq_zero_iff_mem.2 hX, map_zero]
  obtain ⟨q, e, hD, hval⟩ := hRQ v hXv σ0 hσ0τ
  have hseen : ∃ a : FF (inp.C.baseChange K), a ≠ 0 ∧ (q.φ (embRK K R τ a)).order ≠ 0 := by
      obtain ⟨b, hbv, hb0⟩ := v.asIdeal.ne_bot_iff.mp v.ne_bot
      obtain ⟨bF, hbF⟩ : ∃ x : FF D, x = algebraMap (Risch.GC.K.OC D) (FF D) b := ⟨_, rfl⟩
      have hb1 : bF ≠ 0 := fun h => hb0 ((IsFractionRing.injective (Risch.GC.K.OC D) (FF D))
        ((hbF.symm.trans h).trans (map_zero _).symm))
      have hb0' : ψC.symm bF ≠ 0 := (_root_.map_ne_zero _).2 hb1
      refine ⟨M2.bcMap K inp.C (ψC.symm bF), (_root_.map_ne_zero _).2 hb0', ?_⟩
      rw [M2.embRK_bcMap]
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
      rq = q.φ.comp ((embRK K R τ).comp (ψK.symm.toRingHom.comp (algebraMap (Risch.GC.K.OC D') (FF D')))) :=
    ⟨_, rfl⟩
  have hrqa : ∀ c : Risch.GC.K.OC D', rq c = q.φ (embRK K R τ (ψK.symm (c : FF D'))) := fun c => by
    rw [hrq]; rfl
  obtain ⟨mk', hmk'⟩ : ∃ mk' : Risch.GC.K.OC D' →+* Ck, mk' = σ.comp (Ideal.Quotient.mk v'.asIdeal) := ⟨_, rfl⟩
  have hmka : ∀ c, mk' c = σ (Ideal.Quotient.mk v'.asIdeal c) := fun c => by rw [hmk']; rfl
  let S : Subring (Risch.GC.K.OC D') :=
    { carrier := {c | (0 : WithTop ℤ) ≤ (rq c).orderTop ∧ (rq c).coeff 0 = mk' c}
      mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul]; exact nonneg_mul ha.1 hb.1,
        by rw [map_mul, map_mul, coeff_zero_mul ha.1 hb.1, ha.2, hb.2]⟩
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
    have h1 : ψK.symm ((ΨO b : Risch.GC.K.OC D') : FF D') = M2.bcMap K inp.C (ψC.symm b) := by
      rw [RingEquiv.symm_apply_eq, hΨO, hcomm, RingEquiv.apply_symm_apply]
    rw [hmemS, hrqa, hmka, h1, M2.embRK_bcMap]
    obtain ⟨h2, h3⟩ := hval b
    exact ⟨h2, by rw [h3]; rfl⟩
  have hSC : ∀ c : K, algebraMap K[X] (Risch.GC.K.OC D') (Polynomial.C c) ∈ S := fun c => by
    have h1 : ψK.symm ((algebraMap K[X] (Risch.GC.K.OC D') (Polynomial.C c) : Risch.GC.K.OC D') : FF D') =
        algebraMap K[X] (FF (inp.C.baseChange K)) (Polynomial.C c) := by
      rw [RingEquiv.symm_apply_eq]
      show algebraMap K[X] (FF D') (Polynomial.C c) = _
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hψK]
    rw [hmemS, hrqa, hmka, h1, M2.embRK_C, q.φ_C, hστ]
    exact ⟨(M1.nn_C (τ c)).1, (M1.nn_C (τ c)).2⟩
  have hSX : algebraMap K[X] (Risch.GC.K.OC D') X ∈ S := by
    have := hSΨ (algebraMap ℚ[X] (Risch.GC.K.OC D) X)
    rwa [hΨOpoly, Polynomial.map_X] at this
  have hSp : ∀ p : K[X], algebraMap K[X] (Risch.GC.K.OC D') p ∈ S := fun p => by
    rw [p.as_sum_range_C_mul_X_pow, map_sum]
    exact S.sum_mem fun i _ => by rw [map_mul, map_pow]; exact S.mul_mem (hSC _) (S.pow_mem hSX _)
  refine ⟨q, fun c => ?_, hseen⟩
  · obtain ⟨n, p, b, hc⟩ := hspan c
    have hc' : c = ∑ j, algebraMap K[X] (Risch.GC.K.OC D') (p j) * ΨO (b j) := by
      apply Subtype.ext
      rw [hc]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rfl
    have hcS : c ∈ S := hc' ▸ S.sum_mem fun j _ => S.mul_mem (hSp _) (hSΨ _)
    rw [hmemS, hrqa, hmka] at hcS
    exact hcS
end ReadK

section Over

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- **A `DPlace` reading a chart's ring by `σ` lies over the place `σ` kills** (given the chart of its place). -/
theorem over_of_reads {D : Curve K} [Fact (Irreducible D.toPolyK)] (E : FF C →+* L) (ψ : FF C ≃+* FF D)
    (τ : K →+* Ck) (hE : ∀ c : K, E (algebraMap K[X] (FF C) (Polynomial.C c)) = algebraMap Ck L (τ c))
    (v' : HeightOneSpectrum (Risch.GC.K.OC D)) (σ : (Risch.GC.K.OC D ⧸ v'.asIdeal) →+* Ck) (q : DPlace Ck L)
    (hread : ∀ c : Risch.GC.K.OC D, (0 : WithTop ℤ) ≤ (q.φ (E (ψ.symm c))).orderTop ∧
        (q.φ (E (ψ.symm c))).coeff 0 = σ (Ideal.Quotient.mk v'.asIdeal c))
    (hseen : ∃ a : FF C, a ≠ 0 ∧ (q.φ (E a)).order ≠ 0)
    (hP : ∀ (P : Risch.GC.K.Place C) (k : ℕ), DOverG E q P k →
      ∃ v'' : HeightOneSpectrum (Risch.GC.K.OC D), DOverV E ψ v'' q k) :
    ∃ k, DOverV E ψ v' q k := by
  obtain ⟨P, k, hDG⟩ := dover_gen E τ hE q hseen
  obtain ⟨v'', hD⟩ := hP P k hDG
  refine ⟨k, ?_⟩
  have hle : v'.asIdeal ≤ v''.asIdeal := by
    intro c hc
    by_contra hn
    have hc0 : (c : FF D) ≠ 0 := fun h0 => hn (by rw [show c = 0 from Subtype.ext h0]; exact v''.asIdeal.zero_mem)
    have hle1 := HeightOneSpectrum.valuation_le_one (K := FF D) v'' c
    have hnlt := mt (v''.valuation_lt_one_iff_mem (K := FF D) c).1 hn
    have h1 : v''.valuation (FF D) (algebraMap _ (FF D) c) = 1 := le_antisymm hle1 (not_lt.1 hnlt)
    have hψc : ψ.symm (c : FF D) ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have hord := hD.2 (ψ.symm c) 0 hψc (by rw [RingEquiv.apply_symm_apply, neg_zero, WithZero.exp_zero]; exact h1)
    rw [mul_zero] at hord
    obtain ⟨hnn, hc0'⟩ := hread c
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero] at hc0'
    have hφ : q.φ (E (ψ.symm c)) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hψc)
    have := M1.order_pos_of hφ hnn hc0'
    omega
  have hvv : v' = v'' := HeightOneSpectrum.ext (v'.isMaximal.eq_of_le v''.isPrime.ne_top hle)
  rw [hvv]; exact hD

end Over

section SpanK

variable (K : Type) [Field K] [DecidableEq K] [CharZero K]

set_option synthInstance.maxHeartbeats 200000 in
/-- **The chart ring over `K` is spanned by the image of the one over `ℚ`** (both spanned by `B`). -/
theorem span_image {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] {D' : Curve K} [Fact (Irreducible D'.toPolyK)]
    (Ψ : FF D →+* FF D') (hy : Ψ (yF D) = yF D')
    (hr : ∀ r, Ψ (algebraMap (RatFunc ℚ) (FF D) r) = algebraMap (RatFunc K) (FF D') (M2.ratBC K r))
    (hn : D'.n = D.n) {Bd : OrderBasis} {mcd : MaxCert} (hmaxD : Risch.GC.K.BasisFacts D Bd mcd)
    (hspD : Bd.span D = (Risch.GC.K.OC D).toSubmodule)
    (hmaxD' : Risch.GC.K.BasisFacts D' (OrderBasis.bc (K := K) Bd) (MaxCert.bc (K := K) mcd))
    (hspD' : (OrderBasis.bc (K := K) Bd).span D' = (Risch.GC.K.OC D').toSubmodule) :
    ∀ c' : Risch.GC.K.OC D', ∃ (n : ℕ) (p : Fin n → K[X]) (b : Fin n → Risch.GC.K.OC D),
      c'.1 = ∑ j, algebraMap K[X] (FF D') (p j) * Ψ (b j).1 := by
  intro c'
  have hmem : c'.1 ∈ (OrderBasis.bc (K := K) Bd).span D' := by rw [hspD']; exact c'.2
  obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 hmem
  have hb : ∀ j : Fin D'.n, ∃ b : Risch.GC.K.OC D, (OrderBasis.bc (K := K) Bd).elem D' j = Ψ b.1 := by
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
    rw [← e1, M2.cb_psi_bE D D' Ψ hy hr]
  choose b hb using hb
  refine ⟨D'.n, p, b, ?_⟩
  rw [← hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, hb j]

end SpanK

section InstK

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] [Fact (Irreducible inp.C.toPolyK)]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

lemma embRK_xF_K (R : AlgReal inp Ck L) (τ : K →+* Ck) : embRK K R τ (xF (inp.C.baseChange K)) = R.x := by
  rw [Risch.GC.K.xF_eq_algebraMap, M2.embRK_poly, eval₂_X]

/-- An integral element has order `≥ 0` at a `DPlace` over a finite place. -/
lemma order_nonneg_fin {C : Curve K} [Fact (Irreducible C.toPolyK)] (E : FF C →+* L) (q : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) {k : ℕ} (hD : DOverG E q (.inl v) k) (c : Risch.GC.K.OC C)
    (hc : (c : FF C) ≠ 0) : 0 ≤ (q.φ (E c)).order := by
  have hle := HeightOneSpectrum.valuation_le_one (K := FF C) v c
  have hne : v.valuation (FF C) (algebraMap _ (FF C) c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hord := hD.2 (c : FF C) (-WithZero.log (v.valuation (FF C) (algebraMap _ (FF C) c))) hc
    (by rw [neg_neg, WithZero.exp_log hne]; rfl)
  rw [hord]
  have hlog : WithZero.log (v.valuation (FF C) (algebraMap _ (FF C) c)) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hle
  have : (0 : ℤ) ≤ k := by exact_mod_cast Nat.zero_le k
  nlinarith

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every finite place of `C_K`.** -/
theorem readsK_fin (hK : Algebra.IsAlgebraic ℚ K) (R : AlgReal inp Ck L) (hC : CHyp inp.C) {B Bi : OrderBasis}
    {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (τ : K →+* Ck)
    (v' : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) :
    ReadsAt (embRK K R τ) (RingEquiv.refl _) τ v' := by
  intro σ hστ
  have hB := C5c.accept_checkMax hA
  have hmax := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure inp.C B mc hB
  obtain ⟨hmaxK, -⟩ := C6a.basisFacts_bcC (K := K) inp.C hB (C5c.accept_checkMaxAt_inf hA)
  have hspanK := C6a.span_bcC (K := K) inp.C hB
  obtain ⟨q, hread, hseen⟩ := reads_transfer K hK R τ (RingEquiv.refl _) (RingEquiv.refl _) (M2.bcMap K inp.C)
    (fun a => rfl) (M2.cb_psi_poly inp.C (inp.C.baseChange K) (M2.bcMap K inp.C) (M2.bcMap_algebraMap K inp.C))
    (fun c => rfl) (span_image K (M2.bcMap K inp.C) (M2.bcMap_y K inp.C) (M2.bcMap_algebraMap K inp.C) rfl
      hmax hspan hmaxK hspanK) v' (fun v _ => readsQ_fin R hC hA v) σ hστ
  obtain ⟨k, hk⟩ := over_of_reads (embRK K R τ) (RingEquiv.refl _) τ (M2.embRK_C K R τ) v' σ q hread hseen
    (fun P k hDG => by
      rcases P with v'' | w
      · exact ⟨v'', hDG⟩
      · exfalso
        have h1 := neg_order_inf (embRK K R τ) R.x (embRK_xF_K K R τ) q w hDG
        have h2 := (hread (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) X)).1
        have hx0 : R.x ≠ 0 := fun h => by
          have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
        have e : embRK K R τ ((RingEquiv.refl (FF (inp.C.baseChange K))).symm
            ((algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) X : Risch.GC.K.OC (inp.C.baseChange K)) :
              FF (inp.C.baseChange K))) = R.x := by
          rw [← embRK_xF_K K R τ, Risch.GC.K.xF_eq_algebraMap]; rfl
        rw [e] at h2
        have hφ : q.φ R.x ≠ 0 := (_root_.map_ne_zero _).2 hx0
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ] at h2
        have : (0 : ℤ) ≤ (q.φ R.x).order := by exact_mod_cast h2
        omega)
  exact ⟨q, k, hk, hread⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **Readings at every infinite place of `C_K`.** -/
theorem readsK_inf (hK : Algebra.IsAlgebraic ℚ K) (R : AlgReal inp Ck L) (hC : CHyp inp.C) {B Bi : OrderBasis}
    {mc mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (τ : K →+* Ck)
    (w' : Risch.GC.K.InfPlace (inp.C.baseChange K)) :
    ReadsAt (embRK K R τ) (Risch.GC.K.phiInf (inp.C.baseChange K)) τ w'.1 := by
  intro σ hστ
  have hB := C5c.accept_checkMax hA
  have hirrI : Irreducible inp.C.atInf.toPolyK := Fact.out
  have hnI : 2 ≤ inp.C.atInf.n := hC.hn
  have hlI : inp.C.atInf.low.length = inp.C.atInf.n := Risch.GC.R2.atInf_low_length inp.C
  obtain ⟨Bi', mci', -, hBi'⟩ := Risch.GC.R2.round2_total hnI hlI
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr inp.C.atInf hirrI hnI hlI)
  have hmaxI := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi')
  have hspanI := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi' mci' hBi'
  obtain ⟨-, hmaxKI⟩ := C6a.basisFacts_bcC (K := K) inp.C hB (Risch.GC.K.checkMaxAt_of_checkMax hBi')
  have hBK : checkMax (inp.C.baseChange K).atInf (OrderBasis.bc (K := K) Bi') (MaxCert.bc (K := K) mci') = true := by
    have h := CM.checkMax_map (Rat.castHom K) inp.C.atInf Bi' mci'
    rw [C6a.mapC_rat, C6a.mapB_rat, C6a.mapMC_rat, hBi', ← M2.atInf_baseChange] at h
    exact h
  have hspanKI := Risch.GC.K.span_eq_integralClosure (inp.C.baseChange K).atInf _ _ hBK
  obtain ⟨q, hread, hseen⟩ := reads_transfer K hK R τ (Risch.GC.K.phiInf inp.C)
    (Risch.GC.K.phiInf (inp.C.baseChange K)) (M2.bcMapInf K inp.C)
    (fun a => by
      have h := RingHom.congr_fun (M2.phiInf_bcMap K inp.C) a
      rw [← Risch.K0.Wrap.phiInf_eq] at h
      exact h)
    (M2.cb_psi_poly inp.C.atInf (inp.C.baseChange K).atInf (M2.bcMapInf K inp.C) (M2.cb_bcMapInf_algebraMap K inp.C))
    (fun c => Risch.GC.K.phiInf_const _ c)
    (span_image K (M2.bcMapInf K inp.C) (M2.bcMapInf_y K inp.C) (M2.cb_bcMapInf_algebraMap K inp.C) rfl
      hmaxI hspanI hmaxKI hspanKI) w'.1 (fun v hv => readsQ_inf R hC ⟨v, hv w'.2⟩) σ hστ
  obtain ⟨k, hk⟩ := over_of_reads (embRK K R τ) _ τ (M2.embRK_C K R τ) w'.1 σ q hread hseen
    (fun P k hDG => by
      rcases P with v'' | w
      · exfalso
        have hx0 : R.x ≠ 0 := fun h => by
          have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
        have hxF0 : xF (inp.C.baseChange K) ≠ 0 := fun h => hx0 (by rw [← embRK_xF_K K R τ, h, map_zero])
        have e1 : ((algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) X : Risch.GC.K.OC (inp.C.baseChange K)) :
            FF (inp.C.baseChange K)) = xF (inp.C.baseChange K) := (Risch.GC.K.xF_eq_algebraMap).symm
        have h1 := order_nonneg_fin K (embRK K R τ) q v'' hDG
          (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) X) (by rw [e1]; exact hxF0)
        rw [e1, embRK_xF_K] at h1
        obtain ⟨h2, h3⟩ := hread (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) X)
        rw [Ideal.Quotient.eq_zero_iff_mem.2 w'.2, map_zero] at h3
        have e2 : (Risch.GC.K.phiInf (inp.C.baseChange K)).symm
            ((algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) X :
              Risch.GC.K.OC (inp.C.baseChange K).atInf) : FF (inp.C.baseChange K).atInf) =
            (xF (inp.C.baseChange K))⁻¹ := by
          rw [RingEquiv.symm_apply_eq, map_inv₀, Risch.GC.K.phiInf_xF, inv_inv, Risch.GC.K.xF_eq_algebraMap]; rfl
        rw [e2, map_inv₀, embRK_xF_K, map_inv₀] at h2 h3
        have hφ : q.φ R.x ≠ 0 := (_root_.map_ne_zero _).2 hx0
        have hφi : (q.φ R.x)⁻¹ ≠ 0 := inv_ne_zero hφ
        have h4 := M1.order_pos_of hφi h2 h3
        have h5 : ((q.φ R.x)⁻¹).order = -(q.φ R.x).order := by
          have := HahnSeries.order_mul hφi hφ
          rw [inv_mul_cancel₀ hφ, HahnSeries.order_one] at this
          omega
        omega
      · exact ⟨w.1, hDG⟩)
  exact ⟨q, k, hk, hread⟩

/-- **Coordinates over `K`** (from `coordQ` through `bcMap`). -/
theorem coordK (R : AlgReal inp Ck L) (hC : CHyp inp.C) {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (τ : K →+* Ck) (z : L)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :
    ∃ (H : K[X]) (m : ℕ) (bb : Fin m → FF (inp.C.baseChange K)) (P : Fin m → Ck[X]), H ≠ 0 ∧
      embRK K R τ (algebraMap K[X] (FF (inp.C.baseChange K)) H) * z = ∑ k, aeval R.x (P k) * embRK K R τ (bb k) := by
  obtain ⟨H, m, bb, P, hH, heq⟩ := coordQ R hC hA z hz
  refine ⟨H.map (Rat.castHom K), m, fun k => M2.bcMap K inp.C (bb k), P,
    (Polynomial.map_ne_zero_iff (Rat.castHom K).injective).2 hH, ?_⟩
  rw [← M2.cb_psi_poly inp.C (inp.C.baseChange K) (M2.bcMap K inp.C) (M2.bcMap_algebraMap K inp.C),
    M2.embRK_bcMap, heq]
  simp only [M2.embRK_bcMap]

/-- **The constants of `FF C_K`** (on the mapped certificate). -/
theorem kconstK {B Bi : OrderBasis} {mc mci : MaxCert} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (a : FF (inp.C.baseChange K))
    (h : ∀ P, Risch.GC.K.Place.val (inp.C.baseChange K) P a ≤ 1) : ∃ c : K, a = algebraMap K _ c := by
  have hA' : AC.checkAccept (CM.mapC (Rat.castHom K) inp.C) (CM.mapB (Rat.castHom K) B)
      (CM.mapMC (Rat.castHom K) mc) (CM.mapB (Rat.castHom K) Bi) (CM.mapMC (Rat.castHom K) mci) δ = true := by
    rw [AC.checkAccept_map]; exact hA
  rw [C6a.mapC_rat] at hA'
  exact kconst_of_accept hA' a h

end InstK

end Risch.GC.C6c
