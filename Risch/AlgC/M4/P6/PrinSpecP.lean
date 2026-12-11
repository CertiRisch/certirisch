import Risch.AlgC.M4.P6.PrinGenP
import Risch.AlgC.M3.OrdInfExact3
import Risch.AlgC.M2.RB.PrinKSound

/-!
# ADR 0062 P6-S6 `prinOfP_spec`: soundness and completeness of `prinOfP`

- **soundness** (`prinOfP_sound`): an answer passes `checkPrinRest` on `powBK`/`mcPowP` (its self-check), hence gives
  `a` with `div a = wdiv s m` (`prin_sound_mixed`, any `SuppFacts` support);
- **completeness** (`prinOfP_complete`): on P, under `precPP` (the precision bound), a principal `wdiv s m` gives an
  answer: milestone 2's `prinOfK_complete` with P's kernel (`prinP_kernel_ne`, `prinP_gen`), inverse (`invOfP_some`)
  and readings (`ordFin_exactK`, `ordInf_exact3`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open CompPoly Risch Risch.GC Risch.GC.K Risch.Linear Polynomial Risch.AlgC.M2 IsDedekindDomain Matrix
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

section Complete

variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

set_option maxHeartbeats 1600000 in
/-- **P6-S6, completeness.** -/
theorem prinOfP_complete (hc : CtxP S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true)
    (hp : precPP C s m = true)
    (hpr : ∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s m ∧ PrincipalRel C E 0 a) :
    (prinOfP C s m).isSome := by
  classical
  obtain ⟨E, a, hE, ha⟩ := hpr
  obtain ⟨-, -, h3⟩ := checkMults_spec hm
  have hs := hc.hs
  have hn2 : 2 ≤ C.n := by have := hc.hC.1; omega
  obtain ⟨x, hx, hx0⟩ := prinP_kernel_ne hc hm hp E a hE ha
  have hfind := find_kernelF_isSomeK _ x hx hx0
  have hlenA := aexpOfK_length hm
  have hlenA' := aexpOfK_length (checkMults_negMK hm)
  have hδ : tp (deltaP s m) ≠ 0 := toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp (deltaP s m)) ≠ 0 := fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  have he1 : ∀ w ∈ s.inf.places, w.e = 1 := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact (precPP_inf hm hp i hi).1
  unfold prinOfP
  dsimp only
  split
  · rename_i hnone
    have hnone' : ((kernelF _ _ (prinMatP C s m (boundOfP C s m) (deltaP s m).natDegree
        (unkP C.n (boundOfP C s m)))).find? fun v => decide (v ≠ 0)) = none := hnone
    exact absurd hnone' (Option.isSome_iff_ne_none.1 hfind)
  rename_i v hv
  have hv' : ((kernelF _ _ (prinMatP C s m (boundOfP C s m) (deltaP s m).natDegree
      (unkP C.n (boundOfP C s m)))).find? fun v => decide (v ≠ 0)) = some v := hv
  have hvmem := List.mem_of_find?_eq_some hv'
  have hv0' := List.find?_some hv'
  have hv0 : v ≠ 0 := of_decide_eq_true hv0'
  rw [kernelF_eq] at hvmem
  have hvker := (kernel_spec _ _ _).1 v hvmem
  obtain ⟨q, hq, hu⟩ := prinP_gen hc hm hp E a hE ha v hvker hv0
  have hqA : ιA (Polynomial.C q) ≠ 0 := by
    have hC0 : Polynomial.C q ≠ 0 := Polynomial.C_ne_zero.2 hq
    exact fun h0 => hC0 (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hb0 : ιA (Polynomial.C q) * a ≠ 0 := mul_ne_zero hqA ha.1
  have hvb : ∀ P : Place C, Place.val C P (ιA (Polynomial.C q) * a) = WithZero.exp (-wdivFun C s m P) :=
    fun P => by rw [placeVal_mulK, val_C_K q hq, one_mul, val_a_eqK m E a hE ha]
  -- the inverse
  have haInv : PrincipalRel C (-E) 0 (ιA (Polynomial.C q) * a)⁻¹ := by
    refine ⟨inv_ne_zero hb0, fun P => ?_⟩
    rw [placeVal_invK, hvb, ← WithZero.exp_neg]
    congr 1
    simp [hE]
  have hE' : ⇑(-E) = wdivFun C s (M1.negM m) := by rw [wdivFun_negMK, ← hE]; rfl
  have hlenNeg : (M1.negM m).inf.length = s.inf.places.length := by simp [M1.negM, h3]
  obtain ⟨u0', hu0', hdeg'⟩ := exists_clearedP hs hc.hC hc.hsq hc.hsm hc.hmaxP hc.hspan (M1.negM m)
    (checkMults_negMK hm) he1 (-E) _ hE' haInv (boundOfP C s (M1.negM m))
    (fun i hi => boundOfP_ge i (by omega))
  have hprod : vecL (powBK C.n) C (combUK C.n (unkP C.n (boundOfP C s m)) (extVK v)) * vecL (powBK C.n) C u0' =
      ιA (tp (deltaP s m * deltaP s (M1.negM m))) := by
    erw [hu]
    rw [hu0', CPolynomial.toPoly_mul, map_mul]
    have ha0 := ha.1
    field_simp
  obtain ⟨u', hinv, hu'len, hprodc⟩ := invOfP_some hc.hmaxP _ (deltaP s m) (deltaP s (M1.negM m))
    (boundOfP C s (M1.negM m)) u0' (fun k hk h0 => by
      rw [← CPolynomial.natDegree_toPoly]
      exact hdeg' k hk fun h => h0 (by rw [h, CPolynomial.toPoly_zero])) hprod
  split
  · rename_i hnone
    have hnone' : invOfP C (combUK C.n (unkP C.n (boundOfP C s m)) (extVK v)) (deltaP s m) (deltaP s (M1.negM m))
        (boundOfP C s (M1.negM m)) = none := hnone
    rw [hinv] at hnone'
    exact absurd hnone' (by simp)
  rename_i u'' hu''
  have hu3 : invOfP C (combUK C.n (unkP C.n (boundOfP C s m)) (extVK v)) (deltaP s m) (deltaP s (M1.negM m))
      (boundOfP C s (M1.negM m)) = some u'' := hu''
  rw [hinv, Option.some_inj] at hu3
  subst hu3
  have hdegu : ∀ j < C.n, lget (combUK C.n (unkP C.n (boundOfP C s m)) (extVK v)) j ≠ 0 →
      (lget (combUK C.n (unkP C.n (boundOfP C s m)) (extVK v)) j).natDegree + C.infExp * j ≤ boundOfP C s m := fun j hj h0 => by
    rw [hc.hE, one_mul, CPolynomial.natDegree_toPoly]
    exact deg_combUK_leP (extVK v) j hj fun h => h0 ((CPolynomial.toPoly_eq_zero_iff _).1 h)
  have hc' : checkPrinRest C (powBK C.n) (mcPowP C) s m (zeroOnK s)
      ⟨combUK C.n (unkP C.n (boundOfP C s m)) (extVK v), aexpOfK s m, u', aexpOfK s (M1.negM m)⟩ = true := by
    unfold Risch.GC.K.checkPrinRest
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hm, checkMults_zeroOnK s⟩, length_combUK _ _ _⟩, hu'len⟩, by simp [hlenA]⟩,
      by simp [hlenA']⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨fun i hi => hprodc i hi, by simp [prodCoords]⟩, ?_⟩
      simp [lscale, mcPowP]; omega
    · intro fde hfde wde hwde
      obtain ⟨k, hk1, hk2, hk3, rfl⟩ := mem_zip_zip hfde
      obtain ⟨i, hi1, hi2, hi3, rfl⟩ := mem_zip_zip hwde
      simp only at hi1 hi2 hi3 ⊢
      have hz0 : (zeroOnK s).fin[k][i] = 0 := by simp [zeroOnK]
      rw [hz0, sub_zero]
      have hpF := precPP_fin hp
      have hmk : (s.fins[k], m.fin[k]) ∈ s.fins.zip m.fin :=
        List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
      have hpk := (List.all_eq_true.1 hpF) _ hmk
      have hmi : (s.fins[k].places[i], m.fin[k][i]) ∈ s.fins[k].places.zip m.fin[k] :=
        List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
      have hpi := (List.all_eq_true.1 hpk) _ hmi
      simp only [decide_eq_true_eq] at hpi
      have hA := aexpOfK_getD hm k hk1
      rw [List.getD_eq_getElem _ _ hk2] at hA
      erw [ordFin_exactK hs hc.hmaxP k hk1 i hi1 (aexpOfK s m) hlenA _ (m.fin[k][i]) _ hu (fun v' hv' => by
        rw [hvb, wdivFun_inl_of C hs hm k hk1 i hi1 v' hv', List.getD_eq_getElem _ _ hk2,
          List.getD_eq_getElem _ _ hi2]) (by rw [hA]; exact hpi.1) (by rw [hA]; exact hpi.2)]
    · intro y hy
      obtain ⟨i, hi1, hi2, hi3, rfl⟩ := mem_zip_zip hy
      simp only at hi1 hi2 hi3 ⊢
      have hz0 : (zeroOnK s).inf[i] = 0 := by simp [zeroOnK]
      rw [hz0, sub_zero]
      obtain ⟨he, hpr⟩ := precPP_inf hm hp i hi1
      rw [List.getD_eq_getElem _ _ hi2] at hpr
      erw [M3.ordInf_exact3 hs hc.hmaxP (by omega) i hi1 (deltaP s m) hδ _
        (boundOfP C s m)
        (by rw [hc.hE, one_mul]; unfold boundOfP boundPrinP; omega) hdegu _ (fun w' hw' => by
          erw [hu]
          rw [mul_div_cancel_left₀ _ hδA, hvb, wdivFun_inr_of C hs hm i hi1 w' hw',
            List.getD_eq_getElem _ _ hi2])
        (by rw [he]; push_cast; linarith)]
  split
  · rfl
  · rename_i hneg
    exact absurd hc' hneg

end Complete

/-- **P6-S6, soundness.** An answer of `prinOfP` passes its self-check, and on any `SuppFacts` support it gives `a`
with `div a = wdiv s m`. -/
theorem prinOfP_sound {S : IrrCertSystem K W} (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K)
    (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) (hs : SuppFacts S C B mc Bi mci s)
    (hmaxP : BasisFacts C (powBK C.n) (mcPowP C)) (m : Mults) (pc : PCert K) (h : prinOfP C s m = some pc) :
    checkPrinRest C (powBK C.n) (mcPowP C) s m (zeroOnK s) pc = true ∧
      ∃ D E : Divisor C, ⇑D = wdivFun C s m ∧ ⇑E = wdivFun C s (zeroOnK s) ∧
        PrincipalRel C D E (aElem C (powBK C.n) s pc) :=
  ⟨prinOfP_check C s m pc h,
    prin_sound_mixed C B mc Bi mci s m (zeroOnK s) pc hs (powBK C.n) (mcPowP C) hmaxP (prinOfP_check C s m pc h)⟩

end Risch.AlgC.M4.P6
