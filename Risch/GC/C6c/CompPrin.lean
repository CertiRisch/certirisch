import Risch.GC.C6c.PrinRead
import Risch.GC.C6c.CompOne

/-!
# ADR 0065 C6c-2-S6 `prinOfC_complete`

P6-S6's completeness for class C, from the blocks: the kernel is nontrivial (`kernelC_ne`); any nonzero kernel
vector is the principal function (`genC`); its inverse has coordinates within `invOfC`'s unknowns
(`exists_clearedC` for `−E`) so `invOfC` solves (`invOfC_some`); the readings are exact under `precC`
(`ordFin_exactC`, `ordInf_exactC`); `leqN`'s length comparison is `hone` (§28.13).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial Matrix
open Risch.AlgC (IrrCertSystem)
open Risch.AlgC.M2 (combUK monoUK extVK)

local notation "tp" => CPolynomial.toPoly

section Prin

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

set_option maxHeartbeats 1600000 in
/-- **C6c-2-S6 `prinOfC_complete`** (P6-S6's completeness for class C). On an accepted curve, a support with
`SuppFacts` and enough precision (`precC`), a principal `wdiv s m` gives an answer. -/
theorem prinOfC_complete (S : IrrCertSystem K W) [PerfectField K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δs : List ℤ} (hA : AC.checkAccept C B mc Bi mci δs = true)
    (hone : mc.one.length ≤ C.n) {Bs : OrderBasis K}
    {mcs : MaxCert K} (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hp : precC C B Bi δs s m = true)
    (hpr : ∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧
      Risch.GC.K.PrincipalRel C E 0 a) :
    (prinOfC C B mc Bi δs s m).isSome := by
  classical
  obtain ⟨E, a, hE, ha⟩ := hpr
  obtain ⟨-, -, h3⟩ := Risch.GC.K.checkMults_spec hm
  obtain ⟨x, hx0, hx⟩ := kernelC_ne hA hs hm hp E a hE ha
  have hfind := Risch.AlgC.M2.find_kernelF_isSomeK _ x hx hx0
  have hlenA := Risch.AlgC.M2.aexpOfK_length hm
  have hlenA' := Risch.AlgC.M2.aexpOfK_length (Risch.AlgC.M2.checkMults_negMK hm)
  have hδ : tp (deltaC s m) ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : algebraMap (Polynomial K) (FF C) (tp (deltaC s m)) ≠ 0 := fun h0 =>
    hδ (Risch.GC.K.algebraMap_injective C (h0.trans (map_zero _).symm))
  unfold prinOfC
  dsimp only
  split
  · rename_i hnone
    have hnone' : ((Risch.Linear.kernelF _ _ (prinMatC C B Bi δs s m)).find? fun v => decide (v ≠ 0)) = none :=
      hnone
    exact absurd hnone' (Option.isSome_iff_ne_none.1 hfind)
  rename_i v hv
  have hv' : ((Risch.Linear.kernelF _ _ (prinMatC C B Bi δs s m)).find? fun w => decide (w ≠ 0)) = some v := hv
  have hvmem := List.mem_of_find?_eq_some hv'
  have hv0 : v ≠ 0 := by have := List.find?_some hv'; simpa using this
  rw [Risch.Linear.kernelF_eq] at hvmem
  have hvker := (Risch.Linear.kernel_spec _ _ _).1 v hvmem
  have hgen := genC hA hs hm hp E a hE ha v hvker hv0
  set u := combUK C.n (unkC C.n (boundC (deltaC s m).natDegree m) δs) (extVK v) with hudef
  set f := Risch.GC.K.vecL B C u / algebraMap (Polynomial K) (FF C) (tp (deltaC s m)) with hfdef
  have hu : Risch.GC.K.vecL B C u = algebraMap (Polynomial K) (FF C) (tp (deltaC s m)) * f := by
    rw [hfdef, mul_div_cancel₀ _ hδA]
  have hvb : ∀ P : Risch.GC.K.Place C, Risch.GC.K.Place.val C P f = WithZero.exp (-Risch.GC.K.wdivFun C s m P) :=
    fun P => Risch.AlgC.M2.val_a_eqK m E f hE hgen P
  -- the inverse
  have haInv : Risch.GC.K.PrincipalRel C (-E) 0 f⁻¹ := by
    refine ⟨inv_ne_zero hgen.1, fun P => ?_⟩
    rw [Risch.AlgC.M2.placeVal_invK, hvb, ← WithZero.exp_neg]
    congr 1
    simp [hE]
  have hE' : ⇑(-E) = Risch.GC.K.wdivFun C s (Risch.AlgC.M1.negM m) := by
    rw [Risch.AlgC.M2.wdivFun_negMK, ← hE]; rfl
  obtain ⟨u0', -, hu0', hdeg'⟩ := exists_clearedC hA hs (Risch.AlgC.M1.negM m) (Risch.AlgC.M2.checkMults_negMK hm) (-E) _
    hE' haInv
  have hprod : Risch.GC.K.vecL B C u * Risch.GC.K.vecL B C u0' =
      algebraMap (Polynomial K) (FF C) (tp (deltaC s m * deltaC s (Risch.AlgC.M1.negM m))) := by
    rw [hu, hu0', CPolynomial.toPoly_mul, map_mul]
    have hf0 := hgen.1
    field_simp
  obtain ⟨u', hinv, hu'len, hprodc⟩ := invOfC_some hs.fin u (deltaC s m) (deltaC s (Risch.AlgC.M1.negM m))
    (boundC (deltaC s (Risch.AlgC.M1.negM m)).natDegree (Risch.AlgC.M1.negM m)) δs u0' hdeg' hprod
  split
  · rename_i hnone
    have hnone' : invOfC C mc u (deltaC s m) (deltaC s (Risch.AlgC.M1.negM m))
        (unkC C.n (boundC (deltaC s (Risch.AlgC.M1.negM m)).natDegree (Risch.AlgC.M1.negM m)) δs) = none := hnone
    rw [hinv] at hnone'
    exact absurd hnone' (by simp)
  rename_i u'' hu''
  have hu3 : invOfC C mc u (deltaC s m) (deltaC s (Risch.AlgC.M1.negM m))
      (unkC C.n (boundC (deltaC s (Risch.AlgC.M1.negM m)).natDegree (Risch.AlgC.M1.negM m)) δs) = some u'' := hu''
  rw [hinv, Option.some_inj] at hu3
  subst hu3
  have hdegu : ∀ j < C.n, lget u j ≠ 0 →
      ((lget u j).natDegree : ℤ) + δs.getD j 0 ≤ boundC (deltaC s m).natDegree m :=
    fun j hj h0 => deg_combUK_leC (extVK v) j hj h0
  obtain ⟨hpF, hpI⟩ := precC_spec hp
  have hc' : Risch.GC.K.checkPrinRest C B mc s m (Risch.AlgC.M2.zeroOnK s)
      ⟨u, Risch.AlgC.M2.aexpOfK s m, u', Risch.AlgC.M2.aexpOfK s (Risch.AlgC.M1.negM m)⟩ = true := by
    unfold Risch.GC.K.checkPrinRest
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hm, Risch.AlgC.M2.checkMults_zeroOnK s⟩, Risch.AlgC.M2.length_combUK _ _ _⟩, hu'len⟩,
      by simp [hlenA]⟩, by simp [hlenA']⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨fun i hi => hprodc i hi, by simp [prodCoords]⟩, ?_⟩
      simpa [lscale] using hone
    · intro fde hfde wde hwde
      obtain ⟨k, hk1, hk2, hk3, rfl⟩ := Risch.GC.K.mem_zip_zip hfde
      obtain ⟨i, hi1, hi2, hi3, rfl⟩ := Risch.GC.K.mem_zip_zip hwde
      simp only at hi1 hi2 hi3 ⊢
      have hz0 : (Risch.AlgC.M2.zeroOnK s).fin[k][i] = 0 := by simp [Risch.AlgC.M2.zeroOnK]
      rw [hz0, sub_zero]
      have hmk : (s.fins[k], m.fin[k]) ∈ s.fins.zip m.fin :=
        List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
      have hmi : (s.fins[k].places[i], m.fin[k][i]) ∈ s.fins[k].places.zip m.fin[k] :=
        List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
      obtain ⟨hok, hok0⟩ := hpF _ hmk _ hmi
      exact ordFin_exactC hs k hk1 i hi1 hδ (m.fin[k][i]) hok hok0 u f hu fun v' hv' => by
        rw [hvb, Risch.GC.K.wdivFun_inl_of C hs hm k hk1 i hi1 v' hv', List.getD_eq_getElem _ _ hk2,
          List.getD_eq_getElem _ _ hi2]
    · intro y hy
      obtain ⟨i, hi1, hi2, hi3, rfl⟩ := Risch.GC.K.mem_zip_zip hy
      simp only at hi1 hi2 hi3 ⊢
      have hz0 : (Risch.AlgC.M2.zeroOnK s).inf[i] = 0 := by simp [Risch.AlgC.M2.zeroOnK]
      rw [hz0, sub_zero]
      have hmi : (s.inf.places[i], m.inf[i]) ∈ s.inf.places.zip m.inf :=
        List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
      obtain ⟨-, -, hpr3⟩ := hpI _ hmi
      have := ordInf_exactC hA hs hm E hE f hgen i hi1 hδ _ u hdegu hu (by
        rw [List.getD_eq_getElem _ _ hi2]; exact hpr3)
      rw [List.getD_eq_getElem _ _ hi2] at this; exact this
  split
  · rfl
  · rename_i hneg
    exact absurd hc' hneg

end Prin

end Risch.GC.C6c
