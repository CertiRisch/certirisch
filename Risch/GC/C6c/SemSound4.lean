import Risch.GC.C6c.SemSound3

/-!
# ADR 0065 C6c-6, toward S13: the `Kᵢ` branch's `notPrin` (E5)

`rbCoreK`: under an elementary integral, each coordinate divisor `D₁ₖ = wdiv s (Δₖ/gₖ)` over `Kᵢ` has degree `0` (S10,
`deg_divOf` with the acceptance certificate mapped to `Kᵢ`, `checkAccept_map`). Then the degree gate passes (S8 over
`Kᵢ`) and, at genus `0` (the mapped certificate keeps `δ`), `D₁ₖ` is principal (CG-2), so `prinOfC` answers on the
lifted support (`prinOfC_complete`, `precC_liftSuppC`): `rbAtC0` is never `notPrin` (`rbAt_ne_notPrin`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local instance instFactMonicSS4 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

lemma le_foldl_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons y l ih => rw [List.foldl_cons]; exact le_trans (le_max_left a y) (ih _)

lemma le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max_init _ _)
    · exact ih hx _

/-- The acceptance certificate, mapped to `K`. -/
lemma checkAccept_bc (K : Type) [Field K] [DecidableEq K] [CharZero K] {C : Curve} {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    AC.checkAccept (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc) (OrderBasis.bc Bi) (MaxCert.bc mci) δ = true :=
  (AC.checkAccept_map (Rat.castHom K) C B mc Bi mci δ).trans hA

section Core

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **The `Kᵢ` branch's core**, per coordinate. -/
theorem rbCoreK [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (k : ℕ) (hk : k < mDs.length)
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    ∃ Bs mcs, Risch.GC.K.SuppFacts (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i)).toIrrCert
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (OrderBasis.bc B) (MaxCert.bc mc) Bs mcs s ∧
      Risch.GC.K.checkMults s (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) = true ∧
      ∃ D₁ : Risch.GC.K.Divisor (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))),
        ⇑D₁ = Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
          (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) ∧
        C5c.Divisor.deg (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) D₁ = 0 := by
  have hB := checkMax_of_accept hA
  have hV := C4.hermC_V hB (gC inp B mc) hd
  obtain ⟨m', s0, mDs', Bi'', mci'', hsome, -, -, hsF, -, hcm, -⟩ :=
    C6a.resDivCK_spec inp.C B mc hB hC.hn hC.hl (remC inp B mc) hV.2 hV.1 i hi h2
  have hsome' := hsome
  rw [hsome] at hs
  cases hs
  have hm₁ := checkMults_divMults s _ (scaleOf (mDs.getD k default)) (hcm k hk)
  obtain ⟨D₁, hD₁⟩ := Risch.GC.K.wdiv_exists_of _ _ _ _ _ s _ hsF hm₁
  refine ⟨_, _, hsF, hm₁, D₁, hD₁, ?_⟩
  have hD : ⇑(scaleOf (mDs.getD k default) • D₁) = Risch.GC.K.wdivFun
      (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s (mDs.getD k default) := by
    funext Q
    rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD₁ Q]
    conv_rhs => rw [← scaleM_divMults (mDs.getD k default)]
    exact (Risch.GC.K.wdivFun_scaleM _ _ _ _ Q).symm
  obtain ⟨N, hN, a, ha⟩ := torsion_of_elementary_CK hC hA hd i hi h2 hsome' k hk R hel _ hD
  exact deg_zero_of_torsion (checkAccept_bc _ hA) D₁ _ N (scaleOf_pos _) hN a ha

/-- **E5: under an elementary integral at genus `0`, no factor is `notPrin`.** -/
theorem rbAt_ne_notPrin [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hg : C5c.genusC δ = 0) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    (rbAtC0 inp B mc Bi δ i).isNotPrin = false := by
  unfold rbAtC0
  dsimp only
  split_ifs with hc hlin
  · have := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
      ⟨irreducible_bc_of_accept _ hA⟩
    have hAK := checkAccept_bc (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) hA
    unfold rbFactorC0
    dsimp only
    rcases hr : C6a.resDivCK inp.C B mc (remC inp B mc) i with _ | ⟨m, s, mDs⟩
    · rfl
    dsimp only
    split_ifs with hdeg hall
    · exfalso
      obtain ⟨gd, hgd, hne⟩ := List.any_eq_true.1 hdeg
      obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hΔ
      have hkd : mDs[k] = mDs.getD k default := (List.getD_eq_getElem _ _ hk).symm
      obtain ⟨Bs, mcs, hsF, hm₁, D₁, hD₁, hdeg0⟩ := rbCoreK hC hA hd i hi hc.1 hr k hk R hel
      rw [deg_wdiv_eq_degWK _ _ s hsF _ hm₁ D₁ hD₁, ← hkd] at hdeg0
      simp [hdeg0] at hne
    · rfl
    · exfalso
      apply hall
      refine List.all_eq_true.2 fun x hx => ?_
      obtain ⟨gd, hgd, rfl⟩ := List.mem_map.1 hx
      obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hgd
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hΔ
      have hkd : mDs[k] = mDs.getD k default := (List.getD_eq_getElem _ _ hk).symm
      obtain ⟨Bs, mcs, hsF, hm₁, D₁, hD₁, hdeg0⟩ := rbCoreK hC hA hd i hi hc.1 hr k hk R hel
      obtain ⟨-, φ, hφ⟩ := C5c.principal_of_genus0 hAK hg D₁ hdeg0
      set Nm := ((mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)).map fun gd =>
        precNC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (OrderBasis.bc B)
          (OrderBasis.bc Bi) δ s gd.2).foldl max 0 with hNm
      obtain ⟨hs', hcm, hw, -⟩ := liftSuppC_spec _ _ s hsF Nm
      have hle : precNC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (OrderBasis.bc B)
          (OrderBasis.bc Bi) δ s (divMults (scaleOf mDs[k]) mDs[k]) ≤ Nm :=
        by
          rw [hNm]
          apply le_foldl_max_of_mem
          exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨mDs[k], List.getElem_mem hk, rfl⟩, rfl⟩
      rw [hkd] at hle ⊢
      have hone : (MaxCert.bc (K := NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) mc).one.length ≤
          (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).n := by
        have := absIrrDecide_one_length inp.C hacc
        simp only [MaxCert.bc, List.length_map]
        exact this
      have h := prinOfC_complete _ _ hAK hone _ hs' _ (by rw [hcm]; exact hm₁)
        (precC_liftSuppC _ _ hAK s hsF _ hm₁ _ hle) ⟨D₁, φ, by rw [hw]; exact hD₁, hφ⟩
      simpa using h
  · rfl
  · rfl

end Core

end Risch.GC.C6c
