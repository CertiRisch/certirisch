import Risch.AlgC.M1.PrinAux

/-!
# ADR 0054 stage M1e: **M1-S11**, `prinOf` decides principality (amendment D's statement)

`prinOf_spec`: on a checked support with the precision hypothesis `precP`, every answer passes
`checkPrinP` against the zero divisor (the self-check), and `prinOf` answers whenever `D` is
principal. The proof: `prinOf_kernel_ne` (a nonzero kernel), `prinOf_gen` (any nonzero kernel
vector is `δ·q·a`, through `L(0) = ℚ`), `exists_cleared` and `invOf_some` for the inverse, and the
exact readings `ordFin_exact`, `ordInf_powB_gen`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial IsDedekindDomain Matrix

local notation "tp" => CPolynomial.toPoly

section
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

lemma placeVal_mul (P : Place C) (x y : FF C) : Place.val C P (x * y) = Place.val C P x * Place.val C P y := by
  cases P <;> simp [Place.val, map_mul]

lemma placeVal_inv (P : Place C) (x : FF C) : Place.val C P x⁻¹ = (Place.val C P x)⁻¹ := by
  cases P <;> simp [Place.val, map_inv₀]

end

/-- **M1-S11 (amendment D).** -/
theorem prinOf_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults) (hm : checkMults s mD = true)
    (hp : precP C s mD = true) :
    (∀ pc, prinOf C s mD = some pc → checkPrinP C s mD (Mults.zeroOn s) pc = true) ∧
    ((∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s mD ∧ PrincipalRel C E 0 a) →
      (prinOf C s mD).isSome) := by
  classical
  refine ⟨fun pc hpc => prinOf_sound C s mD pc hpc, ?_⟩
  rintro ⟨E, a, hE, ha⟩
  have hS := h
  have hF := checkSuppP_facts hs
  obtain ⟨T, -, hn2, -⟩ := infData_facts hS
  simp only [precP, Bool.and_eq_true] at hp
  obtain ⟨hpF, hpI⟩ := hp
  -- the place at infinity
  have hi0 : 0 < s.inf.places.length := by rw [inf_len_one C hS s hs]; exact Nat.one_pos
  have pci : PlaceCheck C.atInf (biInf C) pX (s.inf.places[0]) := by
    have := placeCheck_of ((checkFibre_spec hF.fibInf).1 _ (List.getElem_mem hi0)); rwa [hF.piInf] at this
  have : Fact (Irreducible (tp (s.inf.places[0]).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pci.μIrr⟩
  obtain ⟨w, ε, hε, huniq, hPw, hbr⟩ := inf_setup hS s hs hi0
  -- the kernel is nonzero
  obtain ⟨x, hx, hx0⟩ := prinOf_kernel_ne hS s hs mD hm hpF E a hE ha
  have hfind := find_kernelF_isSome _ x hx hx0
  have hlenA := aexpOf_length hm
  have hlenA' := aexpOf_length (checkMults_negM hm)
  have hδ : tp (piPow (s.fins.map (·.π)) (aexpOf s mD)) ≠ 0 := toPoly_piPow_ne_zero hF.fin s.fins hF.fibs _
  have hδA : algebraMap (Polynomial ℚ) (FF C) (tp (piPow (s.fins.map (·.π)) (aexpOf s mD))) ≠ 0 :=
    fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  unfold prinOf
  dsimp only
  split
  · rename_i hnone
    have hnone' : ((kernelF _ _ (prinMat C s mD (usOf C s mD))).find? fun v => decide (v ≠ 0)) = none := hnone
    exact absurd hnone' (Option.isSome_iff_ne_none.1 hfind)
  rename_i v hv
  have hv' : ((kernelF _ _ (prinMat C s mD (usOf C s mD))).find? fun v => decide (v ≠ 0)) = some v := hv
  have hvmem := List.mem_of_find?_eq_some hv'
  have hv0' := List.find?_some hv'
  have hv0 : v ≠ 0 := of_decide_eq_true hv0'
  rw [kernelF_eq] at hvmem
  have hvker := (kernel_spec _ _ _).1 v hvmem
  -- the generator
  obtain ⟨q, hq, hu1⟩ := prinOf_gen hS s hs mD hm hpF E a hE ha v hvker hv0
  have hu : vecL (powB C.n) C (combU C.n (usOf C s mD) (extV v)) =
      algebraMap (Polynomial ℚ) (FF C) (tp (piPow (s.fins.map (·.π)) (aexpOf s mD))) *
        (algebraMap (Polynomial ℚ) (FF C) (Polynomial.C q) * a) := hu1
  have hqA : algebraMap (Polynomial ℚ) (FF C) (Polynomial.C q) ≠ 0 := by
    have hC0 : Polynomial.C q ≠ 0 := Polynomial.C_ne_zero.2 hq
    exact fun h0 => hC0 (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hb0 : algebraMap (Polynomial ℚ) (FF C) (Polynomial.C q) * a ≠ 0 := mul_ne_zero hqA ha.1
  -- constants have valuation `1`
  have hCqinf : Place.val C (.inr w) (algebraMap (Polynomial ℚ) (FF C) (Polynomial.C q)) = 1 := by
    have := val_eq_of_bridge 0 (by
      rw [ord_phi_poly hε pci _ (Polynomial.C_ne_zero.2 hq), Polynomial.natDegree_C]; simp)
      (hbr (algebraMap (Polynomial ℚ) (FF C) (Polynomial.C q)))
    rwa [neg_zero, WithZero.exp_zero] at this
  have hCq : ∀ P : Place C, Place.val C P (algebraMap (Polynomial ℚ) (FF C) (Polynomial.C q)) = 1 := by
    intro P
    cases P with
    | inl v' => exact val_C_fin q hq v'
    | inr w' => rw [huniq w']; exact hCqinf
  have hvb : ∀ P : Place C, Place.val C P (algebraMap (Polynomial ℚ) (FF C) (Polynomial.C q) * a) =
      WithZero.exp (-wdivFun C s mD P) := fun P => by
    rw [placeVal_mul, hCq, one_mul, val_a_eq s mD E a hE ha]
  -- the inverse
  have haInv : PrincipalRel C (-E) 0 (algebraMap (Polynomial ℚ) (FF C) (Polynomial.C q) * a)⁻¹ := by
    refine ⟨inv_ne_zero hb0, fun P => ?_⟩
    rw [placeVal_inv, hvb, ← WithZero.exp_neg]
    congr 1
    simp [hE]
  have hE' : ⇑(-E) = wdivFun C s (negM mD) := by rw [wdivFun_negM, ← hE]; rfl
  obtain ⟨u0', hu0', hdeg'⟩ := exists_cleared hS s hs (negM mD) (checkMults_negM hm) (-E) _ hE' haInv
  rw [negM_inf] at hdeg'
  have hprod : vecL (powB C.n) C (combU C.n (usOf C s mD) (extV v)) * vecL (powB C.n) C u0' =
      algebraMap (Polynomial ℚ) (FF C) (tp (piPow (s.fins.map (·.π)) (aexpOf s mD) *
        piPow (s.fins.map (·.π)) (aexpOf s (negM mD)))) := by
    rw [hu, hu0', CPolynomial.toPoly_mul, map_mul]
    have ha0 := ha.1
    field_simp
  obtain ⟨u', hinv, hu'len, hprodc⟩ := invOf_some hS _ _ _ (mD.inf.getD 0 0) u0' hdeg' hprod
  split
  · rename_i hnone
    have hnone' : invOf C (combU C.n (usOf C s mD) (extV v)) (piPow (s.fins.map (·.π)) (aexpOf s mD))
        (piPow (s.fins.map (·.π)) (aexpOf s (negM mD))) (mD.inf.getD 0 0) = none := hnone
    rw [hinv] at hnone'
    exact absurd hnone' (by simp)
  rename_i u'' hu''
  have hu3 : invOf C (combU C.n (usOf C s mD) (extV v)) (piPow (s.fins.map (·.π)) (aexpOf s mD))
      (piPow (s.fins.map (·.π)) (aexpOf s (negM mD))) (mD.inf.getD 0 0) = some u'' := hu''
  rw [hinv, Option.some_inj] at hu3
  subst hu3
  -- the self-check passes
  have hc : checkPrinP C s mD (Mults.zeroOn s)
      ⟨combU C.n (usOf C s mD) (extV v), aexpOf s mD, u', aexpOf s (negM mD)⟩ = true := by
    unfold checkPrinP
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hm⟩, checkMults_zeroOn s⟩, length_combU _ _ _⟩, hu'len⟩, by simp [hlenA]⟩,
      by simp [hlenA']⟩, ?_⟩, ?_⟩, ?_⟩
    · -- the product
      simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨fun i hi => hprodc i hi, by simp [prodCoords]⟩, ?_⟩
      simp [lscale, mcPow_one C hS]; omega
    · -- the finite places
      intro fde hfde wde hwde
      obtain ⟨k, hk1, hk2, hk3, rfl⟩ := mem_zip_zip hfde
      obtain ⟨i, hi1, hi2, hi3, rfl⟩ := mem_zip_zip hwde
      simp only at hi1 hi2 hi3 ⊢
      have hz0 : (Mults.zeroOn s).fin[k][i] = 0 := by simp [Mults.zeroOn]
      rw [hz0, sub_zero]
      have hmk : (s.fins[k], mD.fin[k]) ∈ s.fins.zip mD.fin :=
        List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
      have hpk := (List.all_eq_true.1 hpF) _ hmk
      have hmi : (s.fins[k].places[i], mD.fin[k][i]) ∈ s.fins[k].places.zip mD.fin[k] :=
        List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
      have hpi := (List.all_eq_true.1 hpk) _ hmi
      simp only [decide_eq_true_eq] at hpi
      have hA := aexpOf_getD hm k hk1
      rw [List.getD_eq_getElem _ _ hk2] at hA
      rw [ordFin_exact C hS s hs k hk1 i hi1 (aexpOf s mD) hlenA _ (mD.fin[k][i]) _ hu (fun v' hv' => by
        rw [hvb, wdivFun_inl_of C hF hm k hk1 i hi1 v' hv', List.getD_eq_getElem _ _ hk2,
          List.getD_eq_getElem _ _ hi2]) (by rw [hA]; exact hpi.1) (by rw [hA]; exact hpi.2)]
    · -- the place at infinity
      intro y hy
      obtain ⟨i, hi1, hi2, hi3, rfl⟩ := mem_zip_zip hy
      simp only at hi1 hi2 hi3 ⊢
      have hi : i = 0 := by have := inf_len_one C hS s hs; omega
      subst hi
      have hz0 : (Mults.zeroOn s).inf[0] = 0 := by simp [Mults.zeroOn]
      rw [hz0, sub_zero]
      have hprec := (List.all_eq_true.1 hpI) _ (List.getElem_mem hi0)
      simp only [decide_eq_true_eq] at hprec
      have hune := vecL_ne_zero_iff _ (by rw [hu]; exact mul_ne_zero hδA hb0)
      obtain ⟨o, ho, hoo⟩ := ordInf_powB_gen C hS s hs 0 hi0 hprec _ hδ _ hune ε hε
      rw [hu, mul_div_cancel_left₀ _ hδA] at hoo
      have hval := hvb (.inr w)
      rw [wdivFun_inr_of C hF hm 0 hi0 w hPw] at hval
      have := orderTop_of_val _ hval (hbr _)
      rw [hoo, WithTop.coe_inj] at this
      rw [ho, this, List.getD_eq_getElem _ _ hi2]
  split
  · rfl
  · rename_i hneg
    exact absurd hc hneg

end Risch.AlgC.M1
