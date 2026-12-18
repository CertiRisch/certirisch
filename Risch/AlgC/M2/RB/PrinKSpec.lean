import Risch.AlgC.M2.RB.PrinKInv
import Risch.GC.K.Pad
import Risch.GC.K.PrinCompleteG5
import Risch.AlgC.M1.PrinThm

/-!
# ADR 0058 part B, B3: M2-S11K `prinOfK_spec`

`prinOfK` decides principality on any `SuppFacts` support of the base change of a `superM1` curve,
under `precPK`. Soundness: the self-check in `powBK` (`prinOfK_sound`, `prin_sound_mixed`).
Completeness (milestone 1's `prinOf_spec` over `K`): a principal `D` gives a nonzero kernel vector
(`prinOfK_kernel_ne`), any nonzero kernel vector is `δ·q·a` (`prinOfK_gen`, `L(0) = K`), the inverse
is found (`invOfK_some`), and the readings are exact (`ordFin_exactK`, `ordInf_exactK`), so the
self-check passes.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Risch.Linear Polynomial IsDedekindDomain Matrix

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

lemma negM_eqK (m : Mults) : M1.negM m = Risch.GC.K.scaleM (-1) m := by
  simp only [M1.negM, Risch.GC.K.scaleM, neg_one_mul]

omit [CharZero K] in
variable [PerfectField K] in
lemma checkMults_negMK {s : Risch.GC.K.WSuppK K W} {m : Mults} (h : Risch.GC.K.checkMults s m = true) :
    Risch.GC.K.checkMults s (M1.negM m) = true := by
  rw [negM_eqK]; exact Risch.GC.K.checkMults_scaleM _ h

omit [CharZero K] in
lemma checkMults_zeroOnK (s : Risch.GC.K.WSuppK K W) : Risch.GC.K.checkMults s (zeroOnK s) = true := by
  simp only [Risch.GC.K.checkMults, zeroOnK, Bool.and_eq_true, beq_iff_eq, List.length_map,
    List.all_eq_true, true_and, and_true]
  intro fm hfm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  simp [List.getElem_zip]

lemma mcPowK_one {C : Curve K} {f : Poly K} (hf : Risch.GC.K.superF C = some f) : (mcPowK C).one = [1] := by
  simp [mcPowK, hf, mcDiagK]

section
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

omit [CharZero K] in
variable [PerfectField K] [Algebra.IsSeparable (RatFunc K) (FF C)] in
lemma wdivFun_negMK (s : Risch.GC.K.WSuppK K W) (m : Mults) :
    Risch.GC.K.wdivFun C s (M1.negM m) = -Risch.GC.K.wdivFun C s m := by
  funext P
  rw [negM_eqK, Risch.GC.K.wdivFun_scaleM, Pi.neg_apply, neg_one_mul]

omit [CharZero K] in
variable [Algebra.IsSeparable (RatFunc K) (FF C)] in
lemma placeVal_mulK (P : Risch.GC.K.Place C) (x y : FF C) :
    Risch.GC.K.Place.val C P (x * y) = Risch.GC.K.Place.val C P x * Risch.GC.K.Place.val C P y := by
  cases P <;> simp [Risch.GC.K.Place.val, map_mul]

omit [CharZero K] in
variable [Algebra.IsSeparable (RatFunc K) (FF C)] in
lemma placeVal_invK (P : Risch.GC.K.Place C) (x : FF C) :
    Risch.GC.K.Place.val C P x⁻¹ = (Risch.GC.K.Place.val C P x)⁻¹ := by
  cases P <;> simp [Risch.GC.K.Place.val, map_inv₀]

lemma val_C_finK (q : K) (hq : q ≠ 0) (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    v.valuation (FF C) (ιA (Polynomial.C q)) = 1 := by
  rw [show ιA (Polynomial.C q) = algebraMap (Risch.GC.K.OC C) (FF C)
    (algebraMap (Polynomial K) (Risch.GC.K.OC C) (Polynomial.C q)) from rfl,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  have hu : IsUnit (algebraMap (Polynomial K) (Risch.GC.K.OC C) (Polynomial.C q)) :=
    (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hq)).map _
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)

lemma val_C_K (q : K) (hq : q ≠ 0) (P : Risch.GC.K.Place C) :
    Risch.GC.K.Place.val C P (ιA (Polynomial.C q)) = 1 := by
  cases P with
  | inl v => exact val_C_finK q hq v
  | inr w =>
    rw [← Risch.G5.K.vInf_applyK, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact Risch.G5.K.vInf_constK C w q hq

end

section Complete
variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}
  {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- **M2-S11K, completeness** (milestone 1's `prinOf_spec` over `K`). -/
theorem prinOfK_complete (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx C) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true) (hp : precPK C s mD = true)
    (hpr : ∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s mD ∧
      Risch.GC.K.PrincipalRel C E 0 a) : (prinOfK C s mD).isSome := by
  classical
  obtain ⟨E, a, hE, ha⟩ := hpr
  obtain ⟨f, hf, hd2, hgcd, hdk, gw, hgw⟩ := hc.ex
  have hp' := hp
  simp only [precPK, Bool.and_eq_true] at hp'
  obtain ⟨hpF, hpI⟩ := hp'
  have hi0 : 0 < s.inf.places.length := by rw [inf_len_oneK hs hc]; exact Nat.one_pos
  obtain ⟨w, huniq, hPw⟩ := inf_setupK hs hc hi0
  obtain ⟨x, hx, hx0⟩ := prinOfK_kernel_ne hs hc mD hm hp E a hE ha
  have hfind := find_kernelF_isSomeK _ x hx hx0
  have hlenA := aexpOfK_length hm
  have hlenA' := aexpOfK_length (checkMults_negMK hm)
  have hδ : tp (piPow (s.fins.map (·.π)) (aexpOfK s mD)) ≠ 0 :=
    Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp (piPow (s.fins.map (·.π)) (aexpOfK s mD))) ≠ 0 :=
    fun h0 => hδ (Risch.GC.K.algebraMap_injective C (h0.trans (map_zero _).symm))
  unfold prinOfK
  dsimp only
  split
  · rename_i hnone
    have hnone' : ((kernelF _ _ (prinMatK C s mD (M1.unknowns C.n ((Risch.GC.K.superF C).getD 0).natDegree
        (piPow (s.fins.map (·.π)) (aexpOfK s mD)).natDegree (mD.inf.getD 0 0)))).find?
        fun v => decide (v ≠ 0)) = none := hnone
    exact absurd hnone' (Option.isSome_iff_ne_none.1 hfind)
  rename_i v hv
  have hv' : ((kernelF _ _ (prinMatK C s mD (M1.unknowns C.n ((Risch.GC.K.superF C).getD 0).natDegree
      (piPow (s.fins.map (·.π)) (aexpOfK s mD)).natDegree (mD.inf.getD 0 0)))).find?
      fun v => decide (v ≠ 0)) = some v := hv
  have hvmem := List.mem_of_find?_eq_some hv'
  have hv0' := List.find?_some hv'
  have hv0 : v ≠ 0 := of_decide_eq_true hv0'
  rw [kernelF_eq] at hvmem
  have hvker := (kernel_spec _ _ _).1 v hvmem
  obtain ⟨q, hq, hu1⟩ := prinOfK_gen hs hc mD hm hp E a hE ha v hvker hv0
  set us := M1.unknowns C.n ((Risch.GC.K.superF C).getD 0).natDegree
    (piPow (s.fins.map (·.π)) (aexpOfK s mD)).natDegree (mD.inf.getD 0 0) with hus
  have hu : Risch.GC.K.vecL (powBK C.n) C (combUK C.n us (extVK v)) =
      ιA (tp (piPow (s.fins.map (·.π)) (aexpOfK s mD))) * (ιA (Polynomial.C q) * a) := hu1
  have hqA : ιA (Polynomial.C q) ≠ 0 := by
    have hC0 : Polynomial.C q ≠ 0 := Polynomial.C_ne_zero.2 hq
    exact fun h0 => hC0 (Risch.GC.K.algebraMap_injective C (h0.trans (map_zero _).symm))
  have hb0 : ιA (Polynomial.C q) * a ≠ 0 := mul_ne_zero hqA ha.1
  have hvb : ∀ P : Risch.GC.K.Place C, Risch.GC.K.Place.val C P (ιA (Polynomial.C q) * a) =
      WithZero.exp (-Risch.GC.K.wdivFun C s mD P) := fun P => by
    rw [placeVal_mulK, val_C_K q hq, one_mul, val_a_eqK mD E a hE ha]
  -- the inverse
  have haInv : Risch.GC.K.PrincipalRel C (-E) 0 (ιA (Polynomial.C q) * a)⁻¹ := by
    refine ⟨inv_ne_zero hb0, fun P => ?_⟩
    rw [placeVal_invK, hvb, ← WithZero.exp_neg]
    congr 1
    simp [hE]
  have hE' : ⇑(-E) = Risch.GC.K.wdivFun C s (M1.negM mD) := by rw [wdivFun_negMK, ← hE]; rfl
  obtain ⟨u0', hu0', hdeg'⟩ := exists_clearedK hs hc (M1.negM mD) (checkMults_negMK hm) (-E) _ hE' haInv
  rw [M1.negM_inf] at hdeg'
  have hprod : Risch.GC.K.vecL (powBK C.n) C (combUK C.n us (extVK v)) * Risch.GC.K.vecL (powBK C.n) C u0' =
      ιA (tp (piPow (s.fins.map (·.π)) (aexpOfK s mD) *
        piPow (s.fins.map (·.π)) (aexpOfK s (M1.negM mD)))) := by
    rw [hu, hu0', CPolynomial.toPoly_mul, map_mul]
    have ha0 := ha.1
    field_simp
  obtain ⟨u', hinv, hu'len, hprodc⟩ := invOfK_some hc.hmax _ _ _ (mD.inf.getD 0 0) u0' hdeg' hprod
  split
  · rename_i hnone
    have hnone' : invOfK C (combUK C.n us (extVK v)) (piPow (s.fins.map (·.π)) (aexpOfK s mD))
        (piPow (s.fins.map (·.π)) (aexpOfK s (M1.negM mD))) (mD.inf.getD 0 0) = none := hnone
    rw [hinv] at hnone'
    exact absurd hnone' (by simp)
  rename_i u'' hu''
  have hu3 : invOfK C (combUK C.n us (extVK v)) (piPow (s.fins.map (·.π)) (aexpOfK s mD))
      (piPow (s.fins.map (·.π)) (aexpOfK s (M1.negM mD))) (mD.inf.getD 0 0) = some u'' := hu''
  rw [hinv, Option.some_inj] at hu3
  subst hu3
  have hc' : Risch.GC.K.checkPrinRest C (powBK C.n) (mcPowK C) s mD (zeroOnK s)
      ⟨combUK C.n us (extVK v), aexpOfK s mD, u', aexpOfK s (M1.negM mD)⟩ = true := by
    unfold Risch.GC.K.checkPrinRest
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hm, checkMults_zeroOnK s⟩, length_combUK _ _ _⟩, hu'len⟩, by simp [hlenA]⟩,
      by simp [hlenA']⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨fun i hi => hprodc i hi, by simp [prodCoords]⟩, ?_⟩
      have := Risch.G5.K.two_le_n_of_superFK hf
      simp [lscale, mcPowK_one hf]; omega
    · intro fde hfde wde hwde
      obtain ⟨k, hk1, hk2, hk3, rfl⟩ := Risch.GC.K.mem_zip_zip hfde
      obtain ⟨i, hi1, hi2, hi3, rfl⟩ := Risch.GC.K.mem_zip_zip hwde
      simp only at hi1 hi2 hi3 ⊢
      have hz0 : (zeroOnK s).fin[k][i] = 0 := by simp [zeroOnK]
      rw [hz0, sub_zero]
      have hmk : (s.fins[k], mD.fin[k]) ∈ s.fins.zip mD.fin :=
        List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
      have hpk := (List.all_eq_true.1 hpF) _ hmk
      have hmi : (s.fins[k].places[i], mD.fin[k][i]) ∈ s.fins[k].places.zip mD.fin[k] :=
        List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
      have hpi := (List.all_eq_true.1 hpk) _ hmi
      simp only [decide_eq_true_eq] at hpi
      have hA := aexpOfK_getD hm k hk1
      rw [List.getD_eq_getElem _ _ hk2] at hA
      rw [ordFin_exactK hs hc.hmax k hk1 i hi1 (aexpOfK s mD) hlenA _ (mD.fin[k][i]) _ hu (fun v' hv' => by
        rw [hvb, Risch.GC.K.wdivFun_inl_of C hs hm k hk1 i hi1 v' hv', List.getD_eq_getElem _ _ hk2,
          List.getD_eq_getElem _ _ hi2]) (by rw [hA]; exact hpi.1) (by rw [hA]; exact hpi.2)]
    · intro y hy
      obtain ⟨i, hi1, hi2, hi3, rfl⟩ := Risch.GC.K.mem_zip_zip hy
      simp only at hi1 hi2 hi3 ⊢
      have hi : i = 0 := by have := inf_len_oneK hs hc; omega
      subst hi
      have hz0 : (zeroOnK s).inf[0] = 0 := by simp [zeroOnK]
      rw [hz0, sub_zero]
      have hprec := (List.all_eq_true.1 hpI) _ (List.getElem_mem hi0)
      simp only [decide_eq_true_eq] at hprec
      have hune := vecL_ne_zero_iffK _ (by rw [hu]; exact mul_ne_zero hδA hb0)
      rw [ordInf_exactK hs hc.hmax f hf hgcd hd2 hdk gw hgw 0 hi0 hprec _ hδ _ hune _ (fun w' hw' => by
        rw [hu, mul_div_cancel_left₀ _ hδA, hvb, Risch.GC.K.wdivFun_inr_of C hs hm 0 hi0 w' hw',
          List.getD_eq_getElem _ _ hi2])]
  split
  · rfl
  · rename_i hneg
    exact absurd hc' hneg
end Complete

open M1 in
/-- **M2-S11K (new; H-2, `prinOf_spec` over `K`).** `prinOfK` decides principality: its certificates
give `a` with divisor `D`, and a principal `D` gives one. Hypotheses: `prinOf_spec`'s over `K`, with
`hK`, `SuppFacts`; its `h : superM1 C` as "`C` the base change of a `superM1` curve" (review 2's M-1:
the single place at infinity, `inf_len_one`); the precision `hp` from M2-S11Ka at the rebuilt
support (review 2's H-2). -/
theorem prinOfK_spec {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hp : precPK C s m = true) :
    (∀ pc, prinOfK C s m = some pc → ∃ a : FF C, a ≠ 0 ∧
      ∀ Q, Risch.GC.K.Place.val C Q a = WithZero.exp (-(Risch.GC.K.wdivFun C s m Q))) ∧
    ((∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧
        Risch.GC.K.PrincipalRel C E 0 a) → (prinOfK C s m).isSome) := by
  subst hC
  have : Fact (Irreducible C₀.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  have hc := PowCtx.of_bc (K := K) C₀ hS
  exact ⟨fun pc h => prinOfK_sound _ B mc Bi mci s hs hc.hmax m pc h,
    prinOfK_complete hs hc m hm hp⟩

end Risch.AlgC.M2
