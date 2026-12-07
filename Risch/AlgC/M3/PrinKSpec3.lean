import Risch.AlgC.M3.PrinKGen3
import Risch.AlgC.M3.OrdInfExact3
import Risch.AlgC.M2.RB.PrinKSpec

/-!
# ADR 0060 stage S5a: `prinOfK3`'s completeness (milestone 2's `prinOfK_complete` on K1)

A principal `D` gives a nonzero kernel vector (`kernel_ne3`); any nonzero kernel vector is `δ·q·a` (`gen3`);
the inverse is found within `g·max m` (`invOfK_some`, `exists_cleared3` at `−D` with the lower bound `−max m`);
the readings are exact at the finite places (`ordFin_exactK`) and at every place at infinity (`ordInf_exact3`
under `precPK3`'s clause with `infReadK′`); so the self-check passes.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.Linear Risch.AlgC Risch.AlgC.M2 Polynomial IsDedekindDomain Matrix

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] {S : IrrCertSystem K W}
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
  {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "tp" => CPolynomial.toPoly
local notation "ιA" => algebraMap (Polynomial K) (FF C)

set_option maxHeartbeats 800000 in
/-- **`prinOfK3`'s completeness.** -/
theorem prinOfK_complete3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx3 C) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true) (hp : precPK3 C s mD = true)
    (hpr : ∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s mD ∧
      Risch.GC.K.PrincipalRel C E 0 a) : (prinOfK3 C s mD).isSome := by
  classical
  obtain ⟨E, a, hE, ha⟩ := hpr
  obtain ⟨f, hf, hd2, -, -⟩ := hc.ex
  have hn2 := Risch.G5.K.two_le_n_of_superFK hf
  have hp' := hp
  simp only [precPK3, Bool.and_eq_true] at hp'
  obtain ⟨hpF, hpI⟩ := hp'
  obtain ⟨x, hx, hx0⟩ := kernel_ne3 hs hc mD hm hp E a hE ha
  have hfind := find_kernelF_isSomeK _ x hx hx0
  have hlenA := aexpOfK_length hm
  have hlenA' := aexpOfK_length (checkMults_negMK hm)
  have hδ : tp (δ3 s mD) ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp (δ3 s mD)) ≠ 0 := fun h0 => hδ (Risch.GC.K.algebraMap_injective C (h0.trans (map_zero _).symm))
  unfold prinOfK3
  dsimp only
  split
  · rename_i hnone
    have hnone' : ((kernelF _ _ (mat3 C s mD)).find? fun v => decide (v ≠ 0)) = none := hnone
    exact absurd hnone' (Option.isSome_iff_ne_none.1 hfind)
  rename_i v hv
  have hv' : ((kernelF _ _ (mat3 C s mD)).find? fun v => decide (v ≠ 0)) = some v := hv
  have hvmem := List.mem_of_find?_eq_some hv'
  have hv0' := List.find?_some hv'
  have hv0 : v ≠ 0 := of_decide_eq_true hv0'
  rw [kernelF_eq] at hvmem
  have hvker := (kernel_spec _ _ _).1 v hvmem
  obtain ⟨q, hq, hu⟩ := gen3 hs hc mD hm hp E a hE ha v hvker hv0
  have hqA : ιA (Polynomial.C q) ≠ 0 := by
    have hC0 : Polynomial.C q ≠ 0 := Polynomial.C_ne_zero.2 hq
    exact fun h0 => hC0 (Risch.GC.K.algebraMap_injective C (h0.trans (map_zero _).symm))
  have hb0 : ιA (Polynomial.C q) * a ≠ 0 := mul_ne_zero hqA ha.1
  have hvb : ∀ P : Risch.GC.K.Place C, Risch.GC.K.Place.val C P (ιA (Polynomial.C q) * a) =
      WithZero.exp (-Risch.GC.K.wdivFun C s mD P) := fun P => by
    rw [placeVal_mulK, val_C_K q hq, one_mul, val_a_eqK mD E a hE ha]
  -- the inverse, within `g·max m`
  have haInv : Risch.GC.K.PrincipalRel C (-E) 0 (ιA (Polynomial.C q) * a)⁻¹ := by
    refine ⟨inv_ne_zero hb0, fun P => ?_⟩
    rw [placeVal_invK, hvb, ← WithZero.exp_neg]
    congr 1
    simp [hE]
  have hE' : ⇑(-E) = Risch.GC.K.wdivFun C s (M1.negM mD) := by rw [wdivFun_negMK, ← hE]; rfl
  obtain ⟨u0', hu0', hdeg', -⟩ := exists_cleared3 hs hc (M1.negM mD) (checkMults_negMK hm) (-E) _ hE' haInv
    (-maxInf mD.inf) (fun y hy => by
      simp only [M1.negM, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have := le_maxInf _ z hz; omega)
  have hprod : Risch.GC.K.vecL (powBK C.n) C (combUK C.n (us3 C s mD) (extVK v)) *
      Risch.GC.K.vecL (powBK C.n) C u0' = ιA (tp (δ3 s mD * piPow (s.fins.map (·.π)) (aexpOfK s (M1.negM mD)))) := by
    rw [hu, hu0', CPolynomial.toPoly_mul, map_mul]
    have ha0 := ha.1
    field_simp
  rw [mul_neg] at hdeg'
  obtain ⟨u', hinv, hu'len, hprodc⟩ := invOfK_some hc.hmax _ _ _
    (Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree * maxInf mD.inf) u0' hdeg' hprod
  split
  · rename_i hnone
    have hnone' : invOfK C (combUK C.n (us3 C s mD) (extVK v)) (δ3 s mD)
        (piPow (s.fins.map (·.π)) (aexpOfK s (M1.negM mD)))
        (Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree * maxInf mD.inf) = none := hnone
    rw [hinv] at hnone'
    exact absurd hnone' (by simp)
  rename_i u'' hu''
  have hu3 : invOfK C (combUK C.n (us3 C s mD) (extVK v)) (δ3 s mD)
      (piPow (s.fins.map (·.π)) (aexpOfK s (M1.negM mD)))
      (Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree * maxInf mD.inf) = some u'' := hu''
  rw [hinv, Option.some_inj] at hu3
  subst hu3
  have hc' : Risch.GC.K.checkPrinRest C (powBK C.n) (mcPowK C) s mD (zeroOnK s)
      ⟨combUK C.n (us3 C s mD) (extVK v), aexpOfK s mD, u', aexpOfK s (M1.negM mD)⟩ = true := by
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
      have hz0 : (zeroOnK s).inf[i] = 0 := by simp [zeroOnK]
      rw [hz0, sub_zero]
      have hmem : (s.inf.places[i], mD.inf[i]) ∈ s.inf.places.zip mD.inf :=
        List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
      have hprec := (List.all_eq_true.1 hpI) _ hmem
      simp only [decide_eq_true_eq] at hprec
      set Kr := infReadK' C.n ((Risch.GC.K.superF C).getD 0).natDegree C.infExp (δ3 s mD).natDegree
        (minInf mD.inf) with hKr
      have hKr0 : ((C.infExp * (C.n - 1) : ℕ) : ℤ) ≤ Kr := le_max_right _ _
      have hKrN : ((Kr.toNat : ℕ) : ℤ) = Kr := Int.toNat_of_nonneg (le_trans (by positivity) hKr0)
      have hKE : C.infExp * (C.n - 1) ≤ Kr.toNat := by
        have := hKr0; rw [← hKrN] at this; exact_mod_cast this
      refine ordInf_exact3 hs hc.hmax (by omega) i hi1 _ hδ _ Kr.toNat hKE (fun j hj hj0 => ?_)
        (mD.inf[i]) (fun w hw => ?_) (by rw [hKrN]; exact hprec)
      · have hj0' : tp (lget (combUK C.n (us3 C s mD) (extVK v)) j) ≠ 0 :=
          fun h => hj0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
        have hdj : ((lget (combUK C.n (us3 C s mD) (extVK v)) j).natDegree : ℤ) ≤
            M1.degBnd C.n ((Risch.GC.K.superF C).getD 0).natDegree (δ3 s mD).natDegree
              (Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree * minInf mD.inf) j := by
          have h := deg_combUK_le (n := C.n) (extVK v) j hj hj0'
          have e := CPolynomial.natDegree_toPoly (lget (combUK C.n (us3 C s mD) (extVK v)) j)
          first | (rw [← e]; exact h) | (rw [e]; exact h)
        have hb : 0 ≤ (((C.n * (δ3 s mD).natDegree : ℕ) : ℤ) -
            Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree * minInf mD.inf -
            ((Risch.GC.K.superF C).getD 0).natDegree * j) / C.n := by
          have : (0 : ℤ) ≤ M1.degBnd C.n ((Risch.GC.K.superF C).getD 0).natDegree (δ3 s mD).natDegree
              (Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree * minInf mD.inf) j := le_trans (by positivity) hdj
          rw [M1.degBnd] at this
          push_cast at this ⊢
          exact this
        have hge := infReadK_ge C.n ((Risch.GC.K.superF C).getD 0).natDegree C.infExp (δ3 s mD).natDegree
          (minInf mD.inf) j hj hb
        have hle : infReadK C.n ((Risch.GC.K.superF C).getD 0).natDegree C.infExp (δ3 s mD).natDegree
            (minInf mD.inf) ≤ Kr := le_max_left _ _
        rw [M1.degBnd] at hdj
        push_cast at hdj hge
        have : ((lget (combUK C.n (us3 C s mD) (extVK v)) j).natDegree : ℤ) + C.infExp * j ≤ Kr := by
          linarith
        omega
      · rw [hu, mul_div_cancel_left₀ _ hδA, hvb, Risch.GC.K.wdivFun_inr_of C hs hm i hi1 w hw,
          List.getD_eq_getElem _ _ hi2]
  split
  · rfl
  · rename_i hneg
    exact absurd hc' hneg

end Risch.AlgC.M3
