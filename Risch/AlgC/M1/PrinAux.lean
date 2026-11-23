import Risch.AlgC.M1.PrinInvOf

/-!
# ADR 0054 stage M1e: helpers for `prinOf_spec` (M1-S11 completeness)

The negated multiplicities (`−D`), the zero multiplicities, constants' valuations, the clearing
lemma for any principal divisor on a checked support (`exists_cleared`), and `prinOf` written
through named pieces (`prinOf_eq`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial IsDedekindDomain Matrix

local notation "tp" => CPolynomial.toPoly

lemma negM_eq (m : Mults) : negM m = scaleM (-1) m := by
  simp only [negM, scaleM, neg_one_mul]

lemma checkMults_negM {s : WSupp} {m : Mults} (h : checkMults s m = true) : checkMults s (negM m) = true := by
  rw [negM_eq]; exact checkMults_scaleM _ h

lemma checkMults_zeroOn (s : WSupp) : checkMults s (Mults.zeroOn s) = true := by
  simp only [checkMults, Mults.zeroOn, Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true,
    true_and, and_true]
  intro fm hfm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  simp [List.getElem_zip]

lemma negM_inf (m : Mults) : (negM m).inf.getD 0 0 = -m.inf.getD 0 0 := by
  cases h : m.inf <;> simp [negM, h]

lemma mcPow_one (C : Curve) (hS : superM1 C = true) : (mcPow C).one = [1] := by
  obtain ⟨T, hT, -⟩ := infData_facts hS
  simp [mcPow, hT, mcDiag]

/-- `prinOf`'s support of unknowns. -/
def usOf (C : Curve) (s : WSupp) (mD : Mults) : List (ℕ × ℕ) :=
  unknowns C.n ((superF C).getD 0).natDegree (piPow (s.fins.map (·.π)) (aexpOf s mD)).natDegree (mD.inf.getD 0 0)

section
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma val_C_fin (q : ℚ) (hq : q ≠ 0) (v : HeightOneSpectrum (OC C)) :
    v.valuation (FF C) (ιA (Polynomial.C q)) = 1 := by
  rw [show ιA (Polynomial.C q) = algebraMap (OC C) (FF C) (algebraMap (Polynomial ℚ) (OC C) (Polynomial.C q))
    from rfl, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  have hu : IsUnit (algebraMap (Polynomial ℚ) (OC C) (Polynomial.C q)) :=
    (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hq)).map _
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)

lemma wdivFun_negM (s : WSupp) (m : Mults) : wdivFun C s (negM m) = -wdivFun C s m := by
  funext P
  rw [negM_eq, wdivFun_scaleM, Pi.neg_apply, neg_one_mul]

/-- **Clearing a principal divisor:** `δ_D·a` has coordinates within the degree bounds. -/
theorem exists_cleared (hS : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults)
    (hm : checkMults s mD = true) (E : Divisor C) (a : FF C) (hE : ⇑E = wdivFun C s mD)
    (ha : PrincipalRel C E 0 a) :
    ∃ u0 : List PQ, vecL (powB C.n) C u0 = ιA (tp (piPow (s.fins.map (·.π)) (aexpOf s mD))) * a ∧
      ∀ k < C.n, tp (lget u0 k) ≠ 0 → ((tp (lget u0 k)).natDegree : ℤ) ≤
        degBnd C.n ((superF C).getD 0).natDegree (piPow (s.fins.map (·.π)) (aexpOf s mD)).natDegree
          (mD.inf.getD 0 0) k := by
  classical
  have hF := checkSuppP_facts hs
  set δ := piPow (s.fins.map (·.π)) (aexpOf s mD) with hδdef
  set dinf := mD.inf.getD 0 0 with hdinf
  have hlenA := aexpOf_length hm
  have hδ : tp δ ≠ 0 := toPoly_piPow_ne_zero hF.fin s.fins hF.fibs _
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  set z0 := ιA (tp δ) * a with hz0
  have hz00 : z0 ≠ 0 := mul_ne_zero hδA ha.1
  have hint : ∀ v : HeightOneSpectrum (OC C), v.valuation (FF C) z0 ≤ 1 := by
    intro v
    rw [hz0, Valuation.map_mul]
    rcases listed_or s v with ⟨k, hk, i, hi, hv⟩ | hun
    · have h1 := val_piPow_listed hS s hs k hk i hi (aexpOf s mD) hlenA v hv
      have h2 := val_a_eq s mD E a hE ha (.inl v)
      rw [wdivFun_inl_of C hF hm k hk i hi v hv] at h2
      have h3 := tW_eq s hs mD hm k hk i hi
      simp only [Place.val] at h1 h2
      rw [h1, h2, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    · have h2 := val_a_eq s mD E a hE ha (.inl v)
      rw [wdivFun_inl_zero C v hun] at h2
      simp only [Place.val, neg_zero, WithZero.exp_zero] at h2
      rw [h2, mul_one]
      exact val_poly_le_one v _
  have hzint : z0 ∈ integralClosure (Polynomial ℚ) (FF C) := by
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) z0 hint
    rw [← hy]; exact y.2
  obtain ⟨u0, -, hu0⟩ := exists_coords_powB C hS z0 hzint
  have hu0ne := vecL_ne_zero_iff u0 (by rw [hu0]; exact hz00)
  have hi0 : 0 < s.inf.places.length := by rw [inf_len_one C hS s hs]; exact Nat.one_pos
  have pci : PlaceCheck C.atInf (biInf C) pX (s.inf.places[0]) := by
    have := placeCheck_of ((checkFibre_spec hF.fibInf).1 _ (List.getElem_mem hi0)); rwa [hF.piInf] at this
  have : Fact (Irreducible (tp (s.inf.places[0]).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pci.μIrr⟩
  obtain ⟨w, ε, hε, -, hPw, hbr⟩ := inf_setup hS s hs hi0
  have hdeg := (degBnd_iff C hS s hs 0 hi0 δ hδ u0 hu0ne ε hε dinf).1 (by
    rw [hu0, hz0, mul_div_cancel_left₀ _ hδA, ← neg_neg dinf, ← hbr, val_a_eq s mD E a hE ha,
      wdivFun_inr_of C hF hm 0 hi0 w hPw])
  refine ⟨u0, hu0, fun k hk h0 => ?_⟩
  rw [← CPolynomial.natDegree_toPoly]
  exact hdeg k hk fun h => h0 (by rw [h, CPolynomial.toPoly_zero])

end

end Risch.AlgC.M1
