import Risch.AlgC.M1.PrinFwd

/-!
# ADR 0054 stage M1e: a nonzero kernel vector is a generator (M1-S11 completeness, part 2)

For `D = div a`, any nonzero `v` in the kernel of `prinOf`'s matrix gives `u = combU v` with
`vecL u = δ·q·a`, `q ∈ ℚ*` (`prinOf_gen`): `vecL u / (δ·a)` has no poles (the conditions at the
listed places, `δ`'s valuation `1` elsewhere, the degree bounds at infinity), so it is a constant
(`eq_const_of_noPoles`, L-2 (b)).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial IsDedekindDomain Matrix

local notation "tp" => CPolynomial.toPoly

lemma le_one_of_mul_exp {x : WithZero (Multiplicative ℤ)} {c : ℤ} (h : x * WithZero.exp c ≤ WithZero.exp c) :
    x ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [← WithZero.exp_add, WithZero.exp_le_exp] at h
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

section
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma val_vecL_le_one (hS : superM1 C = true) (u : List PQ) (v : HeightOneSpectrum (OC C)) :
    v.valuation (FF C) (vecL (powB C.n) C u) ≤ 1 := by
  rw [show vecL (powB C.n) C u = algebraMap (OC C) (FF C) (zOC (checkC01_basis (checkC01_mcPow C hS)) u)
    from rfl, HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one _

lemma vecL_nil : vecL (powB C.n) C [] = 0 := by
  rw [vecL_powB]
  exact Finset.sum_eq_zero fun k _ => by
    rw [show lget ([] : List PQ) k = 0 from rfl, CPolynomial.toPoly_zero, map_zero, zero_mul]

/-- The conditions of a kernel vector vanish. -/
lemma condAll_zero_of_ker (hS : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults)
    (hp : precPFin s mD = true) (us : List (ℕ × ℕ)) (v : Fin us.length → ℚ)
    (hv : prinMat C s mD us *ᵥ v = 0) (r : ℕ) :
    (condAll C s mD (combU C.n us (extV v))).getD r 0 = 0 := by
  obtain ⟨hL1, -⟩ := linL_condAll hS s hs mD hp us
  by_cases hr : r < (condAll C s mD ((List.range C.n).map fun _ => 0)).length
  · have := congrFun hv ⟨r, hr⟩
    rwa [mulVec_prinMat hS s hs mD hp] at this
  · rw [List.getD_eq_default]
    rw [hL1 _ ((List.range C.n).map fun _ => 0)]; omega

/-- **A nonzero kernel vector is a generator** (times a nonzero rational). -/
theorem prinOf_gen (hS : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults)
    (hm : checkMults s mD = true) (hp : precPFin s mD = true) (E : Divisor C) (a : FF C)
    (hE : ⇑E = wdivFun C s mD) (ha : PrincipalRel C E 0 a)
    (v : Fin (unknowns C.n ((superF C).getD 0).natDegree (piPow (s.fins.map (·.π)) (aexpOf s mD)).natDegree
        (mD.inf.getD 0 0)).length → ℚ)
    (hv : prinMat C s mD _ *ᵥ v = 0) (hv0 : v ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ vecL (powB C.n) C (combU C.n (unknowns C.n ((superF C).getD 0).natDegree
        (piPow (s.fins.map (·.π)) (aexpOf s mD)).natDegree (mD.inf.getD 0 0)) (extV v)) =
      ιA (tp (piPow (s.fins.map (·.π)) (aexpOf s mD))) * (ιA (Polynomial.C q) * a) := by
  classical
  have hF := checkSuppP_facts hs
  revert v
  set δ := piPow (s.fins.map (·.π)) (aexpOf s mD) with hδdef
  set dinf := mD.inf.getD 0 0 with hdinf
  set us := unknowns C.n ((superF C).getD 0).natDegree δ.natDegree dinf with hus
  intro v hv hv0
  set u := combU C.n us (extV v) with hudef
  have hlenA := aexpOf_length hm
  have hδ : tp δ ≠ 0 := toPoly_piPow_ne_zero hF.fin s.fins hF.fibs _
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  have hvals := (condAll_zero_iff hS s hs mD hm hp u).1 (condAll_zero_of_ker hS s hs mD hp us v hv)
  -- `vecL u ≠ 0`
  have hune : vecL (powB C.n) C u ≠ 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hv0
    have hx := coeff_combU_getElem (n := C.n) (extV v) c.1 c.2
    have hi := ((mem_unknowns _ _ _ _ _).1 (List.getElem_mem c.2)).1
    simp only [extV, c.2, dite_true, Fin.eta] at hx
    intro h0
    have := lget_eq_of_vecL_eq hF.fin (h0.trans vecL_nil.symm) _ hi
    rw [← hudef] at hx
    rw [this, show lget ([] : List PQ) _ = 0 from rfl, CPolynomial.toPoly_zero, coeff_zero] at hx
    exact hc hx.symm
  set y := vecL (powB C.n) C u / ιA (tp δ) * a⁻¹ with hy
  have hyu : vecL (powB C.n) C u = y * ιA (tp δ) * a := by
    rw [hy]; field_simp [ha.1, hδA]
  -- no finite poles
  have hfin : ∀ v' : HeightOneSpectrum (OC C), v'.valuation (FF C) y ≤ 1 := by
    intro v'
    rcases listed_or s v' with ⟨k, hk, i, hi, hv'⟩ | hun
    · have h1 := val_piPow_listed hS s hs k hk i hi (aexpOf s mD) hlenA v' hv'
      have h2 := val_a_eq s mD E a hE ha (.inl v')
      rw [wdivFun_inl_of C hF hm k hk i hi v' hv'] at h2
      have h3 := tW_eq s hs mD hm k hk i hi
      have h4 := hvals k hk i hi v' hv'
      simp only [Place.val] at h1 h2 h4
      rw [hyu, Valuation.map_mul, Valuation.map_mul, h1, h2, mul_assoc, ← WithZero.exp_add] at h4
      refine le_one_of_mul_exp (h4.trans (le_of_eq ?_))
      congr 1; omega
    · have h2 := val_a_eq s mD E a hE ha (.inl v')
      rw [wdivFun_inl_zero C v' hun] at h2
      simp only [Place.val, neg_zero, WithZero.exp_zero] at h2
      have h1 := val_piPow_unlisted hF.fin s.fins hF.fibs (aexpOf s mD) v' hun
      simp only [Place.val] at h1
      have := val_vecL_le_one hS u v'
      rwa [hyu, Valuation.map_mul, Valuation.map_mul, h1, h2, mul_one, mul_one] at this
  -- no poles at infinity
  have hi0 : 0 < s.inf.places.length := by rw [inf_len_one C hS s hs]; exact Nat.one_pos
  have pci : PlaceCheck C.atInf (biInf C) pX (s.inf.places[0]) := by
    have := placeCheck_of ((checkFibre_spec hF.fibInf).1 _ (List.getElem_mem hi0)); rwa [hF.piInf] at this
  have : Fact (Irreducible (tp (s.inf.places[0]).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pci.μIrr⟩
  obtain ⟨w, ε, hε, huniq, hPw, hbr⟩ := inf_setup hS s hs hi0
  have hinf : ∀ w' : InfPlace C, Place.val C (.inr w') y ≤ 1 := by
    intro w'
    rw [huniq w']
    have hu0ne := vecL_ne_zero_iff u hune
    have hdeg := (degBnd_iff C hS s hs 0 hi0 δ hδ u hu0ne ε hε dinf).2 (fun k hk hk0 => by
      rw [CPolynomial.natDegree_toPoly]
      exact deg_combU_le (extV v) k hk fun h => hk0 ((CPolynomial.toPoly_eq_zero_iff _).1 h))
    rw [← neg_neg dinf, ← hbr] at hdeg
    have h2 := val_a_eq s mD E a hE ha (.inr w)
    rw [wdivFun_inr_of C hF hm 0 hi0 w hPw] at h2
    rw [show vecL (powB C.n) C u / ιA (tp δ) = y * a by rw [hyu]; field_simp [hδA]] at hdeg
    simp only [Place.val, map_mul] at hdeg h2 ⊢
    rw [h2] at hdeg
    exact le_one_of_mul_exp hdeg
  obtain ⟨q, hq⟩ := eq_const_of_noPoles C hS y hfin hinf
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    apply hune
    rw [hyu, hq, Polynomial.C_0, map_zero, zero_mul, zero_mul]
  · rw [hyu, hq]; ring

end

end Risch.AlgC.M1
