import Risch.AlgC.M3.PrinKMat3

/-!
# ADR 0060 stage S5a: `prinOfK3`'s kernel gives generators (milestone 2's `PrinKGen` on K1)

A principal `D` gives a nonzero kernel vector (`kernel_ne3`: `δ·a` within the unknowns' bounds, `exists_cleared3`),
and any nonzero kernel vector is `δ·q·a`, `q ∈ K*` (`gen3`: the quotient has no poles, at the listed finite places
by `condAllK`, at every place at infinity by `ker3_iff`, so it is a constant, `eq_const3`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial Matrix IsDedekindDomain

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] {S : IrrCertSystem K W}
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
  {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "tp" => CPolynomial.toPoly
local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- `prinOfK3`'s matrix. -/
abbrev mat3 (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) :
    Matrix (Fin (col3 C s mD (0, 0)).length) (Fin (us3 C s mD).length) K :=
  fun r c => (((us3 C s mD).map (col3 C s mD)).getD c []).getD r 0

/-- The value of `δ·b` at a listed place at infinity, `b` with divisor `D`. -/
lemma val_inf_δa (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    (mD : Mults) (hm : Risch.GC.K.checkMults s mD = true) (b : FF C)
    (hb : ∀ P, Risch.GC.K.Place.val C P b = WithZero.exp (-Risch.GC.K.wdivFun C s mD P))
    (i : ℕ) (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C)
    (hw : Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal) :
    Risch.GC.K.Place.val C (.inr w) (ιA (tp (δ3 s mD)) * b) =
      WithZero.exp (((C.n / Nat.gcd C.n f.natDegree * (δ3 s mD).natDegree : ℕ) : ℤ) - mD.inf.getD i 0) := by
  have hδ : tp (δ3 s mD) ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  rw [placeVal_mulK, val_poly_inf3 hs hf w _ hδ, hb, Risch.GC.K.wdivFun_inr_of C hs hm i hi w hw,
    ← WithZero.exp_add]
  simp only [CPolynomial.natDegree_toPoly]
  push_cast; ring_nf

/-- **A principal divisor gives a nonzero kernel vector.** -/
theorem kernel_ne3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx3 C) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true) (hp : precPK3 C s mD = true) (E : Risch.GC.K.Divisor C) (a : FF C)
    (hE : ⇑E = Risch.GC.K.wdivFun C s mD) (ha : Risch.GC.K.PrincipalRel C E 0 a) :
    ∃ x : Fin (us3 C s mD).length → K, mat3 C s mD *ᵥ x = 0 ∧ x ≠ 0 := by
  classical
  obtain ⟨f, hf, hd2, -, -⟩ := hc.ex
  have hlenA := aexpOfK_length hm
  have hδ : tp (δ3 s mD) ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp (δ3 s mD)) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  obtain ⟨u0, hu0, hdeg', hM⟩ := exists_cleared3 hs hc mD hm E a hE ha (minInf mD.inf) (minInf_le _)
  simp only [← δ3_eq] at hu0 hdeg' hM
  set z0 := ιA (tp (δ3 s mD)) * a with hz0
  have hz00 : z0 ≠ 0 := mul_ne_zero hδA ha.1
  set x0 : ℕ → K := fun c => (tp (lget u0 ((us3 C s mD).getD c (0, 0)).1)).coeff ((us3 C s mD).getD c (0, 0)).2
    with hx0
  have hrep := combUK_coeffs (n := C.n) (m := ((Risch.GC.K.superF C).getD 0).natDegree)
    (dδ := (δ3 s mD).natDegree) (dinf := Nat.gcd C.n ((Risch.GC.K.superF C).getD 0).natDegree * minInf mD.inf) u0 hdeg'
  have hvec : Risch.GC.K.vecL (powBK C.n) C (combUK C.n (us3 C s mD) x0) = z0 := by
    rw [← hu0, Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB]
    exact Finset.sum_congr rfl fun k hk => by rw [hx0, us3, hrep k (Finset.mem_range.1 hk)]
  have hext : combUK C.n (us3 C s mD) (extVK fun c : Fin (us3 C s mD).length => x0 c) = combUK C.n (us3 C s mD) x0 :=
    combUK_congr C.n _ _ x0 fun c hc => by simp [extVK, hc]
  refine ⟨fun c : Fin (us3 C s mD).length => x0 c, ?_, ?_⟩
  · rw [hf, Option.getD_some] at hM
    refine (ker3_iff hs hc hf mD hm hp hM _ (by rw [hext, hvec]; exact hz00)).2 ⟨fun r => ?_, ?_⟩
    · rw [hext]
      have hpF : precPKFin s mD = true := by simp only [precPK3, Bool.and_eq_true] at hp; exact hp.1
      refine (condAllK_zero_iff hs hc.hmax mD hm hpF _).2 (fun k hk i hi v hv => ?_) r
      rw [hvec, hz0]
      have h1 := val_piPow_listedK hs k hk i hi (aexpOfK s mD) hlenA v hv
      have h2 := val_a_eqK mD E a hE ha (.inl v)
      rw [Risch.GC.K.wdivFun_inl_of C hs hm k hk i hi v hv] at h2
      have h3 := tWK_eq hs mD hm k hk i hi
      simp only [Risch.GC.K.Place.val] at h1 h2 ⊢
      rw [δ3_eq, Valuation.map_mul, h1, h2, ← WithZero.exp_add, WithZero.exp_le_exp]
      omega
    · intro i hi w hw
      rw [hext, hvec, hz0, val_inf_δa hs hf mD hm a (val_a_eqK mD E a hE ha) i hi w hw]
  · intro h0
    apply hz00
    rw [← hvec, Risch.GC.K.vecL_powB]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hzero : tp (lget (combUK C.n (us3 C s mD) x0) k) = 0 := by
      ext j
      rw [coeff_combUK C.n _ x0 k j (Finset.mem_range.1 hk), coeff_zero]
      refine Finset.sum_eq_zero fun c hc => ?_
      have := congrFun h0 ⟨c, Finset.mem_range.1 hc⟩
      simp only [Pi.zero_apply] at this
      simp [this]
    rw [hzero, map_zero, zero_mul]

lemma val_vecL_le_oneK' (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowK C)) (u : List (Poly K))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) : v.valuation (FF C) (Risch.GC.K.vecL (powBK C.n) C u) ≤ 1 := by
  rw [show Risch.GC.K.vecL (powBK C.n) C u = algebraMap (Risch.GC.K.OC C) (FF C) (Risch.GC.K.zOC hmax u) from rfl,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one _

/-- **A nonzero kernel vector is a generator** (times a nonzero constant). -/
theorem gen3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hc : PowCtx3 C) (mD : Mults)
    (hm : Risch.GC.K.checkMults s mD = true) (hp : precPK3 C s mD = true) (E : Risch.GC.K.Divisor C) (a : FF C)
    (hE : ⇑E = Risch.GC.K.wdivFun C s mD) (ha : Risch.GC.K.PrincipalRel C E 0 a)
    (v : Fin (us3 C s mD).length → K) (hv : mat3 C s mD *ᵥ v = 0) (hv0 : v ≠ 0) :
    ∃ q : K, q ≠ 0 ∧ Risch.GC.K.vecL (powBK C.n) C (combUK C.n (us3 C s mD) (extVK v)) =
      ιA (tp (δ3 s mD)) * (ιA (Polynomial.C q) * a) := by
  classical
  obtain ⟨f, hf, hd2, -, -⟩ := hc.ex
  set u := combUK C.n (us3 C s mD) (extVK v) with hudef
  have hlenA := aexpOfK_length hm
  have hδ : tp (δ3 s mD) ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp (δ3 s mD)) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  have hune : Risch.GC.K.vecL (powBK C.n) C u ≠ 0 := by
    obtain ⟨c, hc'⟩ := Function.ne_iff.1 hv0
    have hx := coeff_combUK_getElem (n := C.n) (extVK v) c.1 c.2
    have hi := ((M1.mem_unknowns _ _ _ _ _).1 (List.getElem_mem c.2)).1
    simp only [extVK, c.2, dite_true, Fin.eta] at hx
    intro h0
    have := Risch.GC.K.lget_eq_of_vecL_eq hc.hmax (h0.trans vecL_nilK.symm) _ hi
    change (tp (lget (combUK C.n (us3 C s mD) (extVK v)) ((us3 C s mD)[c.1]'c.2).1)).coeff
      ((us3 C s mD)[c.1]'c.2).2 = v c at hx
    rw [← hudef] at hx
    rw [this, show lget ([] : List (Poly K)) _ = 0 from rfl, CPolynomial.toPoly_zero, coeff_zero] at hx
    exact hc' hx.symm
  obtain ⟨-, -, -, hM⟩ := exists_cleared3 hs hc mD hm E a hE ha (minInf mD.inf) (minInf_le _)
  rw [hf, Option.getD_some] at hM
  obtain ⟨hfin0, hinf0⟩ := (ker3_iff hs hc hf mD hm hp hM v hune).1 hv
  have hpF : precPKFin s mD = true := by simp only [precPK3, Bool.and_eq_true] at hp; exact hp.1
  have hvals := (condAllK_zero_iff hs hc.hmax mD hm hpF u).1 hfin0
  set y := Risch.GC.K.vecL (powBK C.n) C u / ιA (tp (δ3 s mD)) * a⁻¹ with hy
  have hyu : Risch.GC.K.vecL (powBK C.n) C u = y * ιA (tp (δ3 s mD)) * a := by
    rw [hy]; field_simp [ha.1, hδA]
  have hfin : ∀ v' : HeightOneSpectrum (Risch.GC.K.OC C), v'.valuation (FF C) y ≤ 1 := by
    intro v'
    by_cases hn : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
        Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v'.asIdeal
    · obtain ⟨k, hk, i, hi, hv'⟩ := hn
      have h1 := val_piPow_listedK hs k hk i hi (aexpOfK s mD) hlenA v' hv'
      have h2 := val_a_eqK mD E a hE ha (.inl v')
      rw [Risch.GC.K.wdivFun_inl_of C hs hm k hk i hi v' hv'] at h2
      have h3 := tWK_eq hs mD hm k hk i hi
      have h4 := hvals k hk i hi v' hv'
      simp only [Risch.GC.K.Place.val] at h1 h2 h4
      rw [hyu, Valuation.map_mul, Valuation.map_mul, δ3_eq, h1, h2, mul_assoc, ← WithZero.exp_add] at h4
      refine M1.le_one_of_mul_exp (h4.trans (le_of_eq ?_))
      congr 1; omega
    · have hun : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ Risch.GC.K.PlaceIs C w v'.asIdeal := by
        intro fw hfw w hw hP
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact hn ⟨k, hk, i, hi, hP⟩
      have h2 := val_a_eqK mD E a hE ha (.inl v')
      rw [Risch.GC.K.wdivFun_inl_zero C v' hun] at h2
      simp only [Risch.GC.K.Place.val, neg_zero, WithZero.exp_zero] at h2
      have h1 := Risch.GC.K.val_piPow_unlisted hs.fin s.fins hs.fibs (aexpOfK s mD) v' hun
      simp only [Risch.GC.K.Place.val] at h1
      have := val_vecL_le_oneK' hc.hmax u v'
      rwa [hyu, Valuation.map_mul, Valuation.map_mul, δ3_eq, h1, h2, mul_one, mul_one] at this
  have hinf : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w) y ≤ 1 := by
    intro w
    obtain ⟨i, hi, hw⟩ := Risch.GC.K.inf_listed_of C hs w
    have h1 := hinf0 i hi w hw
    rw [hyu, mul_assoc, placeVal_mulK, val_inf_δa hs hf mD hm a (val_a_eqK mD E a hE ha) i hi w hw] at h1
    exact M1.le_one_of_mul_exp h1
  have hyint : y ∈ integralClosure (Polynomial K) (FF C) := by
    obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) y hfin
    rw [← hz]; exact z.2
  obtain ⟨u', -, hu'⟩ := Risch.GC.K.exists_coords_of hc.hmax hc.hspan y hyint
  have hq := eq_const3 hf (by omega) u' (fun w => by rw [hu']; exact hinf w)
  rw [hu'] at hq
  refine ⟨(tp (lget u' 0)).coeff 0, ?_, ?_⟩
  · intro h0
    apply hune
    rw [hyu, hq, h0, Polynomial.C_0, map_zero, zero_mul, zero_mul]
  · rw [hyu, hq]; ring

end Risch.AlgC.M3
