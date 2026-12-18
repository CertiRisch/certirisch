import Risch.GC.C6c.RunA

/-!
# ADR 0065 C6c-2: S11 `integrateMC0_refused`

Statement verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d12/frozen-v2/Draft.lean`).
* The branches refuse only with `outOfScope`: `residueFreeC` never refuses; `ratBranchC0` only when `resDivC` is
  `none`; `rbBranchC0` only when `psiOf` is `none` or some factor answers `noOrder`.
* On an `SC` input with an accepted curve none of these happens: `resDivC_spec_hermC`; `resFactorsC_spec` (the factors
  are distinct, monic, irreducible) with `psiOf_spec`; `zcertOf_complete` and `resDivCK_isSome` (the first half of
  `resDivCK_spec`'s proof, which needs no base-change hypothesis) for `rbAtC0`.
* Not accepted: `absIrrDecide_complete` (`SC` gives `AbsIrr`); genus `≠ 0`: `genusMC` is the accepted genus.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C2 Risch.GC.C4
  Risch.GC.C6a
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC6cR (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-! ## The branches refuse only with `outOfScope` -/

lemma residueFreeC_ne_refused (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (δ : List ℤ) (why : AlgRefuse) :
    residueFreeC inp B mc δ ≠ .refused why := by
  unfold residueFreeC
  dsimp only
  rcases C4b.sysC inp.C.n (C3.derivC inp.C B) (C3.hermC inp.C B (gC inp B mc)).r δ with ⟨w, us⟩
  cases w <;> simp

lemma ratBranchC0_refused (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ)
    (why : AlgRefuse) (h : ratBranchC0 inp B mc Bi δ = .refused why) :
    why = .outOfScope ∧ C4.resDivC inp.C B mc (remC inp B mc) = none := by
  unfold ratBranchC0 at h
  rcases hr : C4.resDivC inp.C B mc (remC inp B mc) with _ | ⟨m, s, Δ⟩
  · rw [hr] at h
    exact ⟨(AlgResult2.refused.inj h).symm, rfl⟩
  · rw [hr] at h
    dsimp only at h
    split_ifs at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · rename_i w hw
        exact absurd hw (residueFreeC_ne_refused _ _ _ _ _)

lemma rbBranchC0_refused (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ)
    (why : AlgRefuse) (h : rbBranchC0 inp B mc Bi δ = .refused why) :
    why = .outOfScope ∧ (psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) = none ∨
      ∃ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length, rbAtC0 inp B mc Bi δ i = .noOrder) := by
  unfold rbBranchC0 at h
  dsimp only at h
  rcases hp : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) with _ | cs
  · rw [hp] at h
    exact ⟨(AlgResult2.refused.inj h).symm, Or.inl rfl⟩
  · rw [hp] at h
    dsimp only at h
    by_cases hno : ((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map
        (rbAtC0 inp B mc Bi δ)).any RBOut.isNoOrder
    · rw [ite_eq_left hno] at h
      refine ⟨(AlgResult2.refused.inj h).symm, Or.inr ?_⟩
      obtain ⟨o, ho, hoN⟩ := List.any_eq_true.1 hno
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
      refine ⟨i, List.mem_range.1 hi, ?_⟩
      revert hoN
      cases rbAtC0 inp B mc Bi δ i <;> simp [RBOut.isNoOrder]
    · rw [ite_eq_right hno] at h
      split_ifs at h
      split at h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · rename_i w hw
        exact absurd hw (residueFreeC_ne_refused _ _ _ _ _)

/-! ## On `SC`, neither happens -/

/-- `resFactorsC`: distinct, monic, irreducible (P8's `resFactorsP_spec`). -/
theorem resFactorsC_spec (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) :
    (C6a.resFactorsC C B mc R).Nodup ∧ ∀ Ri ∈ C6a.resFactorsC C B mc R, (CPolynomial.toPoly Ri).Monic ∧
      Irreducible (CPolynomial.toPoly Ri) := by
  unfold C6a.resFactorsC
  rcases C6a.resPolyC C B mc R with _ | g
  · simp
  dsimp only
  by_cases h0 : g = 0
  · simp [h0, factorQ]
  have heq : (factorQ g).map (fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1) = (factorQ g).map (·.1) := by
    refine List.map_congr_left fun fe hfe => ?_
    rw [((factorQ_spec _ h0).2.2 fe hfe).1, inv_one]
    exact CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
  rw [heq]
  obtain ⟨-, hnd, hfac⟩ := factorQ_spec g h0
  refine ⟨hnd, fun Ri hRi => ?_⟩
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hRi
  obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
  exact ⟨by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc], hirr⟩

/-- `resDivCK` answers on every factor (the first half of `resDivCK_spec`'s proof; no base-change hypothesis). -/
theorem resDivCK_isSome (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d))) (hVm : (tp R.d).Monic) (i : ℕ)
    (hi : i < (C6a.resFactorsC C B mc R).length) [Fact (Irreducible (C6a.resFieldC C B mc R i).poly)] :
    (C6a.resDivCK C B mc R i).isSome := by
  classical
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  have : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi, mci, hfin, -⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  obtain ⟨pinf, hpinf⟩ : ∃ p, resInfC C B R = some p := by
    unfold C6a.resFactorsC at hi
    cases h : C6a.resPolyC C B mc R with
    | none => rw [h] at hi; simp at hi
    | some p =>
      unfold C6a.resPolyC at h
      obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.1 h
      exact ⟨q, hq⟩
  have hI : ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some (rdI C B R w) := by
    intro w hw
    rw [resInfC_eq B R hfin] at hpinf
    obtain ⟨zs, hzs, -⟩ := Option.map_eq_some_iff.1 hpinf
    obtain ⟨b, -, hb⟩ := (mapM_mem _ _ _ hzs).1 (ofK w) (List.mem_map_of_mem hw)
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 hb
    rw [rdI, hv]; rfl
  have hF : ∀ z ∈ (factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1), ∀ w ∈ z.places,
      readFinC C B R (ofK w) = some (rdF C B R w) := by
    intro z hz w hw
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hz
    obtain ⟨v, hv, -⟩ := fin_reading_root hB R hR hVm qe.1 (List.mem_map.2 ⟨qe, hqe, rfl⟩) w hw
    rw [rdF, hv]; rfl
  rw [resDivCK_eq C B mc R i hfin hF hI]
  rfl


/-- On an accepted curve with `SC`, no factor answers `noOrder`. -/
theorem rbAtC0_ne_noOrder (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax inp.C B mc = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0)
    (Bi : OrderBasis) (δ : List ℤ) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length) :
    rbAtC0 inp B mc Bi δ i ≠ .noOrder := by
  have hmem : (C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∈ C6a.resFactorsC inp.C B mc (remC inp B mc) := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  have hV := hermC_V hB (gC inp B mc) hd
  unfold rbAtC0
  dsimp only
  by_cases h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree
  · have hc : checkIrrZ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)
        (zcertOf ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)) = true :=
      zcertOf_complete _ (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon) hirr
    rw [dite_eq_left ⟨h2, hc⟩]
    have := factResFieldC inp.C B mc (remC inp B mc) i h2 hc
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
      (resDivCK_isSome inp.C B mc hB hn hl (remC inp B mc) hV.2 hV.1 i hi)
    unfold rbFactorC0
    dsimp only
    rw [hx]
    dsimp only
    split_ifs <;> simp
  · rw [dite_eq_right (fun h => h2 h.1), ite_eq_left (by omega)]
    simp

/-- `SC` gives the curve's shape. -/
lemma shape_of_SC {inp : AlgInput} (hS : SC inp) : 2 ≤ inp.C.n ∧ inp.C.low.length = inp.C.n := by
  have h := hS.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h

/-- **C6c-2-S11 `integrateMC0_refused`.** The partial run refuses only with `outOfScope`, and only off
`SC ∧ genus = 0` (`psiOf_spec`, `resDivC_spec`, `resDivCK_spec`, `zcertOf_complete`). -/
theorem integrateMC0_refused (inp : AlgInput) (why : AlgRefuse) (h : integrateMC0 inp = .refused why) :
    why.Meaning (fun inp => SC inp ∧ genusMC inp = 0) inp := by
  unfold integrateMC0 at h
  by_cases hv : inp.C.Valid = false
  · rw [ite_eq_left hv] at h
    cases AlgResult2.refused.inj h
    exact hv
  rw [ite_eq_right hv] at h
  by_cases hd : inp.den = 0
  · rw [ite_eq_left hd] at h
    cases AlgResult2.refused.inj h
    exact hd
  rw [ite_eq_right hd] at h
  split at h
  · rename_i B mc Bi mci δ hacc
    -- the accepted data pass `checkAccept`, under `SC`
    have hchk : SC inp → AC.checkAccept inp.C B mc Bi mci δ = true := fun hS => by
      obtain ⟨hn, hl⟩ := shape_of_SC hS
      obtain ⟨B', mc', Bi', mci', δ', hacc', hck⟩ := R2.absIrrDecide_complete hn hl hS.2
      rw [hacc] at hacc'
      cases hacc'
      exact hck
    split_ifs at h with hg0 hz hr
    · exact absurd h (residueFreeC_ne_refused _ _ _ _ _)
    · obtain ⟨rfl, hnone⟩ := ratBranchC0_refused _ _ _ _ _ _ h
      rintro ⟨hS, -⟩
      have : Fact (Irreducible inp.C.toPolyK) := ⟨hS.1.2.1⟩
      obtain ⟨hn, hl⟩ := shape_of_SC hS
      have hB := checkMax_of_accept (hchk hS)
      obtain ⟨m, s, mD, -, -, hsome, -⟩ := resDivC_spec_hermC hB hn hl (gC inp B mc) hS.1.2.2 hr
      rw [remC, hsome] at hnone
      exact absurd hnone (by simp)
    · obtain ⟨rfl, hor⟩ := rbBranchC0_refused _ _ _ _ _ _ h
      rintro ⟨hS, -⟩
      have : Fact (Irreducible inp.C.toPolyK) := ⟨hS.1.2.1⟩
      obtain ⟨hn, hl⟩ := shape_of_SC hS
      have hB := checkMax_of_accept (hchk hS)
      rcases hor with hp | ⟨i, hi, hno⟩
      · obtain ⟨hnd, hspec⟩ := resFactorsC_spec inp.C B mc (remC inp B mc)
        obtain ⟨cs, hcs, -⟩ := psiOf_spec C4.F _ hnd hspec
        rw [hp] at hcs
        exact absurd hcs (by simp)
      · exact rbAtC0_ne_noOrder inp hB hn hl hS.1.2.2 Bi δ i hi hno
    · cases AlgResult2.refused.inj h
      rintro ⟨hS, hg⟩
      apply hg0
      unfold genusMC at hg
      rw [hacc] at hg
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hchk hS, by simpa using hg⟩
  · rename_i hna
    cases AlgResult2.refused.inj h
    rintro ⟨hS, -⟩
    obtain ⟨hn, hl⟩ := shape_of_SC hS
    obtain ⟨B', mc', Bi', mci', δ', hacc', -⟩ := R2.absIrrDecide_complete hn hl hS.2
    exact hna _ _ _ _ _ hacc'

end Risch.GC.C6c
