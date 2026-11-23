import Risch.AlgC.M1.RunM1Sound

/-!
# ADR 0054 stage M1g-a: `integrateM1` never refuses on `S1b`

* `ratRes_rem`: the remainder `g − a·u′/u` has rational residues (`res g` rational, `res(u′/u)` an
  order), so its rational part's certificate exists (`ratCert_isSome`).
* `integrateM1_ne_refused`: on `S1b` the run answers: `resRational` holds (M1-S13), `ratCert`
  answers, the residue branch has a prime (M1-S23ᵇ) and an order (M1-S10 at `ordFuel`, with `hint`
  by `polyInt_of_witBound` and `hsep` by `sepRed_of_sepBound`).
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly
open scoped Differential

/-- A realization of `remIn J e` is one of `J` (same curve). -/
def _root_.Risch.AlgC.AlgReal.ofRem {Ck L : Type} [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] {J : AlgInput} {e : BElt} (R : AlgReal (remIn J e) Ck L) :
    AlgReal J Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩

/-- The residue of a list sum. -/
lemma DPlace.res_list_sum {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    (p : DPlace Ck L) (l : List L) : p.res l.sum = (l.map p.res).sum := by
  induction l with
  | nil => simp only [List.sum_nil, List.map_nil]; rw [DPlace.res, map_zero, zero_mul]; rfl
  | cons z l ih => rw [List.sum_cons, DPlace.res_add, ih, List.map_cons, List.sum_cons]

/-- **The remainder has rational residues** (`g − a·u′/u − Σ c·v′/v`). -/
theorem ratRes_rem (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) (hrr : RationalResidues inp) (s : WSupp) (hs : checkSuppP (red inp).C s = true)
    (hfib : ∀ fw ∈ s.fins, fw = fibreOf F (red inp).C fw.π) (hinf : s.inf = fibreInfOf (red inp).C)
    (mD : Mults) (hmD : checkMults s mD = true) (N : ℕ) (pc : PCert)
    (hpc : prinOf (red inp).C (supportN F (red inp).C s (precN (red inp).C.n (Mults.smul (N : ℤ) mD)))
      (Mults.smul (N : ℤ) mD) = some pc) (a' : ℚ) (logs : List (ℚ × PQ)) (hl : ∀ cv ∈ logs, cv.2 ≠ 0) :
    RationalResidues (remIn (red inp) (remB2 (red inp)
      (supportN F (red inp).C s (precN (red inp).C.n (Mults.smul (N : ℤ) mD))) pc a' logs)) := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  have hrr' := (RationalResidues_red_iff hS).2 hrr
  set mN := Mults.smul (N : ℤ) mD with hmN
  set s' := supportN F (red inp).C s (precN (red inp).C.n mN) with hs'def
  obtain ⟨hs', hm', -⟩ := wdivFun_fibreOfN F (red inp).C hS' s hs hfib
    (precN (red inp).C.n mN) (by unfold precN; nlinarith) mN
  have hmN' : checkMults s' mN = true := by
    rw [hs'def, supportN, hm']; exact checkMults_smul _ hmD
  have hp' : precP (red inp).C s' mN = true := precP_supportN F (red inp).C hS' s hinf mN
  have hpcP := (prinOf_spec (red inp).C hS' s' hs' mN hmN' hp').1 pc hpc
  intro Ck L _ _ _ _ _ _ _ R p
  obtain ⟨hu0, -, hrem⟩ := gVal_rem2 hS' hd' (length_red inp) R.ofRem s' hs' mN _ pc hpcP a' logs hl
  have hR : R.gVal = (R.ofRem.toRem (remB2 (red inp) s' pc a' logs)).gVal := rfl
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  -- each log term's residue is rational
  have hterm : ∀ (c : ℚ) (z : L), z ≠ 0 →
      p.res (algebraMap ℚ L c * (z′ / z)) ∈ Set.range (algebraMap ℚ Ck) := fun c z hz => by
    rw [← hcomp, RingHom.comp_apply, DPlace.res_const_mul, p.res_logDeriv hz]
    exact ⟨c * ((p.φ z).order : ℚ), by rw [map_mul, map_intCast]⟩
  have hsum : p.res (logs.map fun cv => algebraMap ℚ L cv.1 * ((R.ofRem.vx cv.2)′ / R.ofRem.vx cv.2)).sum ∈
      Set.range (algebraMap ℚ Ck) := by
    rw [DPlace.res_list_sum, List.map_map]
    refine (algebraMap ℚ Ck).range.toAddSubmonoid.list_sum_mem ?_
    intro r hr
    obtain ⟨cv, hcv, rfl⟩ := List.mem_map.1 hr
    exact hterm cv.1 _ (vx_ne_zero hS' R.ofRem (hl cv hcv))
  obtain ⟨q₁, hq₁⟩ := hrr' Ck L R.ofRem p
  obtain ⟨q₂, hq₂⟩ := hterm a' _ hu0
  obtain ⟨q₃, hq₃⟩ := hsum
  have hld : ∀ z : L, Differential.logDeriv z = z′ / z := fun z => rfl
  rw [hR, hrem, hld, sub_eq_add_neg, sub_eq_add_neg, DPlace.res_add, DPlace.res_add]
  have hneg : ∀ z : L, p.res (-z) = -p.res z := fun z => by
    rw [show -z = algebraMap Ck L (-1) * z by simp, DPlace.res_const_mul]; ring
  rw [hneg, hneg, ← hq₁, ← hq₂, ← hq₃]
  exact ⟨q₁ - q₂ - q₃, by simp only [map_sub]; ring⟩

/-- The remainder is already reduced (its numerator has `n` coordinates). -/
lemma red_remIn (J : AlgInput) (e : BElt) : red (remIn J e) = remIn J e := by
  simp only [red, remIn, yreduce, List.length_map, List.length_range, Nat.sub_self, List.range_zero,
    List.foldl_nil]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  exact lget_map_range _ (List.mem_range.1 hk)

/-- `solveRest` refuses only without the rational part's certificate. -/
lemma solveRest_ne_refused {inp J : AlgInput} (extra : List (PQ × AElt)) (h : (ratCert J).isSome = true)
    (why : AlgRefuse) : solveRest inp J extra ≠ .refused why := by
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.1 h
  unfold solveRest
  rw [hrc]
  dsimp only
  split <;> simp

/-- The remainder's denominator is nonzero. -/
lemma remB_d_ne {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (s : WSupp)
    (hs : checkSuppP J.C s = true) (pc : PCert) (a : ℚ) : (remB J s pc a).d ≠ 0 := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  have h1 := ldElt_d_ne_of (C := J.C) (c := gcLog J.C s)
    (checkC01_basis (checkC01_mcPow J.C hS)) (checkDeriv_derivOf J.C hS) (checkSuppP_facts hs).fibs pc
  intro h0
  have h2 := congrArg CPolynomial.toPoly h0
  simp only [remB, bsub, gFull, CPolynomial.toPoly_mul, CPolynomial.toPoly_zero] at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hd (CPolynomial.toPoly_injective (by rw [h3, CPolynomial.toPoly_zero]))
  · exact h1 (CPolynomial.toPoly_injective (by rw [h3, CPolynomial.toPoly_zero]))

/-- **The residue branch's last step answers** (the remainder's rational part has a certificate). -/
theorem resStep_ne_refused (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) (hrr : RationalResidues inp) (s : WSupp) (hs : checkSuppP (red inp).C s = true)
    (hfib : ∀ fw ∈ s.fins, fw = fibreOf F (red inp).C fw.π) (hinf : s.inf = fibreInfOf (red inp).C)
    (mD : Mults) (hmD : checkMults s mD = true) (N : ℕ) (pc : PCert)
    (hpc : prinOf (red inp).C (supportN F (red inp).C s (precN (red inp).C.n (Mults.smul (N : ℤ) mD)))
      (Mults.smul (N : ℤ) mD) = some pc) (a' : ℚ) (logs : List (ℚ × PQ)) (hl : ∀ cv ∈ logs, cv.2 ≠ 0)
    (extra : List (PQ × AElt)) (why : AlgRefuse) :
    solveRest inp (remIn (red inp) (remB2 (red inp)
      (supportN F (red inp).C s (precN (red inp).C.n (Mults.smul (N : ℤ) mD))) pc a' logs)) extra ≠
      .refused why := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI : Fact (Irreducible (red inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  set mN := Mults.smul (N : ℤ) mD with hmN
  set s' := supportN F (red inp).C s (precN (red inp).C.n mN) with hs'def
  obtain ⟨hs', -, -⟩ := wdivFun_fibreOfN F (red inp).C hS' s hs hfib
    (precN (red inp).C.n mN) (by unfold precN; nlinarith) mN
  have hrr' := ratRes_rem F hS hd hrr s hs hfib hinf mD hmD N pc hpc a' logs hl
  have hmN' : checkMults s' mN = true := by
    obtain ⟨-, hm', -⟩ := wdivFun_fibreOfN F (red inp).C hS' s hs hfib
      (precN (red inp).C.n mN) (by unfold precN; nlinarith) mN
    rw [hs'def, supportN, hm']; exact checkMults_smul _ hmD
  have hpcP := (prinOf_spec (red inp).C hS' s' hs' mN hmN'
    (precP_supportN F (red inp).C hS' s hinf mN)).1 pc hpc
  have hJd : (remIn (red inp) (remB2 (red inp) s' pc a' logs)).den ≠ 0 := by
    obtain ⟨L0, _, _, _, _, ⟨R0⟩⟩ := exists_algReal hS'
    exact (gVal_rem2 hS' hd' (length_red inp) R0 s' hs' mN _ pc hpcP a' logs hl).2.1
  have hJS : superM1 (remIn (red inp) (remB2 (red inp) s' pc a' logs)).C = true := hS
  have hrat := (resRational_iff _ hJS hJd).2 hrr'
  have hsome := ratCert_isSome _ hJd hrat
  rw [red_remIn] at hsome
  exact solveRest_ne_refused extra hsome why

/-- **M1g-a. `integrateM1` never refuses on `S1b`.** -/
theorem integrateM1_ne_refused (inp : AlgInput) (hS1b : S1b inp) :
    ∀ why, integrateM1 inp ≠ .refused why := by
  intro why hcon
  obtain ⟨⟨hS, hd, hrr⟩, hbp⟩ := hS1b
  have hrat : resRational inp = true := (resRational_iff inp hS hd).2 hrr
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  unfold integrateM1 at hcon
  rw [dif_pos hS, if_neg hd, if_neg (by simp [hrat])] at hcon
  split_ifs at hcon with hmono
  · exact solveRest_ne_refused [] (ratCert_isSome inp hd hrat) why hcon
  · unfold resBranch at hcon
    split at hcon
    · rename_i T x₀ y₀ hT hA
      simp only at hcon
      have hs := checkSuppP_resDivOf Risch.AlgC.F2.factorSystemNF hS' hd'
      have hm := checkMults_resDivOf Risch.AlgC.F2.factorSystemNF (red inp)
      have hS1r : S1 (red inp) := ⟨hS', hd', (RationalResidues_red_iff hS).2 hrr⟩
      obtain ⟨-, -, -, hdeg, -⟩ := resDiv_spec Risch.AlgC.F2.factorSystemNF hS1r (length_red inp)
      have hex := primeOfB_exists hS' hT hA
        (max (witBound (resDivOf Risch.AlgC.F2.factorSystemNF (red inp)).2.1)
          (sepBound (resDivOf Risch.AlgC.F2.factorSystemNF (red inp)).2.1 T))
      obtain ⟨hB, hp5, -⟩ := primeRun_spec hS' hT hA _ hex
      haveI := Fact.mk (prime_of_goodRed5 hp5)
      split at hcon
      · rename_i hnone
        obtain ⟨N, hN⟩ := ordRed_complete _ (red inp).C T hT (gwOf T) hp5 _ hs _ hm hdeg
          (polyInt_of_witBound _ _ (lt_of_le_of_lt (le_max_left _ _) hB))
          (sepRed_of_sepBound (red inp).C hS' T hT (gwOf T) _ hs _ hp5
            (lt_of_le_of_lt (le_max_right _ _) hB)) _ le_rfl
        rw [hnone] at hN
        cases hN
      · rename_i N hN
        split at hcon
        · cases hcon
        · rename_i pc hpc
          obtain ⟨rc₀, hrc₀⟩ := Option.isSome_iff_exists.1 (ratCert_isSome inp hd hrat)
          split at hcon
          · rename_i hnone; rw [hrc₀] at hnone; cases hnone
          rename_i rc₀' hrc₀'
          rw [hrc₀] at hrc₀'; cases hrc₀'
          have hl : ∀ cv ∈ rc₀.logs, cv.2 ≠ 0 := by
            have hres : integrateRational (g0Fn (red inp) hd') = .integral rc₀ := by
              unfold ratCert at hrc₀; rw [dif_neg hd'] at hrc₀
              split at hrc₀
              · rename_i c' hc'; cases hrc₀; exact hc'
              · cases hrc₀
            have hsound := integrateRational_sound (g0Fn (red inp) hd')
            rw [hres] at hsound
            exact hsound.2
          exact resStep_ne_refused _ hS hd hrr _ hs (resDivOf_fib _ _) (resDivOf_inf _ _) _ hm N pc hpc
            _ _ hl _ why hcon
    · rename_i hno
      exfalso
      obtain ⟨T, hT, -⟩ := infData_facts hS'
      have hA : basePt (red inp).C = some ((basePt inp.C).get hbp) := (Option.some_get hbp).symm
      exact hno T _ _ hT hA

/-- `solveRest` refuses only `outOfScope`. -/
lemma solveRest_refused {inp J : AlgInput} {extra : List (PQ × AElt)} {why : AlgRefuse}
    (h : solveRest inp J extra = .refused why) : why = .outOfScope := by
  unfold solveRest at h
  split at h
  · cases h; rfl
  · split at h <;> cases h

/-- `resBranch` refuses only `outOfScope`. -/
lemma resBranch_refused {inp J : AlgInput} {hS : superM1 J.C = true} {why : AlgRefuse}
    (h : resBranch inp J hS = .refused why) : why = .outOfScope := by
  unfold resBranch at h
  split at h
  · simp only at h
    split at h
    · cases h; rfl
    · split at h
      · cases h
      · split at h
        · cases h; rfl
        · exact solveRest_refused h
  · cases h; rfl

/-- `integrateM1` refuses `outOfScope`, or `zeroDenominator` on a zero denominator. -/
lemma integrateM1_refused {inp : AlgInput} {why : AlgRefuse} (h : integrateM1 inp = .refused why) :
    why = .outOfScope ∨ (why = .zeroDenominator ∧ inp.den = 0) := by
  unfold integrateM1 at h
  split_ifs at h with hS hd hrat hmono
  · cases h; exact Or.inr ⟨rfl, hd⟩
  · cases h; exact Or.inl rfl
  · exact Or.inl (solveRest_refused h)
  · exact Or.inl (resBranch_refused h)
  · cases h; exact Or.inl rfl

/-- **M1g-a. The headline, given the soundness of `notElementary` answers** (M1g-b discharges the
hypothesis with M1-S9, M1-S25, M1-S12ᵇ, M1-S11 and the remainder's residue-freeness). -/
theorem completeOn_M1_of
    (hne : ∀ (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
      [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L),
      integrateM1 inp = .notElementary → ¬ HasElementaryIntegralAnyConstants L R.gVal) :
    CompleteOn S1b integrateM1 where
  sound inp Ck L _ _ _ _ _ _ _ R := by
    rcases h : integrateM1 inp with a | _ | why
    · exact integrateM1_integral inp a h R
    · exact hne inp Ck L R h
    · trivial
  total inp _ hS why := integrateM1_ne_refused inp hS why
  refused_of_invalid inp hv := by
    by_cases hS : superM1 inp.C = true
    · have hd : inp.den = 0 := by
        by_contra hd; exact hv (valid_of_superM1 inp hS hd)
      refine ⟨.zeroDenominator, ?_⟩
      unfold integrateM1; rw [dif_pos hS, if_pos hd]
    · refine ⟨.outOfScope, ?_⟩
      unfold integrateM1; rw [dif_neg hS]
  refused_meaning inp why h := by
    rcases integrateM1_refused h with rfl | ⟨rfl, hd⟩
    · exact fun hS1b => integrateM1_ne_refused inp hS1b _ h
    · exact hd

end Risch.AlgC.M1
