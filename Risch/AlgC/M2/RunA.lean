import Risch.AlgC.M2.Run
import Risch.AlgC.M2.TorA
import Risch.AlgC.M1.RunNEMain

/-!
# ADR 0058 part A, S3: part A's headline (M2A-S1)

**`completeOn_A : CompleteOn S1 integrateA`**: milestone 1's original scope (rational residues, with or
without a rational base point). Where `basePt` finds a point, `integrateA = integrateM1` (M2A-S2) and
milestone 1's results apply; otherwise the residue branch is route (a)'s (`resBranchRA`), and milestone 1's
proofs carry over with route (a)'s prime (`primeRunA_spec`) and M1-S12ᵃ `torsion_iff_red_a` in place of
M1-S12ᵇ (`ra_integral`, `ra_notElem`, `ra_ne_refused`, `ra_integrateA_refused`).
-/

/-!
# ADR 0058 part A: M2A-S1 `completeOn_A : CompleteOn S1 integrateA`

Where `basePt` finds a point, `integrateA = integrateM1` (`integrateA_eq`) and milestone 1's
results apply. Otherwise the residue branch is route (a) (`resBranchRA`), whose tail is
`resBranch`'s verbatim; its proofs mirror milestone 1's, with `torsion_iff_red_a` (M1-S12ᵃ,
being built elsewhere) in place of `torsion_iff_red_b`.
-/

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1
open scoped Differential

namespace Risch.AlgC.M2


variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `basePt` of the reduced input is `basePt` of the input. -/
lemma ra_basePt_red (inp : AlgInput) : basePt (red inp).C = basePt inp.C := rfl

/-- Without a base point, `resBranchA` is route (a). -/
lemma ra_resBranchA_none {inp J : AlgInput} (hS : superM1 J.C = true) (hb : basePt J.C = none) :
    resBranchA inp J hS = resBranchRA inp J hS := by
  unfold resBranchA; rw [hb]

/-- **Route (a), case (b): `prinOf` finds no function, so no elementary integral** (as
`notElem_prinNone`, with M1-S12ᵃ in place of M1-S12ᵇ). -/
theorem ra_notElem_prinNone (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) (hrr : RationalResidues inp) {T : PQ} (hT : superF (red inp).C = some T)
    (x₀ : ℤ) (p : ℕ) [Fact p.Prime]
    (hp5 : goodRed5 p (red inp).C.n T (gwOf T) = true) (ha : pUnit p (T.eval (x₀ : ℚ)) = true)
    (hroot : ∃ y : ZMod p,
      y ^ (red inp).C.n * ((T.eval (x₀ : ℚ)).den : ZMod p) = ((T.eval (x₀ : ℚ)).num : ZMod p))
    (hL : ∀ d, 1 ≤ d → d ≤ supGenus (red inp).C.n T.natDegree →
      ∃ L, leftInvP p L (taylorM (red inp).C.n T x₀ 1 d) d = true)
    (hint : ∀ fw ∈ (resDivOf F (red inp)).2.1.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (hsep : SepRed p (resDivOf F (red inp)).2.1 T) (fuel N : ℕ)
    (hN : ordRed p (red inp).C (resDivOf F (red inp)).2.1 (resDivOf F (red inp)).2.2 fuel = some N)
    (hnone : prinOf (red inp).C (supportN F (red inp).C (resDivOf F (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F (red inp)).2.2)))
      (Mults.smul (N : ℤ) (resDivOf F (red inp)).2.2) = none)
    (R : AlgReal inp Ck L) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  have hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  set rd := resDivOf F (red inp) with hrd
  have hs := checkSuppP_resDivOf F hS' hd'
  have hm := checkMults_resDivOf F (red inp)
  have hS1r : S1 (red inp) := ⟨hS', hd', (RationalResidues_red_iff hS).2 hrr⟩
  obtain ⟨hm1, -, -, hdeg, hres⟩ := resDiv_spec F hS1r (length_red inp)
  rw [← hrd] at hm1 hdeg hres
  obtain ⟨D, hD⟩ := wdiv_exists_of (red inp).C (powB (red inp).C.n) (mcPow (red inp).C) (biInf (red inp).C)
    (mcInf (red inp).C) rd.2.1 rd.2.2 (checkSuppP_facts hs) hm
  obtain ⟨hN1, hred⟩ := ordRed_sound p _ T hT (gwOf T) hp5 rd.2.1 hs rd.2.2 hm hdeg hint hsep fuel N hN D hD
  set mN := Mults.smul (N : ℤ) rd.2.2 with hmN
  set s' := supportN F (red inp).C rd.2.1 (precN (red inp).C.n mN) with hs'def
  obtain ⟨hs', hm', hw'⟩ := wdivFun_fibreOfN F (red inp).C hS' rd.2.1 hs (resDivOf_fib _ _)
    (precN (red inp).C.n mN) (by unfold precN; nlinarith) mN
  have hmN' : checkMults s' mN = true := by
    rw [hs'def, supportN, hm']; exact checkMults_smul _ hm
  have hp' := precP_supportN F (red inp).C hS' rd.2.1 (resDivOf_inf _ _) mN
  have hgcd : Nat.gcd (red inp).C.n T.natDegree = 1 := by
    have hsc : inScope5 (red inp).C = true := by
      have h' := hS'
      simp only [superM1, Bool.and_eq_true] at h'
      exact h'.1
    simp only [inScope5, hT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
    exact hsc.1
  have hdegD : degK (liftDiv (p := p) (red inp).C T D) = 0 := by
    rw [degK_liftDiv_eq_redDiv (red inp).C hT (gwOf T) (gwOf_bezout hS' hT),
      redDiv_deg_of (red inp).C T hT (gwOf T) (gwOf_bezout hS' hT) hgcd (powB (red inp).C.n)
        (mcPow (red inp).C) (biInf (red inp).C) (mcInf (red inp).C) rd.2.1 rd.2.2
        (checkSuppP_facts hs) hm D (fun v => congrFun hD v)]
    simpa [degW] using hdeg
  intro hel
  have hel' : HasElementaryIntegralAnyConstants L (R.toRed.gVal - g0Val R.toRed) :=
    (elementary_iff_upper hS' hd' Ck L R.toRed).1 (by rw [gVal_red hS R]; exact hel)
  obtain ⟨m', u, hm', hu, hord⟩ := trager_super hS1r (length_red inp) Ck L R.toRed hel'
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ rd.1)).order = (rd.1 : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have hord' : ∀ (q : DPlace Ck L) (P : Place (red inp).C) (e : ℕ), DOver R.toRed q P e →
      (q.φ (u ^ rd.1)).order = (e : ℤ) * (((m' : ℤ) • D) P) := by
    intro q P e he
    have h1 := hres Ck L R.toRed q P e he
    have h2 := hord q
    rw [hφpow, Finsupp.smul_apply, smul_eq_mul]
    have h3 : (((rd.1 : ℤ) * (q.φ u).order : ℤ) : Ck) = (((e : ℤ) * ((m' : ℤ) * D P) : ℤ) : Ck) := by
      push_cast
      rw [h2, congrFun hD P]
      linear_combination (m' : Ck) * h1
    exact_mod_cast h3
  have hunseen' : ∀ q : DPlace Ck L, (∀ a : FF (red inp).C, a ≠ 0 → (q.φ (embR R.toRed a)).order = 0) →
      (q.φ (u ^ rd.1)).order = 0 := by
    intro q hq
    have h2 := hord q
    rw [res_unseen₀ R.toRed q hq, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]
  obtain ⟨a, ha'⟩ := principal_descent hS' Ck L R.toRed ((m' : ℤ) • D) T hT p
    (by rw [liftDiv_zsmul, degK_zsmul, hdegD, mul_zero]) (u ^ rd.1) (pow_ne_zero _ hu) hord' hunseen'
  rw [natCast_zsmul] at ha'
  obtain ⟨b, hb⟩ := (torsion_iff_red_a (red inp).C hS' T hT (gwOf T) (gwOf_bezout hS' hT) x₀ p hp5
    ha hroot hL rd.2.1 hs rd.2.2 hm hdeg D hD N hN1 hred).2 ⟨m', hm', a, ha'⟩
  have hsome := (prinOf_spec (red inp).C hS' s' hs' mN hmN' hp').2 ⟨N • D, b, by
    funext P
    rw [Finsupp.smul_apply, hs'def, supportN, hw', hmN, wdivFun_smul, ← hD]
    simp, hb⟩
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

/-- Every `integral` answer of `integrateA` holds. -/
theorem ra_integral (inp : AlgInput) (a : AlgAntider) (h : integrateA inp = .integral a)
    (R : AlgReal inp Ck L) : (AlgResult.integral a : AlgResult inp).Holds R := by
  by_cases hb : (basePt inp.C).isSome = true
  · rw [integrateA_eq inp hb] at h
    exact integrateM1_integral inp a h R
  have hb' : basePt (red inp).C = none := by
    rw [ra_basePt_red]; simpa using hb
  unfold integrateA at h
  split_ifs at h with hS hd hrat hmono
  · have hS' : superM1 (red inp).C = true := hS
    obtain ⟨hμ, hden, l, hl, hlogs, hval⟩ := solveRest_holds hS' hd [] a h R.toRed
    rw [List.append_nil] at hl
    subst hl
    refine holds_of_pX R a hμ hden hlogs ?_
    rw [← gVal_red hS R]
    exact hval
  · have hS' : superM1 (red inp).C = true := hS
    have hd' : (red inp).den ≠ 0 := hd
    rw [show resBranchA inp (red inp) hS = resBranchRA inp (red inp) hS from
      ra_resBranchA_none hS' hb'] at h
    unfold resBranchRA at h
    split at h
    · rename_i T hT
      simp only at h
      split at h
      · cases h
      rename_i N hN
      split at h
      · cases h
      rename_i pc hpc
      split at h
      · cases h
      rename_i rc₀ hrc₀
      exact residue_integral_holds _ hS hd _ (checkSuppP_resDivOf _ hS' hd') (resDivOf_fib _ _)
        (resDivOf_inf _ _) _ (checkMults_resDivOf _ _) N pc hpc rc₀ hrc₀ _ a h R
    · cases h

/-- Every `notElementary` answer of `integrateA` holds. -/
theorem ra_notElem (inp : AlgInput) (R : AlgReal inp Ck L)
    (h : integrateA inp = .notElementary) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  by_cases hb : (basePt inp.C).isSome = true
  · rw [integrateA_eq inp hb] at h
    exact integrateM1_notElem inp R h
  have hb' : basePt (red inp).C = none := by
    rw [ra_basePt_red]; simpa using hb
  unfold integrateA at h
  split_ifs at h with hS hd hrat hmono
  · have hS' : superM1 (red inp).C = true := hS
    have hd' : (red inp).den ≠ 0 := hd
    unfold solveRest at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i lam hl
    rw [← gVal_red hS R]
    exact notElem_upper hS' hd' (length_red inp) hmono lam hl R.toRed
  · have hS' : superM1 (red inp).C = true := hS
    have hd' : (red inp).den ≠ 0 := hd
    have hirr : Fact (Irreducible (red inp).C.toPolyK) :=
      ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
    have hrr : RationalResidues inp := (resRational_iff inp hS hd).1 (by simpa using hrat)
    rw [show resBranchA inp (red inp) hS = resBranchRA inp (red inp) hS from
      ra_resBranchA_none hS' hb'] at h
    unfold resBranchRA at h
    split at h
    · rename_i T hT
      simp only at h
      have hs := checkSuppP_resDivOf Risch.AlgC.F2.factorSystemNF hS' hd'
      have hm := checkMults_resDivOf Risch.AlgC.F2.factorSystemNF (red inp)
      have hS1r : S1 (red inp) := ⟨hS', hd', (RationalResidues_red_iff hS).2 hrr⟩
      obtain ⟨-, -, -, hdeg, -⟩ := resDiv_spec Risch.AlgC.F2.factorSystemNF hS1r (length_red inp)
      have hex := primeOfA_exists hS' hT (x0A (red inp).C T (exists_nonWeierA (red inp).C hS' T hT))
        (nonWeierA_x0A hS' hT)
        (max (witBound (resDivOf Risch.AlgC.F2.factorSystemNF (red inp)).2.1)
          (sepBound (resDivOf Risch.AlgC.F2.factorSystemNF (red inp)).2.1 T))
      obtain ⟨hB, hp5, hpu, hroot, hL⟩ := primeRunA_spec hS' hT _ (nonWeierA_x0A hS' hT) _ hex
      have := Fact.mk (prime_of_goodRed5 hp5)
      have hint := polyInt_of_witBound _ _ (lt_of_le_of_lt (le_max_left _ _) hB)
      have hsep := sepRed_of_sepBound (red inp).C hS' T hT (gwOf T) _ hs _ hp5
        (lt_of_le_of_lt (le_max_right _ _) hB)
      split at h
      · cases h
      rename_i N hN
      split at h
      · rename_i hnone
        exact ra_notElem_prinNone _ hS hd hrr hT _ _ hp5 hpu hroot hL hint hsep _ N hN hnone R
      rename_i pc hpc
      split at h
      · cases h
      rename_i rc hrc
      obtain ⟨D, hD⟩ := wdiv_exists_of (red inp).C (powB (red inp).C.n) (mcPow (red inp).C)
        (biInf (red inp).C) (mcInf (red inp).C) _ _ (checkSuppP_facts hs) hm
      obtain ⟨hN1, -⟩ := ordRed_sound _ _ T hT (gwOf T) hp5 _ hs _ hm hdeg hint hsep _ N hN D hD
      unfold solveRest at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i lam hl
      exact notElem_rem _ hS hd hrr N hN1 pc hpc rc hrc lam hl R
    · cases h

/-- **`integrateA` never refuses on `S1`.** -/
theorem ra_ne_refused (inp : AlgInput) (hS1 : S1 inp) :
    ∀ why, integrateA inp ≠ .refused why := by
  intro why hcon
  by_cases hb : (basePt inp.C).isSome = true
  · rw [integrateA_eq inp hb] at hcon
    exact integrateM1_ne_refused inp ⟨hS1, hb⟩ why hcon
  have hb' : basePt (red inp).C = none := by
    rw [ra_basePt_red]; simpa using hb
  obtain ⟨hS, hd, hrr⟩ := hS1
  have hrat : resRational inp = true := (resRational_iff inp hS hd).2 hrr
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  have hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  unfold integrateA at hcon
  rw [dite_eq_left_of_eq_true (eq_true hS), ite_eq_right_of_eq_false _ _ (eq_false hd),
    ite_eq_right_of_eq_false _ _ (eq_false (by simp [hrat]))] at hcon
  split_ifs at hcon with hmono
  · exact solveRest_ne_refused [] (ratCert_isSome inp hd hrat) why hcon
  · rw [show resBranchA inp (red inp) hS = resBranchRA inp (red inp) hS from
      ra_resBranchA_none hS' hb'] at hcon
    unfold resBranchRA at hcon
    split at hcon
    · rename_i T hT
      simp only at hcon
      have hs := checkSuppP_resDivOf Risch.AlgC.F2.factorSystemNF hS' hd'
      have hm := checkMults_resDivOf Risch.AlgC.F2.factorSystemNF (red inp)
      have hS1r : S1 (red inp) := ⟨hS', hd', (RationalResidues_red_iff hS).2 hrr⟩
      obtain ⟨-, -, -, hdeg, -⟩ := resDiv_spec Risch.AlgC.F2.factorSystemNF hS1r (length_red inp)
      have hex := primeOfA_exists hS' hT (x0A (red inp).C T (exists_nonWeierA (red inp).C hS' T hT))
        (nonWeierA_x0A hS' hT)
        (max (witBound (resDivOf Risch.AlgC.F2.factorSystemNF (red inp)).2.1)
          (sepBound (resDivOf Risch.AlgC.F2.factorSystemNF (red inp)).2.1 T))
      obtain ⟨hB, hp5, -⟩ := primeRunA_spec hS' hT _ (nonWeierA_x0A hS' hT) _ hex
      have := Fact.mk (prime_of_goodRed5 hp5)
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
              unfold ratCert at hrc₀; rw [dite_eq_right_of_eq_false (eq_false hd')] at hrc₀
              split at hrc₀
              · rename_i c' hc'; cases hrc₀; exact hc'
              · cases hrc₀
            have hsound := integrateRational_sound (g0Fn (red inp) hd')
            rw [hres] at hsound
            exact hsound.2
          exact resStep_ne_refused _ hS hd hrr _ hs (resDivOf_fib _ _) (resDivOf_inf _ _) _ hm N pc hpc
            _ _ hl _ why hcon
    · rename_i hno
      obtain ⟨T, hT, -⟩ := infData_facts hS'
      rw [hT] at hno
      cases hno

/-- `resBranchRA` refuses only `outOfScope`. -/
lemma ra_resBranchRA_refused {inp J : AlgInput} {hS : superM1 J.C = true} {why : AlgRefuse}
    (h : resBranchRA inp J hS = .refused why) : why = .outOfScope := by
  unfold resBranchRA at h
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

/-- `resBranchA` refuses only `outOfScope`. -/
lemma ra_resBranchA_refused {inp J : AlgInput} {hS : superM1 J.C = true} {why : AlgRefuse}
    (h : resBranchA inp J hS = .refused why) : why = .outOfScope := by
  unfold resBranchA at h
  split at h
  · exact resBranch_refused h
  · exact ra_resBranchRA_refused h

/-- `integrateA` refuses `outOfScope`, or `zeroDenominator` on a zero denominator. -/
lemma ra_integrateA_refused {inp : AlgInput} {why : AlgRefuse} (h : integrateA inp = .refused why) :
    why = .outOfScope ∨ (why = .zeroDenominator ∧ inp.den = 0) := by
  unfold integrateA at h
  split_ifs at h with hS hd hrat hmono
  · cases h; exact Or.inr ⟨rfl, hd⟩
  · cases h; exact Or.inl rfl
  · exact Or.inl (solveRest_refused h)
  · exact Or.inl (ra_resBranchA_refused h)
  · cases h; exact Or.inl rfl

/-- **M2A-S1 (new; part A's headline).** Milestone 1's original scope `S1` (ADR 0054's M1-S20 text,
`0054:3633`): rational residues, with or without a rational base point. -/
theorem completeOn_A : CompleteOn S1 integrateA where
  sound inp Ck L _ _ _ _ _ _ _ R := by
    rcases h : integrateA inp with a | _ | why
    · exact ra_integral inp a h R
    · exact ra_notElem inp R h
    · trivial
  total inp _ hS why := ra_ne_refused inp hS why
  refused_of_invalid inp hv := by
    by_cases hS : superM1 inp.C = true
    · have hd : inp.den = 0 := by
        by_contra hd; exact hv (valid_of_superM1 inp hS hd)
      refine ⟨.zeroDenominator, ?_⟩
      unfold integrateA; rw [dite_eq_left_of_eq_true (eq_true hS), ite_eq_left_of_eq_true _ _ (eq_true hd)]
    · refine ⟨.outOfScope, ?_⟩
      unfold integrateA; rw [dite_eq_right_of_eq_false (eq_false hS)]
  refused_meaning inp why h := by
    rcases ra_integrateA_refused h with rfl | ⟨rfl, hd⟩
    · exact fun hS1 => ra_ne_refused inp hS1 _ h
    · exact hd

end Risch.AlgC.M2
