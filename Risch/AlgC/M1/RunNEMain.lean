import Risch.AlgC.M1.Descent

/-!
# ADR 0054 stage M1g-b: the `notElementary` answers and the headline

* `notElem_prinNone` (case (b)): `prinOf` finds no function, so no elementary integral. M1-S9
  (`trager_super`) gives `u` with `ord u = m′·res`; with M1-S19 (`resDiv_spec`) `u^m` meets M1-S25's
  `hord` for `m′•D`, M1-S25a (`res_unseen`) gives `hunseen`, and `resDiv_spec`'s `degW = 0` gives
  `hdeg` (`redDiv_deg_of`, `degK_liftDiv_eq_redDiv`). M1-S25 makes `m′•D` principal over `ℚ`, then
  M1-S12ᵇ (`torsion_iff_red_b`, with M1-S10s `ordRed_sound`) makes `N•D` principal, and M1-S11
  (`prinOf_spec`) says `prinOf` answers.
* `integrateM1_notElem`: every `notElementary` answer holds (cases (a), (b), (c)).
* **M1-S20 `completeOn_M1 : CompleteOn S1b integrateM1`** (the milestone's headline).
-/

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5
open scoped Differential

namespace Risch.AlgC.M1
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **M1g-b, case (b): `prinOf` finds no function, so no elementary integral** (M1-S9 → M1-S25 →
M1-S12ᵇ with M1-S10s → M1-S11's completeness). -/
theorem notElem_prinNone (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) (hrr : RationalResidues inp) {T : PQ} (hT : superF (red inp).C = some T)
    {x₀ y₀ : ℚ} (hA : basePt (red inp).C = some (x₀, y₀)) (p : ℕ) [Fact p.Prime]
    (hp5 : goodRed5 p (red inp).C.n T (gwOf T) = true) (hx : pInt p x₀ = true) (hy : pUnit p y₀ = true)
    (hL : ∀ d, 1 ≤ d → d ≤ supGenus (red inp).C.n T.natDegree →
      ∃ L, leftInvP p L (taylorM (red inp).C.n T x₀ y₀ d) d = true)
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
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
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
  -- the degree of `D` over `𝕂` (G5's lifted degree) is `0`
  have hgcd : Nat.gcd (red inp).C.n T.natDegree = 1 := by
    have hsc : inScope5 (red inp).C = true := by
      have h' := hS'
      simp only [superM1, Bool.and_eq_true] at h'
      exact h'.1
    simp only [inScope5, hT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
    exact hsc.1.1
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
  obtain ⟨a, ha⟩ := principal_descent hS' Ck L R.toRed ((m' : ℤ) • D) T hT p
    (by rw [liftDiv_zsmul, degK_zsmul, hdegD, mul_zero]) (u ^ rd.1) (pow_ne_zero _ hu) hord' hunseen'
  rw [natCast_zsmul] at ha
  obtain ⟨b, hb⟩ := (torsion_iff_red_b (red inp).C hS' T hT (gwOf T) (gwOf_bezout hS' hT) x₀ y₀ hA p hp5
    hx hy hL rd.2.1 hs rd.2.2 hm hdeg D hD N hN1 hred).2 ⟨m', hm', a, ha⟩
  have hsome := (prinOf_spec (red inp).C hS' s' hs' mN hmN' hp').2 ⟨N • D, b, by
    funext P
    rw [Finsupp.smul_apply, hs'def, supportN, hw', hmN, wdivFun_smul, ← hD]
    simp, hb⟩
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

/-- **M1g-b. Every `notElementary` answer of `integrateM1` holds** (in every realization): case (a)
the residue-free branch (`notElem_upper`), case (b) `prinOf` none (`notElem_prinNone`), case (c)
the remainder (`notElem_rem`). -/
theorem integrateM1_notElem (inp : AlgInput) (R : AlgReal inp Ck L)
    (h : integrateM1 inp = .notElementary) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  unfold integrateM1 at h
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
    haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
      ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
    have hrr : RationalResidues inp := (resRational_iff inp hS hd).1 (by simpa using hrat)
    unfold resBranch at h
    split at h
    · rename_i T x₀ y₀ hT hA
      simp only at h
      have hs := checkSuppP_resDivOf Risch.AlgC.F2.factorSystemNF hS' hd'
      have hm := checkMults_resDivOf Risch.AlgC.F2.factorSystemNF (red inp)
      have hS1r : S1 (red inp) := ⟨hS', hd', (RationalResidues_red_iff hS).2 hrr⟩
      obtain ⟨-, -, -, hdeg, -⟩ := resDiv_spec Risch.AlgC.F2.factorSystemNF hS1r (length_red inp)
      have hex := primeOfB_exists hS' hT hA
        (max (witBound (resDivOf Risch.AlgC.F2.factorSystemNF (red inp)).2.1)
          (sepBound (resDivOf Risch.AlgC.F2.factorSystemNF (red inp)).2.1 T))
      obtain ⟨hB, hp5, hx, hy, hL⟩ := primeRun_spec hS' hT hA _ hex
      haveI := Fact.mk (prime_of_goodRed5 hp5)
      have hint := polyInt_of_witBound _ _ (lt_of_le_of_lt (le_max_left _ _) hB)
      have hsep := sepRed_of_sepBound (red inp).C hS' T hT (gwOf T) _ hs _ hp5
        (lt_of_le_of_lt (le_max_right _ _) hB)
      split at h
      · cases h
      rename_i N hN
      split at h
      · rename_i hnone
        exact notElem_prinNone _ hS hd hrr hT hA _ hp5 hx hy hL hint hsep _ N hN hnone R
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

/-- **M1-S20. The milestone's headline** (ADR 0054; the lead's decision after the TD-S spike:
`S1b`). -/
theorem completeOn_M1 : CompleteOn S1b integrateM1 :=
  completeOn_M1_of fun inp _ _ _ _ _ _ _ _ _ R h => integrateM1_notElem inp R h
end Risch.AlgC.M1

