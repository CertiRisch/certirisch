import Risch.AlgC.M2.RB.RatTail
import Risch.AlgC.M2.RunA
import Risch.AlgC.M1.RunNEMain

/-!
# ADR 0058 part B, B5 (for M2-S1): the rational-residue path's answers where `ratCert` does not answer

`ratBranchB2` (base point) and `ratBranchA2` (route (a)) run milestone 1's and part A's residue branch
on `J = red inp` up to the `ratCert` tail, which `ratTail2` replaces. With the upper residue factors
linear, `upper J` is in `S1` (`S1_upper`), reduces to itself and has `J`'s residue divisor, so:

* the `prinOf`-`none` answer `notElementary` holds by M1's `notElem_prinNone` (part A's
  `ra_notElem_prinNone`) at `upper J`: its `y^{≥1}` part has no elementary integral, and `g₀` has one
  (`ratPart2_sound`), so neither has the input (`notElem_of_upper`);
* the tail's answers hold by `ratTail2_integral` and `ratTail2_notElem` (`N ≥ 1` by `ordRed_sound`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `g₀` has an elementary integral, so the input's `notElementary` follows from its upper part's. -/
lemma notElem_of_upper {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (R : AlgReal inp Ck L) (h : ¬ HasElementaryIntegralAnyConstants L R.toRed.toUpper.gVal) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  intro hel
  apply h
  obtain ⟨-, -, -, hg0⟩ := ratPart2_sound hS' hd' R.toRed
  rw [gVal_toUpper hS' R.toRed, hg0]
  have e : R.toRed.gVal - ((R.toRed.eval 0 (ratV2 (red inp)))′ +
      ((ratPart2 (red inp)).2.map (blockVal R.toRed)).sum) =
      R.toRed.gVal - ((ratPart2 (red inp)).2.map (blockVal R.toRed)).sum -
        (R.toRed.eval 0 (ratV2 (red inp)))′ := by ring
  rw [e, Risch.hasElemAny_sub_deriv, hasElem_sub_blocks, gVal_red hS R]
  exact hel

lemma length_upper_red (inp : AlgInput) (hS : superM1 inp.C = true) :
    (upper (red inp)).num.length ≤ (upper (red inp)).C.n := by
  have h1 := length_red inp
  obtain ⟨T, -, hn2, -⟩ := infData_facts (show superM1 (red inp).C = true from hS)
  have h2 : (upper (red inp)).num.length = (red inp).num.length - 1 + 1 := by
    simp only [upper, List.length_cons, List.length_drop]
  have h3 : (upper (red inp)).C.n = (red inp).C.n := rfl
  omega

/-- `ratTail2`'s answers hold. -/
theorem ratTail2_holds {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true)
    (N : ℕ) (hN : 1 ≤ N) (pc : PCert)
    (hpc : prinOf (red inp).C (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2)))
      (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2) = some pc) (R : AlgReal inp Ck L) :
    (ratTail2 inp (red inp) (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) pc
      (1 / (((resDivOf F2 (red inp)).1 : ℚ) * N))).Holds R := by
  obtain ⟨hs', hpcP⟩ := ratTail_prin hS hd N hN pc hpc
  rcases h : ratTail2 inp (red inp) (supportN F2 (red inp).C (resDivOf F2 (red inp)).2.1
      (precN (red inp).C.n (Mults.smul (N : ℤ) (resDivOf F2 (red inp)).2.2))) pc
      (1 / (((resDivOf F2 (red inp)).1 : ℚ) * N)) with a' | _ | w
  · exact ratTail2_integral hS hd _ hs' _ _ pc hpcP _ a' h R
  · exact ratTail2_notElem hS hd hU N hN pc hpc h R
  · trivial

/-- **`ratBranchB2`'s answers hold** (the upper residue factors linear). -/
theorem ratBranchB2_holds {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true)
    (R : AlgReal inp Ck L) : (ratBranchB2 inp (red inp) hS).Holds R := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  have hS1u := S1_upper inp hS hd hU
  haveI : Fact (Irreducible (upper (red inp)).C.toPolyK) := hirr
  obtain ⟨-, -, -, hdeg, -⟩ := resDiv_spec F2 hS1u (length_upper_red inp hS)
  rw [resDivOf_upper] at hdeg
  have hRU := red_upper_red inp hS
  unfold ratBranchB2
  split
  · rename_i T x₀ y₀ hT hA
    simp only
    have hs := checkSuppP_resDivOf F2 hS' hd'
    have hm := checkMults_resDivOf F2 (red inp)
    have hex := primeOfB_exists hS' hT hA
      (max (witBound (resDivOf F2 (red inp)).2.1) (sepBound (resDivOf F2 (red inp)).2.1 T))
    obtain ⟨hB, hp5, hx, hy, hL⟩ := primeRun_spec hS' hT hA _ hex
    haveI := Fact.mk (prime_of_goodRed5 hp5)
    have hint := polyInt_of_witBound _ _ (lt_of_le_of_lt (le_max_left _ _) hB)
    have hsep := sepRed_of_sepBound (red inp).C hS' T hT (gwOf T) _ hs _ hp5
      (lt_of_le_of_lt (le_max_right _ _) hB)
    split
    · trivial
    rename_i N hN
    split
    · rename_i hnone
      refine notElem_of_upper hS hd R (notElem_prinNone F2 (inp := upper (red inp)) hS hd hS1u.2.2
        (T := T) (by rw [hRU]; exact hT) (by rw [hRU]; exact hA) _ (by rw [hRU]; exact hp5) hx hy
        (by rw [hRU]; exact hL) (by rw [hRU, resDivOf_upper]; exact hint)
        (by rw [hRU, resDivOf_upper]; exact hsep) _ N (by rw [hRU, resDivOf_upper]; exact hN)
        (by rw [hRU, resDivOf_upper]; exact hnone) R.toRed.toUpper)
    rename_i pc hpc
    obtain ⟨D, hD⟩ := wdiv_exists_of (red inp).C (powB (red inp).C.n) (mcPow (red inp).C)
      (biInf (red inp).C) (mcInf (red inp).C) _ _ (checkSuppP_facts hs) hm
    obtain ⟨hN1, -⟩ := ordRed_sound _ _ T hT (gwOf T) hp5 _ hs _ hm hdeg hint hsep _ N hN D hD
    exact ratTail2_holds hS hd hU N hN1 pc hpc R
  · trivial

/-- **`ratBranchA2`'s answers hold** (the upper residue factors linear). -/
theorem ratBranchA2_holds {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true)
    (R : AlgReal inp Ck L) : (ratBranchA2 inp (red inp) hS).Holds R := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  have hS1u := S1_upper inp hS hd hU
  haveI : Fact (Irreducible (upper (red inp)).C.toPolyK) := hirr
  obtain ⟨-, -, -, hdeg, -⟩ := resDiv_spec F2 hS1u (length_upper_red inp hS)
  rw [resDivOf_upper] at hdeg
  have hRU := red_upper_red inp hS
  unfold ratBranchA2
  split
  · rename_i T hT
    simp only
    have hs := checkSuppP_resDivOf F2 hS' hd'
    have hm := checkMults_resDivOf F2 (red inp)
    have hex := primeOfA_exists hS' hT (x0A (red inp).C T (exists_nonWeierA (red inp).C hS' T hT))
      (nonWeierA_x0A hS' hT)
      (max (witBound (resDivOf F2 (red inp)).2.1) (sepBound (resDivOf F2 (red inp)).2.1 T))
    obtain ⟨hB, hp5, hpu, hroot, hL⟩ := primeRunA_spec hS' hT _ (nonWeierA_x0A hS' hT) _ hex
    haveI := Fact.mk (prime_of_goodRed5 hp5)
    have hint := polyInt_of_witBound _ _ (lt_of_le_of_lt (le_max_left _ _) hB)
    have hsep := sepRed_of_sepBound (red inp).C hS' T hT (gwOf T) _ hs _ hp5
      (lt_of_le_of_lt (le_max_right _ _) hB)
    split
    · trivial
    rename_i N hN
    split
    · rename_i hnone
      refine notElem_of_upper hS hd R (ra_notElem_prinNone F2 (inp := upper (red inp)) hS hd hS1u.2.2
        (T := T) (by rw [hRU]; exact hT) _ _ (by rw [hRU]; exact hp5) hpu (by rw [hRU]; exact hroot)
        (by rw [hRU]; exact hL) (by rw [hRU, resDivOf_upper]; exact hint)
        (by rw [hRU, resDivOf_upper]; exact hsep) _ N (by rw [hRU, resDivOf_upper]; exact hN)
        (by rw [hRU, resDivOf_upper]; exact hnone) R.toRed.toUpper)
    rename_i pc hpc
    obtain ⟨D, hD⟩ := wdiv_exists_of (red inp).C (powB (red inp).C.n) (mcPow (red inp).C)
      (biInf (red inp).C) (mcInf (red inp).C) _ _ (checkSuppP_facts hs) hm
    obtain ⟨hN1, -⟩ := ordRed_sound _ _ T hT (gwOf T) hp5 _ hs _ hm hdeg hint hsep _ N hN D hD
    exact ratTail2_holds hS hd hU N hN1 pc hpc R
  · trivial

end Risch.AlgC.M2
